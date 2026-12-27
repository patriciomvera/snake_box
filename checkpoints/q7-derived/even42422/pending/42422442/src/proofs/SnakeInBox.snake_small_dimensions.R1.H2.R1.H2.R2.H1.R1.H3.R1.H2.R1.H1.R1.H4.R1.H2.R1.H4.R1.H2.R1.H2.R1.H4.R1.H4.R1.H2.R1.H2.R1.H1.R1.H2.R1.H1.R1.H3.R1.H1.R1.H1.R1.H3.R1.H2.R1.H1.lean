import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s33628 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490139) (lf 118760544075846) (lf 90117)) (node (lf 125906229502117) (lf 116559775957036) (lf 125906229502117) (lf 125906229502117)) (node (lf 47833655336967) (lf 698140414741495816) (lf 47833655336967) (lf 47833655336967)) (node (lf 15638257863) (lf 118756651761676) (lf 15638257863) (lf 15638257863))) (node (node (lf 84122371432583) (lf 14228676692) (lf 1153055658179723332) (lf 84122371432583)) (node (lf 131403384971407) (lf 138552693194836) (lf 131403384971407) (lf 131403384971407)) (node (lf 7583948873) (lf 127553751547936) (lf 7583948873) (lf 7583948873)) (node (lf 131957436268774) (lf 1062930883167911956) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 79724123619464) (lf 116557896908816) (lf 79724123619464) (lf 79724123619464)) (node (lf 100617327796375) (lf 9297969755648862617644) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106603593) (lf 1130522267014070342) (lf 48934106603593) (lf 48934106603593)) (node (lf 1693418338862825560) (lf 8781695096670051434518) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 31337759285257) (lf 711652309779857432) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094074925) (lf 9298239976024551850036) (lf 4094074925) (lf 4094074925)) (node (lf 6376054815) (lf 9002758780282980319240) (lf 6376054815) (lf 6376054815)) (node (lf 3490079) (lf 135250937036836) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597579) (lf 3375481) (lf 17181769832) (lf 1597579)) (node (lf 1035927981061849222) (lf 100067638165556) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57730333745223) (lf 137998104789004) (lf 57730333745223) (lf 57730333745223)) (node (lf 131957033582820) (lf 6051198666989325418510) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 9887797121270329483274) (lf 783720904101576748) (lf 1153056757825585222) (lf 9887797121270329483274)) (node (lf 16308920467) (lf 783713201413275678) (lf 16308920467) (lf 16308920467)) (node (lf 12396716473472877428752) (lf 16845684774) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 132507124990184) (lf 9076689878363098628116) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 46732801122323) (lf 783705504831881232) (lf 46732801122323) (lf 46732801122323)) (node (lf 466999) (lf 819750794927980590) (lf 466999) (lf 466999)) (node (lf 15034163412) (lf 1108016358136594459) (lf 15034163412) (lf 15034163412)) (node (lf 141304224653533) (lf 12348489760) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 119309428007061) (lf 6715425574329711493144) (lf 119309428007061) (lf 119309428007061)) (node (lf 4228309023) (lf 1008906378532208694) (lf 4228309023) (lf 4228309023)) (node (lf 140752589668572) (lf 9076626821371245559816) (lf 140752589668572) (lf 140752589668572)) (node (lf 3506479) (lf 9002902910864219226148) (lf 3506479) (lf 3506479)))) (node (node (node (lf 10000375941) (lf 3408255) (lf 9002902921859335503928) (lf 10000375941)) (node (lf 11611234443) (lf 123157516910646) (lf 11611234443) (lf 11611234443)) (node (lf 13758980235) (lf 1107970730014720014) (lf 13758980235) (lf 13758980235)) (node (lf 110016824881924623630630956) (lf 9002749776382260445198) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 43432789811215) (lf 1135006073083625524) (lf 43432789811215) (lf 43432789811215)) (node (lf 134702859493557) (lf 7527091324072197799966) (lf 134702859493557) (lf 134702859493557)) (node (lf 102762974726248130400632900) (lf 14496784472) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727329169461) (lf 6789140491931134230550) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 954862087250813060) (lf 79170609152016) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 105565532897460) (lf 1008901980485697582) (lf 105565532897460) (lf 105565532897460)) (node (lf 2056413) (lf 7231790284410349322248) (lf 2056413) (lf 2056413)) (node (lf 141304157569248) (lf 1062957271447273504) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 86441664369572064459407374) (lf 83568655663128) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1441187619047702560) (lf 1080969471202082880) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1925315) (lf 8707836055084459556872) (lf 1925315) (lf 1925315)) (node (lf 3375425) (lf 134151559610406) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9597689991) (lf 11678277678) (lf 7969885260326791331908) (lf 9597689991)) (node (lf 846771849111306380) (lf 16107044936) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 990904631520952460) (lf 891797948437413910) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104127590573) (lf 8707754993589701623822) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 783705509597364358) (lf 6420151563962208682000) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 30239992635415) (lf 1008893184392675358) (lf 30239992635415) (lf 30239992635415)) (node (lf 9002984002601856041108) (lf 1130522266074546232) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986667575) (lf 135249997512726) (lf 7986667575) (lf 7986667575))) (node (node (lf 6715326495144419672198) (lf 98966247473176) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 2056381) (lf 9298023803242437673012) (lf 2056381) (lf 2056381)) (node (lf 6241820749) (lf 972852292208558088) (lf 6241820749) (lf 6241820749)) (node (lf 3178765) (lf 140753058463776) (lf 3178765) (lf 3178765))) (node (node (lf 53330676293657) (lf 105563719991326) (lf 53330676293657) (lf 53330676293657)) (node (lf 1663171) (lf 1135019264605536332) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 82472767504396) (lf 15638241445) (lf 15638241445)) (node (lf 3260743) (lf 9076897053841562697766) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 135253218738246) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 138550008840236) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217821735768159698950) (lf 10402988040) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911015) (lf 135249326424076) (lf 16040911015) (lf 16040911015))) (node (node (lf 83572078723204) (lf 15033720928) (lf 8781623065464292442182) (lf 83572078723204)) (node (lf 1071961176664260774) (lf 131956428636256) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7583948817) (lf 138005084799008) (lf 7583948817) (lf 7583948817)) (node (lf 131957436235950) (lf 7305649324896429572116) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 9731932296) (lf 138548129792016) (lf 9731932296) (lf 9731932296)) (node (lf 9076653869361651925142) (lf 8265006130714777223212) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348761) (lf 1071965573368102982) (lf 53332287348761) (lf 53332287348761)) (node (lf 1693418338057388088) (lf 1153056754604359702) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 48930482233353) (lf 6641602569237720039448) (lf 48930482233353) (lf 48930482233353)) (node (lf 12953559213) (lf 864791189785149494) (lf 12953559213) (lf 12953559213)) (node (lf 15101321375) (lf 118756383326216) (lf 15101321375) (lf 15101321375)) (node (lf 3277089) (lf 7969822192339821985828) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1089541) (lf 3506553) (lf 135255903092846) (lf 1089541)) (node (lf 7046750245) (lf 12080234548) (lf 7046750245) (lf 7046750245)) (node (lf 7047028805) (lf 140754333827084) (lf 7047028805) (lf 7047028805)) (node (lf 7449976939) (lf 738668406630514702) (lf 7449976939) (lf 7449976939))) (node (node (lf 112711552835723) (lf 918828892922937388) (lf 9076870059731589120088) (lf 112711552835723)) (node (lf 31339638464533) (lf 783713202352799774) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839167571) (lf 972868789379727398) (lf 5839167571) (lf 5839167571)) (node (lf 7986913395) (lf 10066591766) (lf 7986913395) (lf 7986913395))) (node (node (lf 99516071190675) (lf 9297942718657935556624) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362543157) (lf 864786791201767470) (lf 4362543157) (lf 4362543157)) (node (lf 123159866671256) (lf 630578716770140168) (lf 123159866671256) (lf 123159866671256)) (node (lf 9445872513900345000124) (lf 15570108448) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 972878684850667668) (lf 819738699897421848) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 516127) (lf 8855446061760190873654) (lf 516127) (lf 516127)) (node (lf 876645) (lf 8560172030501967134728) (lf 876645) (lf 876645)) (node (lf 3424565) (lf 9076770951952484466724) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221666949) (lf 3539327) (lf 8781623057767711047736) (lf 13221666949)) (node (lf 8633859947400709554314) (lf 112163071557696) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928551710789) (lf 1130494775867523092) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057873101) (lf 107761669537806) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 43433863667727) (lf 1008913531129298998) (lf 43433863667727) (lf 43433863667727)) (node (lf 103915996881045) (lf 8264961087021922041886) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704738771155) (lf 15838961772) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104664461493) (lf 8560027923010472411158) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 47832447000599) (lf 9298077826646756917264) (lf 47832447000599) (lf 47832447000599)) (node (lf 105565532881048) (lf 8855392014166615818286) (lf 105565532881048) (lf 105565532881048)) (node (lf 2056415) (lf 8707529810309797806088) (lf 2056415) (lf 2056415)) (node (lf 141303352131776) (lf 972886377069330464) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 999886538786652302) (lf 83568655712280) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 141300197728441) (lf 1080976068271767624) (lf 141300197728441) (lf 141300197728441)) (node (lf 8929278100447367282850) (lf 9003056017858387312648) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506497) (lf 7969822193439333613606) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10134610055) (lf 12215148598) (lf 9076689904751377694788) (lf 10134610055)) (node (lf 1062952877763625100) (lf 13690912844) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1062970472097415308) (lf 1107970730551590934) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9298240007368016167084) (lf 9076770939857856561166) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1187857) (lf 8264825971336519286800) (lf 1187857) (lf 1187857)) (node (lf 93694038668630720082395158) (lf 8265096195010743402526) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48934106488855) (lf 140754334187576) (lf 48934106488855) (lf 48934106488855)) (node (lf 135805928259766) (lf 7969876227838769135638) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 819742003801809030) (lf 112160387203096) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 2056383) (lf 1135006070465953844) (lf 2056383) (lf 2056383)) (node (lf 15101305037) (lf 1107960283042938888) (lf 15101305037) (lf 15101305037)) (node (lf 3162383) (lf 7305658340891777351716) (lf 3162383) (lf 3162383))) (node (node (lf 87046201075363972919787536) (lf 116558836432926) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 97926681115943860034904130) (lf 9298167931624653324364) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443547845) (lf 9395503116) (lf 16443547845) (lf 16443547845)) (node (lf 3211601) (lf 127555697705016) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1335429) (lf 3539297) (lf 130856380121176) (lf 1335429)) (node (lf 3691372583) (lf 11677532206) (lf 3691372583) (lf 3691372583)) (node (lf 126457193447558) (lf 891797947497889800) (lf 126457193447558) (lf 126457193447558)) (node (lf 9076870068535266164902) (lf 7969876222341210996748) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9597722763) (lf 16912769148) (lf 8707908146763358076998) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 7084324430306089467934) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7584096333) (lf 11007123492) (lf 7584096333) (lf 7584096333)) (node (lf 7584211053) (lf 7969822183543728963604) (lf 7584211053) (lf 7584211053))) (node (node (lf 10134659219) (lf 711647911196475408) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 1008900880974069804) (lf 1515577) (lf 1515577)) (node (lf 6510288981) (lf 1044953871208480856) (lf 6510288981) (lf 6510288981)) (node (lf 2056427) (lf 882795691481792544) (lf 2056427) (lf 2056427))) (node (node (lf 84628054252200188107210760) (lf 7084333434206809341976) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980091053) (lf 100061330079798) (lf 16980091053) (lf 16980091053)) (node (lf 6510321697) (lf 134149546344456) (lf 6510321697) (lf 6510321697)) (node (lf 3326247) (lf 1153022670682914852) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630618117) (lf 3375485) (lf 7305793459875714990136) (lf 4630618117)) (node (lf 3825508361) (lf 131953475846196) (lf 3825508361) (lf 3825508361)) (node (lf 57729259970569) (lf 10403037198) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 90169483231246) (lf 16040943819) (lf 16040943819))) (node (node (lf 112711552835717) (lf 810743601377476654) (lf 1153052362060709992) (lf 112711552835717)) (node (lf 93091568025198314593337380) (lf 6715425577628246376478) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1089987672217763986) (lf 1130537658029604902) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 16577880275) (lf 972859988789952534) (lf 16577880275) (lf 16577880275))) (node (node (lf 117108257235077) (lf 9297969740255699828752) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362543129) (lf 8855301942174068244526) (lf 4362543129) (lf 4362543129)) (node (lf 761883) (lf 8559919828922833928200) (lf 761883) (lf 761883)) (node (lf 210014640652350) (lf 16509747232) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 253979) (lf 7527136356769936703512) (lf 253979) (lf 253979)) (node (lf 12819292335) (lf 8265060184905422045248) (lf 12819292335) (lf 12819292335)) (node (lf 1990885) (lf 1153029265873731592) (lf 1990885) (lf 1990885)) (node (lf 3506487) (lf 9076897052742051069988) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2617319431) (lf 10939990040) (lf 9003056044246666379320) (lf 2617319431)) (node (lf 11068316684945203691532) (lf 123158187999296) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 59928551661581) (lf 1044920335634071572) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307900154029) (lf 130851414065166) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 96216999387275) (lf 1008911880586788928) (lf 96216999387275) (lf 96216999387275)) (node (lf 9002857885867424759956) (lf 7822284265248361283614) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510599237781) (lf 16846274670) (lf 121510599237781) (lf 121510599237781)) (node (lf 1135041812513980596) (lf 91269531746326) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 84023517546404981246148614) (lf 1080943082922950672) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 516147) (lf 7084369478396991160372) (lf 516147) (lf 516147)) (node (lf 1728667) (lf 7305586267904576503816) (lf 1728667) (lf 1728667)) (node (lf 3416479) (lf 1098987168514752544) (lf 3416479) (lf 3416479))) (node (node (lf 18144022437905) (lf 8265096191712208519192) (lf 18144022437905) (lf 18144022437905)) (node (lf 140750441922748) (lf 138546787237960) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852630117) (lf 9003074032256896827400) (lf 7852630117) (lf 7852630117)) (node (lf 3195205) (lf 9076626837863919976486) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355901063) (lf 1335368) (lf 9002983993249698086980) (lf 13355901063)) (node (lf 11142112669538808283150) (lf 14227767374) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7449731087) (lf 1269792) (lf 7449731087) (lf 7449731087)) (node (lf 9298240007367613317292) (lf 6789077440436839301140) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1140973577) (lf 94567664025616) (lf 1140973577) (lf 1140973577)) (node (lf 93696104730989123407757334) (lf 9298167906335885885470) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151174) (lf 1130522266879852612) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986913337) (lf 7969885235038023893014) (lf 7986913337) (lf 7986913337))) (node (node (lf 13745439023113) (lf 123155503644696) (lf 13745439023113) (lf 13745439023113)) (node (lf 1400987) (lf 8265060178308352278580) (lf 1400987) (lf 1400987)) (node (lf 16980353229) (lf 6789140484234552836104) (lf 16980353229) (lf 16980353229)) (node (lf 3195157) (lf 101166076067876) (lf 3195157) (lf 3195157))) (node (node (lf 1351843) (lf 138549069316126) (lf 1351843) (lf 1351843)) (node (lf 125908377247941) (lf 131948912230478) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274535) (lf 7231862344203410636812) (lf 7047274535) (lf 7047274535)) (node (lf 3391829) (lf 135252279214136) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 129757942218856) (lf 1335431)) (node (lf 127005338427527) (lf 11677646894) (lf 127005338427527) (lf 127005338427527)) (node (lf 40136939708425) (lf 1130531058946473992) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584161865) (lf 8707836057283482812428) (lf 7584161865) (lf 7584161865))) (node (node (lf 7453250302387237781643) (lf 819744752982736926) (lf 1153049061244076102) (lf 7453250302387237781643)) (node (lf 12148170899) (lf 774706003098042398) (lf 12148170899) (lf 12148170899)) (node (lf 7583899665) (lf 1130512369127571492) (lf 7583899665) (lf 7583899665)) (node (lf 132507192107241) (lf 8707745989688981749780) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161207443) (lf 8855211853688846254096) (lf 14161207443) (lf 14161207443)) (node (lf 3825655861) (lf 8855446056262632734764) (lf 3825655861) (lf 3825655861)) (node (lf 6510288921) (lf 1130538760896692312) (lf 6510288921) (lf 6510288921)) (node (lf 1711436585662906428) (lf 1098968476816801824) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 119307280507017) (lf 7822203197156533583896) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362592303) (lf 918834385313693750) (lf 4362592303) (lf 4362592303)) (node (lf 141302345474265) (lf 7305739390291907379208) (lf 141302345474265) (lf 141302345474265)) (node (lf 3457325) (lf 8707745998485074772004) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9463472261) (lf 3473789) (lf 9076680890955053170744) (lf 9463472261)) (node (lf 1333122668064718856) (lf 112162400469046) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 57730333745161) (lf 972862741193359374) (lf 57730333745161) (lf 57730333745161)) (node (lf 68727060930637) (lf 7969732108252646506510) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 918828891447050372) (lf 1135002774548742190) (lf 1153056760509939822) (lf 918828891447050372)) (node (lf 134702591025331) (lf 810734800117071902) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327403610181) (lf 13154607172) (lf 64327403610181) (lf 64327403610181)) (node (lf 2007157) (lf 1107967979624333334) (lf 2007157) (lf 2007157))) (node (node (lf 954846693886673028) (lf 864770298527350800) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106115288719541) (lf 918829986730311726) (lf 106115288719541) (lf 106115288719541)) (node (lf 12765570287955020955674) (lf 8707502788712033533960) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 141304224686305) (lf 140749836845088) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1302559) (lf 8265006119719660945432) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 1080969471202017344) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 9002902895471056437256) (lf 1990887) (lf 1990887)) (node (lf 3440955) (lf 118758396592166) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4764852231) (lf 10940039198) (lf 9076870042139403075640) (lf 4764852231)) (node (lf 130303739125925) (lf 639048) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306960629957) (lf 137998775877654) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091597) (lf 8781478919489890746382) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 96217938911371) (lf 112163272884296) (lf 96217938911371) (lf 96217938911371)) (node (lf 1499191) (lf 86867190546462) (lf 1499191) (lf 1499191)) (node (lf 134704470204565) (lf 16846340214) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 108861718052886) (lf 2023543) (lf 2023543))) (node (node (lf 100615985504407) (lf 9298239956233342550032) (lf 100615985504407) (lf 100615985504407)) (node (lf 1564861) (lf 7527136372163099492404) (lf 1564861) (lf 1564861)) (node (lf 1810525) (lf 9127067656) (lf 1810525) (lf 1810525)) (node (lf 3383707) (lf 1071975465952673824) (lf 3383707) (lf 3383707))) (node (node (lf 53328528793617) (lf 94568603549726) (lf 53328528793617) (lf 53328528793617)) (node (lf 581699) (lf 1080987063388209224) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 78074720927756) (lf 6778560549) (lf 6778560549)) (node (lf 3342661) (lf 9076689888258703278118) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1677860873) (lf 1335374) (lf 9003056050843736145988) (lf 1677860873)) (node (lf 11142328850567594819598) (lf 16912449614) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6510207053) (lf 138001863180320) (lf 6510207053) (lf 6510207053)) (node (lf 62129856700463) (lf 828743699054985236) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 2214731789) (lf 105562780467216) (lf 2214731789) (lf 2214731789)) (node (lf 135802505339063) (lf 7527082324569524437036) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038939215052822) (lf 1130534361507938372) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7852597337) (lf 8560262110191096102934) (lf 7852597337) (lf 7852597337))) (node (node (lf 48929945346057) (lf 6715326495137909162008) (lf 48929945346057) (lf 48929945346057)) (node (lf 1548349) (lf 8265096207105371308084) (lf 1548349) (lf 1548349)) (node (lf 794719) (lf 91268592222216) (lf 794719) (lf 794719)) (node (lf 3277079) (lf 127554355527716) (lf 3277079) (lf 3277079))) (node (node (lf 1351717) (lf 105564659515436) (lf 1351717) (lf 1351717)) (node (lf 1026932878448541828) (lf 9298167936022699835476) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7986798631) (lf 91268860657676) (lf 7986798631) (lf 7986798631)) (node (lf 3490135) (lf 129755526299716) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 155653) (lf 3539291) (lf 127556637229126) (lf 155653)) (node (lf 125906229436549) (lf 11543429164) (lf 125906229436549) (lf 125906229436549)) (node (lf 47834057990151) (lf 85221278220296) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638257831) (lf 127552744914956) (lf 15638257831) (lf 15638257831))) (node (node (lf 84122371432581) (lf 1335382) (lf 1153056757691367492) (lf 84122371432581)) (node (lf 131404458746023) (lf 15033172054) (lf 131404458746023) (lf 131404458746023)) (node (lf 5302198289) (lf 138004279394336) (lf 5302198289) (lf 5302198289)) (node (lf 1080995317913796782) (lf 1098959680723746836) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 79724123619464) (lf 9664380944) (lf 79724123619464) (lf 79724123619464)) (node (lf 135801968320663) (lf 8264961094718503436332) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401685) (lf 1044943975603830854) (lf 5973401685) (lf 5973401685)) (node (lf 1693418338862825528) (lf 9076843001849941131286) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 48929945329673) (lf 8264852997332330070040) (lf 48929945329673) (lf 48929945329673)) (node (lf 8389107765) (lf 864791188845625398) (lf 8389107765) (lf 8389107765)) (node (lf 778319) (lf 101164197019656) (lf 778319) (lf 778319)) (node (lf 3522847) (lf 17181212708) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1335443) (lf 3408249) (lf 130857722298476) (lf 1335443)) (node (lf 8486322024707295297670) (lf 105565196386356) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964745) (lf 10403020812) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638249700) (lf 81373390077966) (lf 15638249700) (lf 15638249700))) (node (node (lf 9887797121270329483268) (lf 810742501865848876) (lf 8781695132953935151192) (lf 9887797121270329483268)) (node (lf 8929043885775664726162) (lf 7527055295275178770462) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12396716473472877395984) (lf 882796796832153638) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 140753663541484) (lf 8707908119275567382548) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 46732801155093) (lf 783705505234534416) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825655833) (lf 819750795464851502) (lf 3825655833) (lf 3825655833)) (node (lf 123159866671256) (lf 1108016360619688046) (lf 123159866671256) (lf 123159866671256)) (node (lf 141304224653501) (lf 13153894432) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 119309428007049) (lf 7084360455804573614104) (lf 119309428007049) (lf 119309428007049)) (node (lf 516151) (lf 8265096208204882935862) (lf 516151) (lf 516151)) (node (lf 140752589668568) (lf 1153022668803866632) (lf 140752589668568) (lf 140752589668568)) (node (lf 3522863) (lf 9076689887159191650340) (lf 3522863) (lf 3522863)))) (node (node (node (lf 11074117765) (lf 3441023) (lf 9076689898154307928120) (lf 11074117765)) (node (lf 15772000427) (lf 131953610063926) (lf 15772000427) (lf 15772000427)) (node (lf 1053954476615417994) (lf 698140415546802196) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 110016824881924623630434348) (lf 9076536752677232869390) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 43433863553039) (lf 100066497462326) (lf 43433863553039) (lf 43433863553039)) (node (lf 101716973625493) (lf 819741998834958366) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762089264516544363790356) (lf 16846094424) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664576181) (lf 7231862349700968775702) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1237015) (lf 1008885487811231760) (lf 1237015) (lf 1237015)) (node (lf 864792845495992472) (lf 1080959575597367342) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810587) (lf 7305577260705321746440) (lf 1810587) (lf 1810587)) (node (lf 141304157569216) (lf 1071964470836232224) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 105014031999119) (lf 1134990677303164952) (lf 105014031999119) (lf 105014031999119)) (node (lf 1441187619047669792) (lf 112155421147208) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1925283) (lf 8781623031379431981064) (lf 1925283) (lf 1925283)) (node (lf 3408193) (lf 135251071254566) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10134560903) (lf 11677491246) (lf 8560181070686570725444) (lf 10134560903)) (node (lf 1062952877763674276) (lf 16912449608) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1062962225558880396) (lf 972862741730230294) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 130307497500845) (lf 9002902898769591320590) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 783713206245908618) (lf 7084234350616960499728) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 65424633258023) (lf 1080950779504345118) (lf 65424633258023) (lf 65424633258023)) (node (lf 9003002017000365523092) (lf 1130533261190987832) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577872102) (lf 8560117995003019984918) (lf 16577872102) (lf 16577872102))) (node (node (lf 711652314142883974) (lf 100065759117336) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1564851) (lf 98961281581108) (lf 1564851) (lf 1564851)) (node (lf 8389369941) (lf 1044909887320227848) (lf 8389369941) (lf 8389369941)) (node (lf 3195149) (lf 140753461166112) (lf 3195149) (lf 3195149))) (node (node (lf 53330676293649) (lf 10603790366) (lf 53330676293649) (lf 53330676293649)) (node (lf 1728707) (lf 9298113888429124780108) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 7231799293808627335180) (lf 16443613413) (lf 16443613413)) (node (lf 3342663) (lf 107764488110136) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1106053) (lf 3440993) (lf 17181491270) (lf 1106053)) (node (lf 1026919682161262724) (lf 98967723868206) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15436669122) (lf 16845438984) (lf 15436669122) (lf 15436669122)) (node (lf 16577781959) (lf 8560117989505461846028) (lf 16577781959) (lf 16577781959))) (node (node (lf 83572548509830) (lf 15033172035) (lf 9002983994349209714758) (lf 83572548509830)) (node (lf 1071952929991475342) (lf 138553498501216) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 6510190665) (lf 135250333057056) (lf 6510190665) (lf 6510190665)) (node (lf 131407344877742) (lf 8560027921910960783380) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1204243) (lf 6420178585559972954128) (lf 1204243) (lf 1204243)) (node (lf 9076626847213796245654) (lf 8855301941074556616748) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973401673) (lf 1130534361642156102) (lf 5973401673) (lf 5973401673)) (node (lf 1693417238545760312) (lf 747687700647411744) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 48932092911641) (lf 7527046284777389129752) (lf 48932092911641) (lf 48932092911641)) (node (lf 16980123837) (lf 8265006136212335362102) (lf 16980123837) (lf 16980123837)) (node (lf 15034212510) (lf 127552476479496) (lf 15034212510) (lf 15034212510)) (node (lf 3227941) (lf 8560118002699601379364) (lf 3227941) (lf 3227941)))) (node (node (node (lf 872488965) (lf 3539321) (lf 17181818990) (lf 872488965)) (node (lf 3825524745) (lf 116560312827956) (lf 3825524745) (lf 3825524745)) (node (lf 4899512329) (lf 698140415144149006) (lf 4899512329) (lf 4899512329)) (node (lf 16040960235) (lf 9529720846) (lf 16040960235) (lf 16040960235))) (node (node (lf 95117487743109) (lf 918841537910636588) (lf 9076897081329353392216) (lf 95117487743109)) (node (lf 64325255864357) (lf 8264925058224903012382) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309199059) (lf 1130522264866586662) (lf 16309199059) (lf 16309199059)) (node (lf 16577896691) (lf 828744798566613014) (lf 16577896691) (lf 16577896691))) (node (node (lf 117108257235091) (lf 810727102998806544) (lf 117108257235091) (lf 117108257235091)) (node (lf 3825639449) (lf 7822284274044454305838) (lf 3825639449) (lf 3825639449)) (node (lf 778333) (lf 76974940848136) (lf 778333) (lf 778333)) (node (lf 9445872513899808129212) (lf 15838576672) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 7969822186296669536392) (lf 819738700300075032) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953575607) (lf 9298167919530025418806) (lf 12953575607) (lf 12953575607)) (node (lf 106994141370981130044981282) (lf 8707745983091911983112) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359031) (lf 9003056033251550101540) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221798021) (lf 10939924496) (lf 9002983986652628320312) (lf 13221798021)) (node (lf 1417261) (lf 12885540928) (lf 1417261) (lf 1417261)) (node (lf 7315497029) (lf 10403086356) (lf 7315497029) (lf 7315497029)) (node (lf 132507057873069) (lf 108861181181966) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 81604190059559036492267526) (lf 1080963977066709046) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 134702322458773) (lf 8855256897381701435422) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311307530389) (lf 16846258284) (lf 119311307530389) (lf 119311307530389)) (node (lf 139104664330421) (lf 8781388851895389683734) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 47830836371463) (lf 954842291477528592) (lf 47830836371463) (lf 47830836371463)) (node (lf 516157) (lf 1008901980485763118) (lf 516157) (lf 516157)) (node (lf 1826971) (lf 675614713043927048) (lf 1826971) (lf 1826971)) (node (lf 1157563658807279808) (lf 1044943972181000224) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 999903581552459926) (lf 1008889885857792024) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115624304824) (lf 5772001352) (lf 106115624304824) (lf 106115624304824)) (node (lf 1876069) (lf 9076842994153359736840) (lf 1876069) (lf 1876069)) (node (lf 3522881) (lf 8560118003799113007142) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208351879) (lf 12886237248) (lf 1153030369411907652) (lf 11208351879)) (node (lf 1433647) (lf 123158993305676) (lf 1433647) (lf 1433647)) (node (lf 5302214727) (lf 90170355646496) (lf 5302214727) (lf 5302214727)) (node (lf 8855504637150434525356) (lf 1153049057485979662) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 18143082831885) (lf 8855121781696298680336) (lf 18143082831885) (lf 18143082831885)) (node (lf 93696104730989123407855654) (lf 9298113863140357341214) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426915254295) (lf 891820488761327684) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577773750) (lf 8560172038198548529174) (lf 16577773750) (lf 16577773750))) (node (node (lf 819742003734659206) (lf 10201186328) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1466539) (lf 918833285265195060) (lf 1466539) (lf 1466539)) (node (lf 16980386013) (lf 140746615422984) (lf 16980386013) (lf 16980386013)) (node (lf 3211535) (lf 7969741127546529169444) (lf 3211535) (lf 3211535))) (node (node (lf 10625756967207516176400) (lf 10603905054) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 97926681079912863791333380) (lf 116554004594766) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 1062926485121400844) (lf 16443547813) (lf 16443547813)) (node (lf 3244369) (lf 129754720993336) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1597573) (lf 3309923) (lf 134154915053656) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 112161863598126) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4899528773) (lf 1130512367248523272) (lf 4899528773) (lf 4899528773)) (node (lf 1908841) (lf 9076680866765797359628) (lf 1908841) (lf 1908841))) (node (node (lf 13624254603) (lf 16913031292) (lf 8781695123058330501190) (lf 13624254603)) (node (lf 1466419) (lf 7527046288075924013086) (lf 1466419) (lf 1466419)) (node (lf 6510190609) (lf 16845668388) (lf 6510190609) (lf 6510190609)) (node (lf 7584211049) (lf 9076626827968315326484) (lf 7584211049) (lf 7584211049))) (node (node (lf 12013707411) (lf 8264852992934283558928) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558581) (lf 1135001672419491884) (lf 35737953558581) (lf 35737953558581)) (node (lf 5973385289) (lf 1130531064315183192) (lf 5973385289) (lf 5973385289)) (node (lf 2072701) (lf 891802890870751264) (lf 2072701) (lf 2072701))) (node (node (lf 84122774184073) (lf 783709902878392344) (lf 84122774184073) (lf 84122774184073)) (node (lf 1135012671898681516) (lf 1008906378532159542) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 6510288929) (lf 135249057988616) (lf 6510288929) (lf 6510288929)) (node (lf 3375401) (lf 7305793448880598712356) (lf 3375401) (lf 3375401)))) (node (node (node (lf 2483200005) (lf 3391869) (lf 8560172056890246201400) (lf 2483200005)) (node (lf 7046897701) (lf 138550545711156) (lf 7046897701) (lf 7046897701)) (node (lf 7047159881) (lf 16845488142) (lf 7047159881) (lf 7047159881)) (node (lf 15772246187) (lf 6789140487533087719438) (lf 15772246187) (lf 15772246187))) (node (node (lf 774698310208405636) (lf 819750800632234030) (lf 9076897090125446414440) (lf 774698310208405636)) (node (lf 93091568025198314593337364) (lf 7527082316872943042590) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1744981) (lf 1107976778201088038) (lf 1744981) (lf 1744981)) (node (lf 16577880243) (lf 1044917583901622294) (lf 16577880243) (lf 16577880243))) (node (node (lf 117110136316053) (lf 819734302253563920) (lf 117110136316053) (lf 117110136316053)) (node (lf 532537) (lf 95662746697774) (lf 532537) (lf 532537)) (node (lf 778323) (lf 639585916024897544) (lf 778323) (lf 778323)) (node (lf 210014640521278) (lf 2097184) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1302683) (lf 864774696573861912) (lf 1302683) (lf 1302683)) (node (lf 12819292319) (lf 954868679756595264) (lf 12819292319) (lf 12819292319)) (node (lf 1876163) (lf 7969885227341442498568) (lf 1876163) (lf 1876163)) (node (lf 3522871) (lf 1153055656032239652) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4764803079) (lf 13087473688) (lf 9076843020541638803512) (lf 4764803079)) (node (lf 11068532865973856059428) (lf 131954281152576) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 130305886871749) (lf 1130531059751780372) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091621) (lf 134149948997646) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 87420906365063) (lf 1008913531800387648) (lf 87420906365063) (lf 87420906365063)) (node (lf 9002839869819446395028) (lf 864777995645616158) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704738771141) (lf 16375832692) (lf 134704738771141) (lf 134704738771141)) (node (lf 1135041812513849524) (lf 6789149499130388987926) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 87421443301523) (lf 1134986279256702992) (lf 87421443301523) (lf 87421443301523)) (node (lf 516139) (lf 7527091336166825705524) (lf 516139) (lf 516139)) (node (lf 2056395) (lf 8707538817509052563464) (lf 2056395) (lf 2056395)) (node (lf 3449251) (lf 1107994367903711264) (lf 3449251) (lf 3449251))) (node (node (lf 35736342749209) (lf 1008889885857857560) (lf 35736342749209) (lf 35736342749209)) (node (lf 140750441922744) (lf 1135023662652096584) (lf 140750441922744) (lf 140750441922744)) (node (lf 7315693637) (lf 1153051256106614792) (lf 7315693637) (lf 7315693637)) (node (lf 3227973) (lf 8707745999584586399782) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13356032135) (lf 589891) (lf 9076770969544670511172) (lf 13356032135)) (node (lf 11142328850567594852390) (lf 704590) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 61028197523471) (lf 2056224) (lf 61028197523471) (lf 61028197523471)) (node (lf 1957999) (lf 8707538824106122330132) (lf 1957999) (lf 1957999))) (node (node (lf 2214731791) (lf 95667175669776) (lf 2214731791) (lf 2214731791)) (node (lf 101717107957927) (lf 783720898934194220) (lf 101717107957927) (lf 101717107957927)) (node (lf 103366625961301253300994070) (lf 1044942876092203076) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986815065) (lf 8560181045397803286550) (lf 7986815065) (lf 7986815065))) (node (node (lf 18143619768329) (lf 131951596797976) (lf 18143619768329) (lf 18143619768329)) (node (lf 2056363) (lf 8855355988668131672116) (lf 2056363) (lf 2056363)) (node (lf 1826911) (lf 7305649318299359805448) (lf 1826911) (lf 1826911)) (node (lf 3277077) (lf 107763145932836) (lf 3277077) (lf 3277077))) (node (node (lf 1368227) (lf 95669054717996) (lf 1368227) (lf 1368227)) (node (lf 117111747289221) (lf 138546787303502) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927751) (lf 7305649320498383061004) (lf 7449927751) (lf 7449927751)) (node (lf 3424597) (lf 108864805060676) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597575) (lf 3457393) (lf 130857453863016) (lf 1597575)) (node (lf 819750800901554310) (lf 123156980039726) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5973286983) (lf 1130534357481406472) (lf 5973286983) (lf 5973286983)) (node (lf 860233) (lf 9076842996352382992396) (lf 860233) (lf 860233))) (node (node (lf 42334217707533) (lf 89620801503262) (lf 1153051260267364422) (lf 42334217707533)) (node (lf 16308936883) (lf 8264916051025648255006) (lf 16308936883) (lf 16308936883)) (node (lf 7584096273) (lf 1044925283906158628) (lf 7584096273) (lf 7584096273)) (node (lf 141303419363565) (lf 9076680871163843870740) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14161436819) (lf 9297933711458680799248) (lf 14161436819) (lf 14161436819)) (node (lf 4362543159) (lf 9298167914032467279916) (lf 4362543159) (lf 4362543159)) (node (lf 5973286937) (lf 1130533264412213352) (lf 5973286937) (lf 5973286937)) (node (lf 1711436585126035516) (lf 140748494503968) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 119309428007063) (lf 783709903817916440) (lf 119309428007063) (lf 119309428007063)) (node (lf 4362592287) (lf 8265060179407863906358) (lf 4362592287) (lf 4362592287)) (node (lf 1153045214564942040) (lf 7969822176946659196936) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3359023) (lf 7969885242734605287460) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10000343173) (lf 3539325) (lf 1153029269094957112) (lf 10000343173)) (node (lf 1400875) (lf 12214452278) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 1044920335231418382) (lf 1663051) (lf 1663051)) (node (lf 68727060930605) (lf 8560027918612425900046) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 918828891648401540) (lf 819754099167117364) (lf 1153056760912593012) (lf 918828891648401540)) (node (lf 99517816152213) (lf 8264952079822667284510) (lf 99517816152213) (lf 99517816152213)) (node (lf 48933972254741) (lf 16845930564) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389566549) (lf 140747554947094) (lf 8389566549) (lf 8389566549))) (node (node (lf 954862087250813074) (lf 7822284257551779889168) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 101717107974297) (lf 8265060175009817395246) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827037) (lf 666607513789169672) (lf 1827037) (lf 1827037)) (node (lf 141304224686273) (lf 891820483057057824) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 18144022421519) (lf 8855301930079440338968) (lf 18144022421519) (lf 18144022421519)) (node (lf 35738356228129) (lf 8265096213702441074752) (lf 35738356228129) (lf 35738356228129)) (node (lf 1892547) (lf 9076689871766028861448) (lf 1892547) (lf 1892547)) (node (lf 3473723) (lf 127554489745446) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2617434119) (lf 10603749406) (lf 9076897063737167347768) (lf 2617434119)) (node (lf 130303739125901) (lf 14227767368) (lf 130303739125901) (lf 130303739125901)) (node (lf 121509793800333) (lf 747682760361295894) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104396091565) (lf 8707745986390446866446) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 96217938911367) (lf 10939383880) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339772698647) (lf 918821191174160414) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002018649834406084) (lf 2097307) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 974935) (lf 118757322850326) (lf 974935) (lf 974935))) (node (node (lf 100615582834823) (lf 86871619387416) (lf 100615582834823) (lf 100615582834823)) (node (lf 1548467) (lf 7822284277342989189172) (lf 1548467) (lf 1548467)) (node (lf 6510321749) (lf 828737101985218568) (lf 6510321749) (lf 6510321749)) (node (lf 3178761) (lf 1098997064119549984) (lf 3178761) (lf 3178761))) (node (node (lf 53330676293663) (lf 95668115193886) (lf 53330676293663) (lf 53330676293663)) (node (lf 680003) (lf 1135030259721961544) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 7231790286609372577804) (lf 15906709733) (lf 15906709733)) (node (lf 3162439) (lf 9076770953051996094502) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4899086345) (lf 639043) (lf 9076843027138708570180) (lf 4899086345)) (node (lf 91277957943849737030778894) (lf 14227783764) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7583948877) (lf 108862053597216) (lf 7583948877) (lf 7583948877)) (node (lf 7449731119) (lf 882786895388737556) (lf 7449731119) (lf 7449731119))) (node (node (lf 2214731785) (lf 9664266256) (lf 2214731785) (lf 2214731785)) (node (lf 101717107859607) (lf 810742496698466348) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038389123694614) (lf 1130537660042870852) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7852597305) (lf 8781623039076013375510) (lf 7852597305) (lf 7852597305))) (node (node (lf 18143619751945) (lf 7084261376612771282968) (lf 18143619751945) (lf 18143619751945)) (node (lf 4362575925) (lf 1008905279020646452) (lf 4362575925) (lf 4362575925)) (node (lf 6510338079) (lf 6789149491433807593480) (lf 6510338079) (lf 6510338079)) (node (lf 3424537) (lf 129753378816036) (lf 3424537) (lf 3424537))) (node (node (lf 3557138469) (lf 11543314476) (lf 3557138469) (lf 3557138469)) (node (lf 1026937276495052932) (lf 9298239993616737894484) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6912794663) (lf 101164465455116) (lf 6912794663) (lf 6912794663)) (node (lf 3277145) (lf 130855037943876) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 90119) (lf 3318163) (lf 129755660517446) (lf 90119)) (node (lf 810742502000967812) (lf 123156845821996) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 98531217785703672605851654) (lf 738675560167014408) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577847527) (lf 130851279847436) (lf 16577847527) (lf 16577847527))) (node (node (lf 684626317392527492) (lf 704579) (lf 8560262136579375169606) (lf 684626317392527492)) (node (lf 131403384938639) (lf 16107044950) (lf 131403384938639) (lf 131403384938639)) (node (lf 7584096335) (lf 138004547862560) (lf 7584096335) (lf 7584096335)) (node (lf 1080995317913796782) (lf 90169885884436) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 9731948684) (lf 123154966773776) (lf 9731948684) (lf 9731948684)) (node (lf 7010591510958326464662) (lf 864785691690139692) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106603545) (lf 1130531063107223622) (lf 48934106603545) (lf 48934106603545)) (node (lf 1693418338862694456) (lf 1153049058022850582) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 48932092846101) (lf 9297870665461944008728) (lf 48932092846101) (lf 48932092846101)) (node (lf 8389107757) (lf 7527136373262611120182) (lf 8389107757) (lf 8389107757)) (node (lf 6375989279) (lf 107761266884616) (lf 6375989279) (lf 6375989279)) (node (lf 3178785) (lf 7231952429390097743908) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597587) (lf 3424633) (lf 135255768875116) (lf 1597587)) (node (lf 3825524773) (lf 12080185396) (lf 3825524773) (lf 3825524773)) (node (lf 57729259986953) (lf 16845471756) (lf 57729259986953) (lf 57729259986953)) (node (lf 16108036326) (lf 6051207674188580175886) (lf 16108036326) (lf 16108036326))) (node (node (lf 95117487743115) (lf 819749701120606252) (lf 9003056061838852423768) (lf 95117487743115)) (node (lf 1482805) (lf 783713201815928862) (lf 1482805) (lf 1482805)) (node (lf 12396716473472743178256) (lf 891803996086911014) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 140753663541480) (lf 1153055654958497812) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 46732801122309) (lf 8264925050528321617936) (lf 46732801122309) (lf 46732801122309)) (node (lf 4362543157) (lf 8264961095818015064110) (lf 4362543157) (lf 4362543157)) (node (lf 14564360344) (lf 1130538762775740532) (lf 14564360344) (lf 14564360344)) (node (lf 9445872513900345131228) (lf 13288128544) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 828746454143238280) (lf 8264952076524132401176) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4228243487) (lf 1008906378532274230) (lf 4228243487) (lf 4228243487)) (node (lf 140752589652184) (lf 7305793433487435923464) (lf 140752589652184) (lf 140752589652184)) (node (lf 3375413) (lf 1153030367264423972) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221601413) (lf 3473791) (lf 1153030368606601272) (lf 13221601413)) (node (lf 11745452171) (lf 138550679928886) (lf 11745452171) (lf 11745452171)) (node (lf 1679437) (lf 85222083526676) (lf 1679437) (lf 1679437)) (node (lf 110016824881924623227781164) (lf 91268994875406) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 25840603750411) (lf 100066497577014) (lf 25840603750411) (lf 25840603750411)) (node (lf 134702591025317) (lf 7822239229252087496734) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726248130400632852) (lf 15570526312) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 134706483601589) (lf 7305649325995941199894) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 30238650343447) (lf 7822338300747308433424) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717040857240) (lf 1135002771931119662) (lf 101717040857240) (lf 101717040857240)) (node (lf 1827027) (lf 7969660047360073564168) (lf 1827027) (lf 1827027)) (node (lf 141304157438144) (lf 1098986069003108384) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 122606218043535) (lf 918817892102406168) (lf 122606218043535) (lf 122606218043535)) (node (lf 1441187618913452064) (lf 954875276826345544) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 1990851) (lf 1153040260990173192) (lf 1990851) (lf 1990851)) (node (lf 3440961) (lf 17181229094) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208302727) (lf 12080930868) (lf 8707755023276515573828) (lf 11208302727)) (node (lf 1062944631225090188) (lf 13690847308) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1062970472097464460) (lf 1044920335768289302) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104127393965) (lf 8560262105793049591822) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 783713206245908614) (lf 7526956208386795044880) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 65424633258007) (lf 1134993975838097438) (lf 65424633258007) (lf 65424633258007)) (node (lf 9003002018649834291348) (lf 1130537659237564472) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 135805928259766) (lf 8781478923887937257494) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 819742003801809042) (lf 105563317338136) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1564843) (lf 954862082686779444) (lf 1564843) (lf 1564843)) (node (lf 8389369933) (lf 1062924286098145288) (lf 8389369933) (lf 8389369933)) (node (lf 3244301) (lf 91270471270436) (lf 3244301) (lf 3244301))) (node (node (lf 10625612834976808763408) (lf 112160789856286) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1613893) (lf 1008918473160179788) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 7305586270103599759372) (lf 15906676933) (lf 15906676933)) (node (lf 3457359) (lf 108863999754296) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1138821) (lf 3490145) (lf 127557845188696) (lf 1138821)) (node (lf 8412526040113556504708) (lf 100067235512366) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13356253318) (lf 882790748243132424) (lf 13356253318) (lf 13356253318)) (node (lf 16577781927) (lf 8781478918390379118604) (lf 16577781927) (lf 16577781927))) (node (node (lf 83572548509828) (lf 15033983072) (lf 9076770970644182138950) (lf 83572548509828)) (node (lf 1071961176664260750) (lf 138554572243056) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7583932489) (lf 138005219033120) (lf 7583932489) (lf 7583932489)) (node (lf 1974385) (lf 101165002326036) (lf 1974385) (lf 1974385))) (node (node (lf 1543675923) (lf 6715326490739862650896) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 1080958476085690412) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106505241) (lf 1107994370387132486) (lf 48934106505241) (lf 48934106505241)) (node (lf 2072827) (lf 11006148640) (lf 2072827) (lf 2072827))) (node (node (lf 48932092846089) (lf 8264916047727113371672) (lf 48932092846089) (lf 48932092846089)) (node (lf 12685058221) (lf 918834384642572342) (lf 12685058221) (lf 12685058221)) (node (lf 1843297) (lf 129751499767816) (lf 1843297) (lf 1843297)) (node (lf 3309861) (lf 9002839860469435924516) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 17181868148) (lf 1409359877)) (node (lf 7046897703) (lf 12080300084) (lf 7046897703) (lf 7046897703)) (node (lf 57730333745221) (lf 738675560569667598) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726091) (lf 891790796242812942) (lf 15906726091) (lf 15906726091))) (node (node (lf 112709673787525) (lf 1008900885470511148) (lf 1153056759033544792) (lf 112709673787525)) (node (lf 64325255864341) (lf 8855220868584682405918) (lf 64325255864341) (lf 64325255864341)) (node (lf 14295916691) (lf 1044926383417786406) (lf 14295916691) (lf 14295916691)) (node (lf 16443662547) (lf 882787994900365334) (lf 16443662547) (lf 16443662547))) (node (node (lf 117110136283283) (lf 7822230214356251344912) (lf 117110136283283) (lf 117110136283283)) (node (lf 466997) (lf 864786791738638382) (lf 466997) (lf 466997)) (node (lf 761939) (lf 6789032397843495747592) (lf 761939) (lf 761939)) (node (lf 9335178535360133824700) (lf 15972810784) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 972878684850667656) (lf 8264961083723387158552) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953575599) (lf 105558351347776) (lf 12953575599) (lf 12953575599)) (node (lf 1892581) (lf 9002893888271801679880) (lf 1892581) (lf 1892581)) (node (lf 3424567) (lf 9076843009546522525732) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7231862348606289805445) (lf 9664225296) (lf 9076770962947600744504) (lf 7231862348606289805445)) (node (lf 59926403964965) (lf 116561118134336) (lf 59926403964965) (lf 59926403964965)) (node (lf 5167947789) (lf 16845537300) (lf 5167947789) (lf 5167947789)) (node (lf 139104127639757) (lf 118756785979406) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 81605370651179753903570950) (lf 1135007172595253302) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 6936804533563976614036) (lf 9297978755151535980574) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704470319301) (lf 15972810779) (lf 134704470319301) (lf 134704470319301)) (node (lf 134705544077493) (lf 9002749780780306956310) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 47832447049751) (lf 79170609201168) (lf 47832447049751) (lf 47832447049751)) (node (lf 499763) (lf 1080959575597432878) (lf 499763) (lf 499763)) (node (lf 1728715) (lf 6789077433839769534472) (lf 1728715) (lf 1728715)) (node (lf 3162371) (lf 1062958370958917664) (lf 3162371) (lf 3162371))) (node (node (lf 999903581552459918) (lf 1080947480969461784) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1153027620231151800) (lf 123151745400904) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852597349) (lf 1153049057083326472) (lf 7852597349) (lf 7852597349)) (node (lf 3547567) (lf 8707691956389057855526) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355835527) (lf 12885450816) (lf 8560262135479863541828) (lf 13355835527)) (node (lf 61026049810471) (lf 131955086458956) (lf 61026049810471) (lf 61026049810471)) (node (lf 7449731143) (lf 91269867290656) (lf 7449731143) (lf 7449731143)) (node (lf 9298240007368015970476) (lf 9003083042754686468110) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1140973581) (lf 9297843639466133225488) (lf 1140973581) (lf 1140973581)) (node (lf 93696104730989123407855638) (lf 1008893184392740894) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 47834326425623) (lf 1130512371275055172) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986913385) (lf 8707745990788493377558) (lf 7986913385) (lf 7986913385))) (node (node (lf 1253401) (lf 116558433779736) (lf 1253401) (lf 1253401)) (node (lf 1466523) (lf 7822338320538517733428) (lf 1466523) (lf 1466523)) (node (lf 14832804045) (lf 6125057697579801018376) (lf 14832804045) (lf 14832804045)) (node (lf 3244303) (lf 8560036937906308562980) (lf 3244303) (lf 3244303))) (node (node (lf 303139) (lf 123155906297886) (lf 303139) (lf 303139)) (node (lf 97926681115941660810297348) (lf 1135023662652096590) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369543845) (lf 140746883858444) (lf 15369543845) (lf 15369543845)) (node (lf 3260753) (lf 130854232637496) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1138823) (lf 3342691) (lf 135254426697816) (lf 1138823)) (node (lf 100617059360903) (lf 11677581358) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166964805) (lf 1130522262853320712) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584161865) (lf 7969885229540465754124) (lf 7584161865) (lf 7584161865))) (node (node (lf 11476787339) (lf 783715955963707422) (lf 9003056051943247773766) (lf 11476787339)) (node (lf 3691421747) (lf 774706002561171486) (lf 3691421747) (lf 3691421747)) (node (lf 7584096329) (lf 1130504672546062372) (lf 7584096329) (lf 7584096329)) (node (lf 7584194665) (lf 7305793440084505690132) (lf 7584194665) (lf 7584194665))) (node (node (lf 14161191059) (lf 9297870661063897497616) (lf 14161191059) (lf 14161191059)) (node (lf 3825655861) (lf 8265096202707324796972) (lf 3825655861) (lf 3825655861)) (node (lf 5973385241) (lf 1130533263338471512) (lf 5973385241) (lf 5973385241)) (node (lf 1711436585663037532) (lf 972867685371379744) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 119307280507029) (lf 7527055291976643887128) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564735) (lf 1135007169977581622) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517664) (lf 17180983304) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3457321) (lf 7969876235535350530084) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630683653) (lf 3416479) (lf 8707746009480191049784) (lf 4630683653)) (node (lf 7046733833) (lf 105565330604086) (lf 7046733833) (lf 7046733833)) (node (lf 5973286921) (lf 891797947900542990) (lf 5973286921) (lf 5973286921)) (node (lf 9224444023324234301610) (lf 7231862345302922264590) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918813498284261508) (lf 1008901984982138926) (lf 1153056760107286632) (lf 918813498284261508)) (node (lf 101716973740197) (lf 810734799580200990) (lf 101716973740197) (lf 101716973740197)) (node (lf 46734814781461) (lf 12349300792) (lf 46734814781461) (lf 46734814781461)) (node (lf 16309182643) (lf 1062931982679539734) (lf 16309182643) (lf 16309182643))) (node (node (lf 117110136283269) (lf 8264961079325340647440) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362543129) (lf 1008901980485648430) (lf 4362543129) (lf 4362543129)) (node (lf 778267) (lf 78074452492296) (lf 778267) (lf 778267)) (node (lf 210014103650366) (lf 891813885987192864) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1269907) (lf 7822284261949826400280) (lf 1269907) (lf 1269907)) (node (lf 12819226783) (lf 105558888267840) (lf 12819226783) (lf 12819226783)) (node (lf 1876131) (lf 8560181037701221892104) (lf 1876131) (lf 1876131)) (node (lf 3359035) (lf 101166210285606) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1543626759) (lf 783715955561054232) (lf 1153049060304551992) (lf 1543626759)) (node (lf 11068532865973856059404) (lf 138551351017536) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 112713566560397) (lf 1130537656821645332) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057823949) (lf 135249460641806) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 96216999387271) (lf 1080969474624847936) (lf 96216999387271) (lf 96216999387271)) (node (lf 9002857884217955877012) (lf 8265006123018195828766) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311307415701) (lf 16846323828) (lf 119311307415701) (lf 119311307415701)) (node (lf 1103514964915290292) (lf 7969741119849947774998) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 100615582834835) (lf 9298113855443775946768) (lf 100615582834835) (lf 100615582834835)) (node (lf 417835) (lf 819754093462863924) (lf 417835) (lf 417835)) (node (lf 1663131) (lf 8781325793804024987656) (lf 1663131) (lf 1663131)) (node (lf 3482023) (lf 140750776483872) (lf 3482023) (lf 3482023))) (node (node (lf 53328528793625) (lf 1080947480969527320) (lf 53328528793625) (lf 53328528793625)) (node (lf 140750441906360) (lf 123151745466440) (lf 140750441906360) (lf 140750441906360)) (node (lf 7315693605) (lf 639588115048153100) (lf 7315693605) (lf 7315693605)) (node (lf 3260741) (lf 7969885243834116915238) (lf 3260741) (lf 3260741)))) (node (node (node (lf 7305658333200028598407) (lf 1597512) (lf 8707908145663846449220) (lf 7305658333200028598407)) (node (lf 11142328842320922066958) (lf 15033172046) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 100949364644899552838074382) (lf 138001057775648) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584211023) (lf 738671705165398036) (lf 7584211023) (lf 7584211023))) (node (node (lf 18143082815497) (lf 98965710602256) (lf 18143082815497) (lf 18143082815497)) (node (lf 101717107957911) (lf 8264925065921484406828) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215151126) (lf 1130531062973005892) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986815033) (lf 8707754997987748134934) (lf 7986815033) (lf 7986815033))) (node (node (lf 31338296188951) (lf 138548666662936) (lf 31338296188951) (lf 31338296188951)) (node (lf 2056347) (lf 9298077846437966217268) (lf 2056347) (lf 2056347)) (node (lf 6510338135) (lf 8560027915313891016712) (lf 6510338135) (lf 6510338135)) (node (lf 3162391) (lf 108862657576996) (lf 3162391) (lf 3162391))) (node (node (lf 1400995) (lf 98967589650476) (lf 1400995) (lf 1400995)) (node (lf 1026937276964839618) (lf 1080987063388209230) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7449927719) (lf 7969732107153134878732) (lf 7449927719) (lf 7449927719)) (node (lf 3359063) (lf 118760409858116) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204363) (lf 3482023) (lf 134155988795496) (lf 1204363)) (node (lf 1035927981531652258) (lf 131953073193006) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7047028807) (lf 1130537656016338952) (lf 7047028807) (lf 7047028807)) (node (lf 131957033582820) (lf 1153052355886694412) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 42334217674757) (lf 1008895937332641822) (lf 1153052359779008582) (lf 42334217674757)) (node (lf 12282388627) (lf 6715398556030482104350) (lf 12282388627) (lf 12282388627)) (node (lf 12396644405983100600336) (lf 1130537657895387172) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 141303419363561) (lf 8560181044298291658772) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7748434236364146507923) (lf 6715398548333900709904) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362543159) (lf 8264952088618760306734) (lf 4362543159) (lf 4362543159)) (node (lf 103971162662587912732344344) (lf 1130534363923857512) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 14020088509751603462204) (lf 11140382752) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 101715094446217) (lf 8264925054926368129048) (lf 101715094446217) (lf 101715094446217)) (node (lf 532543) (lf 9298077847537477845046) (lf 532543) (lf 532543)) (node (lf 123709958095064) (lf 8560117987306438590472) (lf 123709958095064) (lf 123709958095064)) (node (lf 3408175) (lf 8560181053094384680996) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11074084997) (lf 3359103) (lf 7969885253729721565240) (lf 11074084997)) (node (lf 3154485291) (lf 116560447045686) (lf 3154485291) (lf 3154485291)) (node (lf 5302231115) (lf 1071941932995690510) (lf 5302231115) (lf 5302231115)) (node (lf 62129722466349) (lf 8707601871202370748430) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1171471) (lf 1008905283517022260) (lf 1171471) (lf 1171471)) (node (lf 134702322573477) (lf 9297969747952281223198) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327403610133) (lf 13288824902) (lf 64327403610133) (lf 64327403610133)) (node (lf 8389566517) (lf 6125057705276382412822) (lf 8389566517) (lf 8389566517))) (node (node (lf 7822230218758660702340) (lf 8265006115321614434320) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106115288719513) (lf 954858784151945262) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810643) (lf 81372987424776) (lf 1810643) (lf 1810643)) (node (lf 141304224555201) (lf 972885277557686304) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 86441664369572614550798358) (lf 9298023787849274884120) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1441187619047702584) (lf 9298113881832055013440) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892515) (lf 1153030365385375752) (lf 1892515) (lf 1892515)) (node (lf 3522875) (lf 129753513033766) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4764917767) (lf 13087522846) (lf 1153055657374416952) (lf 4764917767)) (node (lf 130304812884133) (lf 704584) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886822541) (lf 10403102742) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057627309) (lf 7969885230639977381902) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 6420178585566483398790) (lf 123156241842254) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 65424767508519) (lf 8265060166213724373022) (lf 65424767508519) (lf 65424767508519)) (node (lf 8117540287063797563540) (lf 2097403) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 974903) (lf 127553416003606) (lf 974903) (lf 974903))) (node (node (lf 100615985488019) (lf 94568200896536) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548459) (lf 864790090273521716) (lf 1548459) (lf 1548459)) (node (lf 6510321741) (lf 882780298318970888) (lf 6510321741) (lf 6510321741)) (node (lf 3211529) (lf 140751984590880) (lf 3211529) (lf 3211529))) (node (node (lf 35736342700049) (lf 98966650126366) (lf 35736342700049) (lf 35736342700049)) (node (lf 1614019) (lf 1008918473160114252) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 7305577262904345001996) (lf 16443580645) (lf 16443580645)) (node (lf 3211591) (lf 8707908129171172032550) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4899151881) (lf 1597518) (lf 1153049061109858372) (lf 4899151881)) (node (lf 96218744414351) (lf 123159530176596) (lf 96218744414351) (lf 96218744414351)) (node (lf 5302231057) (lf 138001997414432) (lf 5302231057) (lf 5302231057)) (node (lf 132507192090799) (lf 891794094777696276) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 79724190736521) (lf 112159850332176) (lf 79724190736521) (lf 79724190736521)) (node (lf 135802102669479) (lf 8264952087519248678956) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777753) (lf 1130538759554515012) (lf 1777753) (lf 1777753)) (node (lf 7852466233) (lf 9076770944255903072278) (lf 7852466233) (lf 7852466233))) (node (node (lf 31338296188949) (lf 711652308840333336) (lf 31338296188949) (lf 31338296188949)) (node (lf 4362575917) (lf 8855446060660679245876) (lf 4362575917) (lf 4362575917)) (node (lf 6376054863) (lf 8560036922513145774088) (lf 6376054863) (lf 6376054863)) (node (lf 3359007) (lf 130852890460196) (lf 3359007) (lf 3359007))) (node (node (lf 88255274414894044026257412) (lf 112161729380396) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670172895966150788) (lf 9298240000213807661152) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040927463) (lf 107761535320076) (lf 16040927463) (lf 16040927463)) (node (lf 3359067) (lf 134153572876356) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 155659) (lf 3375457) (lf 130855172161606) (lf 155659)) (node (lf 1026919682631049378) (lf 131952938975276) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 98531217821732469624815622) (lf 747682759421771784) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 134149814779916) (lf 16040911047) (lf 16040911047))) (node (node (lf 79174032212100) (lf 1597526) (lf 8707836089169320017990) (lf 79174032212100)) (node (lf 855780147877691534) (lf 16912449622) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6510206993) (lf 130852286480416) (lf 6510206993) (lf 6510206993)) (node (lf 131957436268718) (lf 7231862348601457147924) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 9731948680) (lf 131951059927056) (lf 9731948680) (lf 9731948680)) (node (lf 9076653869361651925158) (lf 864785692227010604) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288983) (lf 1130533262130511942) (lf 6510288983) (lf 6510288983)) (node (lf 13872483031964266987576) (lf 9076897045045469675542) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 31338296188937) (lf 6420241640352802766872) (lf 31338296188937) (lf 31338296188937)) (node (lf 12953559221) (lf 7822284278442500816950) (lf 12953559221) (lf 12953559221)) (node (lf 778271) (lf 108860778528776) (lf 778271) (lf 778271)) (node (lf 3211553) (lf 7305739405685070168100) (lf 3211553) (lf 3211553)))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 134156391448686) (lf 7158066364012550996100)) (node (lf 2617548809) (lf 112162266251316) (lf 2617548809) (lf 2617548809)) (node (lf 5973286981) (lf 1130531059214909452) (lf 5973286981) (lf 5973286981)) (node (lf 16108036324) (lf 82472901722126) (lf 16108036324) (lf 16108036324))) (node (node (lf 112709673787531) (lf 864785697394393132) (lf 9076843038133824847960) (lf 112709673787531)) (node (lf 64324987412517) (lf 7822203200455068467230) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728595) (lf 1130512369261789222) (lf 1728595) (lf 1728595)) (node (lf 140753663525096) (lf 738672804677025814) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 83418980840614172431630340) (lf 8855220860888101011472) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737953542169) (lf 7527136368864564609070) (lf 35737953542169) (lf 35737953542169)) (node (lf 15034163352) (lf 5460866824533992112136) (lf 15034163352) (lf 15034163352)) (node (lf 9445872513900345131196) (lf 14496235552) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 972861642219094152) (lf 7084369463003828371480) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 516143) (lf 1080963973643943990) (lf 516143) (lf 516143)) (node (lf 843877) (lf 7969876220142187741192) (lf 843877) (lf 843877)) (node (lf 3391797) (lf 8560262117887677497380) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074183301) (lf 3506559) (lf 8560262128882793775160) (lf 11074183301)) (node (lf 15772016811) (lf 12885491776) (lf 15772016811) (lf 15772016811)) (node (lf 5167996997) (lf 1130493676355878932) (lf 5167996997) (lf 5167996997)) (node (lf 139104396091627) (lf 101164599672846) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 25840603750407) (lf 1008906383028650038) (lf 25840603750407) (lf 25840603750407)) (node (lf 134702591025301) (lf 819741999371829278) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311307530437) (lf 16846225512) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104664461525) (lf 7969732112650693017622) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 47830836387863) (lf 8855355968876922372112) (lf 47830836387863) (lf 47830836387863)) (node (lf 105565532897432) (lf 8265096203806836424750) (lf 105565532897432) (lf 105565532897432)) (node (lf 1827019) (lf 8559955857719852957704) (lf 1827019) (lf 1827019)) (node (lf 1157563658807279808) (lf 140750642249760) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 855771350710796430) (lf 8855355973274968883224) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 141300197744825) (lf 1008918473160097864) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990819) (lf 8707908112678497615880) (lf 1990819) (lf 1990819)) (node (lf 3473729) (lf 7305739406784581795878) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13355786375) (lf 13087703092) (lf 9002902928456405270596) (lf 13355786375)) (node (lf 1062952877763674252) (lf 116561923440716) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8707854107422429315212) (lf 1071941933532561430) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007368016167116) (lf 8781623034677966864398) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 783713206178758790) (lf 684626313432203280) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 65424633159703) (lf 954849988193189918) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254343) (lf 1130538758749208632) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577872054) (lf 7305793441184017317910) (lf 16577872054) (lf 16577872054))) (node (node (lf 819738705199775878) (lf 10201137176) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1564827) (lf 1008905279020531764) (lf 1564827) (lf 1564827)) (node (lf 15101305045) (lf 1071931485487104008) (lf 15101305045) (lf 15101305045)) (node (lf 3260685) (lf 6789149506826970382372) (lf 3260685) (lf 3260685))) (node (node (lf 10625756950164884619280) (lf 10603839518) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 46734412161093) (lf 8855446073854818779212) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 738667307118886924) (lf 15906676901) (lf 15906676901)) (node (lf 3178833) (lf 118759604551736) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 129756868477016) (lf 1204357)) (node (lf 1368103) (lf 105564793733166) (lf 1368103) (lf 1368103)) (node (lf 126457193447558) (lf 1130511267736879112) (lf 126457193447558) (lf 126457193447558)) (node (lf 15503777959) (lf 9076626823570268815372) (lf 15503777959) (lf 15503777959))) (node (node (lf 1006739467) (lf 16107462768) (lf 1153040265150922822) (lf 1006739467)) (node (lf 1071961176664227982) (lf 6715389548831227346974) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5167980561) (lf 747687708499165220) (lf 5167980561) (lf 5167980561)) (node (lf 62129856946281) (lf 127553281785876) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3422740499) (lf 7084261372214724771856) (lf 3422740499) (lf 3422740499)) (node (lf 9076653868811560468630) (lf 8265060173910305767468) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973401625) (lf 1130538759688732742) (lf 5973401625) (lf 5973401625)) (node (lf 2056435) (lf 828752495148040224) (lf 2056435) (lf 2056435))) (node (node (lf 84628054252200188107210772) (lf 9297933715856727310360) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16980091061) (lf 100060793208886) (lf 16980091061) (lf 16980091061)) (node (lf 6510321753) (lf 130851011411976) (lf 6510321753) (lf 6510321753)) (node (lf 3162407) (lf 9076626836764408348708) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 17181884534) (lf 1409392645)) (node (lf 7046750217) (lf 123157382692916) (lf 7046750217) (lf 7046750217)) (node (lf 48933166948361) (lf 747682759824424974) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726059) (lf 6125057700878335901710) (lf 15906726059) (lf 15906726059))) (node (node (lf 112711552868493) (lf 1135001675037114412) (lf 9076870068527682142312) (lf 112711552868493)) (node (lf 64324987297813) (lf 9297942726354516951070) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309182611) (lf 1071947981182058534) (lf 16309182611) (lf 16309182611)) (node (lf 16443662515) (lf 891795194289324054) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516071190661) (lf 8264952072126085890064) (lf 99516071190661) (lf 99516071190661)) (node (lf 3825639449) (lf 8265006131814288850990) (lf 3825639449) (lf 3825639449)) (node (lf 761931) (lf 7305541231908302716936) (lf 761931) (lf 761931)) (node (lf 210014640652382) (lf 16375513120) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 972878684850651272) (lf 9297978751853001097240) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953575583) (lf 918839882334961728) (lf 12953575583) (lf 12953575583)) (node (lf 1925349) (lf 9076680864566774104072) (lf 1925349) (lf 1925349)) (node (lf 3473719) (lf 9076870031144286797860) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1543577607) (lf 13087408144) (lf 8707908139066776682552) (lf 1543577607)) (node (lf 59926403915789) (lf 12885606464) (lf 59926403915789) (lf 59926403915789)) (node (lf 7315496973) (lf 1130504671472320532) (lf 7315496973) (lf 7315496973)) (node (lf 139104127639725) (lf 129751902421006) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 87420906365067) (lf 105564055650368) (lf 87420906365067) (lf 87420906365067)) (node (lf 9002857885867424759972) (lf 864777995108745246) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705007239381) (lf 15973179502) (lf 134705007239381) (lf 134705007239381)) (node (lf 1135041812513980628) (lf 9076536757075279380502) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 84022336846697872777953286) (lf 1008885487811280912) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 499755) (lf 8855446057362144362542) (lf 499755) (lf 499755)) (node (lf 2056403) (lf 7231799291609604079624) (lf 2056403) (lf 2056403)) (node (lf 3260675) (lf 1071965570347876384) (lf 3260675) (lf 3260675))) (node (node (lf 8191210140077751713934) (lf 1134990677303214104) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1153027620231151800) (lf 131948912164936) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258181) (lf 8781713103371979554824) (lf 7047258181) (lf 7047258181)) (node (lf 3178821) (lf 9002839861568947552294) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208417415) (lf 13087801408) (lf 8707836088069808390212) (lf 11208417415)) (node (lf 61026049777679) (lf 138552156323916) (lf 61026049777679) (lf 61026049777679)) (node (lf 5302181903) (lf 137999849668640) (lf 5302181903) (lf 5302181903)) (node (lf 9298226494919463764140) (lf 6051207677487115059220) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 18143082831881) (lf 86871082516496) (lf 18143082831881) (lf 18143082831881)) (node (lf 93696104703966975552176150) (lf 8855446048566051340318) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65426780905495) (lf 972885282054144068) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986913369) (lf 9076680872263355498518) (lf 7986913369) (lf 7986913369))) (node (node (lf 18143619768341) (lf 10201251864) (lf 18143619768341) (lf 18143619768341)) (node (lf 2056371) (lf 918833285802065972) (lf 2056371) (lf 2056371)) (node (lf 16980353237) (lf 90169080578056) (lf 16980353237) (lf 16980353237)) (node (lf 3260687) (lf 9002758795676143108132) (lf 3260687) (lf 3260687))) (node (node (lf 319523) (lf 131951999451166) (lf 319523) (lf 319523)) (node (lf 97926681115943859833552900) (lf 123151745466446) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274567) (lf 90169349013516) (lf 7047274567) (lf 7047274567)) (node (lf 3375445) (lf 134152767569976) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204359) (lf 3244397) (lf 17181638744) (lf 1204359)) (node (lf 127005875364007) (lf 116559910174766) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259987013) (lf 1044920334828765192) (lf 57729259987013) (lf 57729259987013)) (node (lf 925801) (lf 8707754992490189996044) (lf 925801) (lf 925801))) (node (node (lf 13624270987) (lf 810737553727979550) (lf 9076843028238220197958) (lf 13624270987)) (node (lf 12282405043) (lf 7822194193255813709854) (lf 12282405043) (lf 12282405043)) (node (lf 6510157841) (lf 891802896575283236) (lf 6510157841) (lf 6510157841)) (node (lf 1657386792662171752) (lf 8560172037099036901396) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 12013723795) (lf 7527046280379342618640) (lf 12013723795) (lf 12013723795)) (node (lf 31339772813337) (lf 1008900880974135340) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510288969) (lf 1130537661385048152) (lf 6510288969) (lf 6510288969)) (node (lf 1711436585663037500) (lf 1044925280483049504) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 101715094462601) (lf 783709903281045528) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362592311) (lf 7822338321638029361206) (lf 4362592311) (lf 4362592311)) (node (lf 141302345490649) (lf 7231952413996934955016) (lf 141302345490649) (lf 141302345490649)) (node (lf 3391789) (lf 8560172045895129923620) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630814725) (lf 3441021) (lf 8781532985775163473976) (lf 4630814725)) (node (lf 7046897673) (lf 12214403126) (lf 7046897673) (lf 7046897673)) (node (lf 7047028745) (lf 1130512367651176462) (lf 7047028745) (lf 7047028745)) (node (lf 1941613) (lf 7305649321597894688782) (lf 1941613) (lf 1941613))) (node (node (lf 918828891648401546) (lf 1008913530592428078) (lf 9076897093423981297774) (lf 918828891648401546)) (node (lf 101716973740181) (lf 7822230222052832739358) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327135158293) (lf 16845832248) (lf 64327135158293) (lf 64327135158293)) (node (lf 9224480056519836713138) (lf 1071939182068498454) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 810731505810817156) (lf 7527136352371890192400) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 466969) (lf 1135002771931070510) (lf 466969) (lf 466969)) (node (lf 680011) (lf 7969633025762309292040) (lf 680011) (lf 680011)) (node (lf 1720439936224313406) (lf 972878680487821344) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 1269899) (lf 864774697110732824) (lf 1269899) (lf 1269899)) (node (lf 864796144030826654) (lf 1008911876090347584) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1925351) (lf 8707754990291166740488) (lf 1925351) (lf 1925351)) (node (lf 3391803) (lf 107763280150566) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2617368583) (lf 864774695634100248) (lf 8781713129760258621496) (lf 2617368583)) (node (lf 95119232770189) (lf 13690830920) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886871693) (lf 85222217744406) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057823917) (lf 17181032462) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 96217938927759) (lf 1135012670153392192) (lf 96217938927759) (lf 96217938927759)) (node (lf 9002857885867424645268) (lf 86866653675550) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704738771093) (lf 16510050422) (lf 134704738771093) (lf 134704738771093)) (node (lf 1135041811574325428) (lf 107762206408726) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 87421443301511) (lf 9298167898639304491024) (lf 87421443301511) (lf 87421443301511)) (node (lf 11584834534455200006170) (lf 8264961099116549947444) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 9224371956932425629850) (lf 9076473698983914684424) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3547567) (lf 1044953867785797664) (lf 3547567) (lf 3547567))) (node (node (lf 35736342749201) (lf 8855446045267516456984) (lf 35736342749201) (lf 35736342749201)) (node (lf 565315) (lf 138546787303496) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 6051171644292049518604) (lf 7852564549) (lf 7852564549)) (node (lf 3293509) (lf 8560181054193896308774) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1122313) (lf 13691805772) (lf 8781695121958818873412) (lf 1122313)) (node (lf 11142328850567594852366) (lf 16107044942) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5302231113) (lf 107762541953056) (lf 5302231113) (lf 5302231113)) (node (lf 7584210991) (lf 9932374036) (lf 7584210991) (lf 7584210991))) (node (node (lf 1140957193) (lf 100065222246416) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091751) (lf 7084360466799689891884) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511405016791359471638) (lf 1130533261996294212) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986683961) (lf 9076689879462610255894) (lf 7986683961) (lf 7986683961))) (node (node (lf 48930482233367) (lf 6420178589958019465240) (lf 48930482233367) (lf 48930482233367)) (node (lf 9224227824150015983770) (lf 1008905279020580916) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510338127) (lf 9002749773083725561864) (lf 6510338127) (lf 6510338127)) (node (lf 3211543) (lf 118758262374436) (lf 3211543) (lf 3211543))) (node (node (lf 1466531) (lf 100067101294636) (lf 1466531) (lf 1466531)) (node (lf 954875284410613892) (lf 1008922871206690900) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7986798663) (lf 8560027917512914272268) (lf 7986798663) (lf 7986798663)) (node (lf 3424599) (lf 127556503011396) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335435) (lf 3252619) (lf 135255500439656) (lf 1335435)) (node (lf 1035923583015338118) (lf 138550143057966) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4899528713) (lf 1130538755527983112) (lf 4899528713) (lf 4899528713)) (node (lf 131957033582820) (lf 1153056753933271052) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 9887797105876965343236) (lf 1134996726899245086) (lf 9076897071433748742214) (lf 9887797105876965343236)) (node (lf 16308953267) (lf 7084333437505344225310) (lf 16308953267) (lf 16308953267)) (node (lf 12396716463577138528272) (lf 11141341222) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 141303419347177) (lf 8707754996888236507156) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1220629) (lf 7084333429808762830864) (lf 1220629) (lf 1220629)) (node (lf 3825655833) (lf 7084369475098456277038) (lf 3825655833) (lf 3825655833)) (node (lf 123709622493337) (lf 1130537662727225452) (lf 123709622493337) (lf 123709622493337)) (node (lf 141304224719085) (lf 882796790993436704) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 119307280490633) (lf 9297942723055982067736) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228309039) (lf 100061330128950) (lf 4228309039) (lf 4228309039)) (node (lf 1153045214564942040) (lf 8707691939896383438856) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3457327) (lf 8781541981979301953572) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221568645) (lf 3383707) (lf 8560181064089500958776) (lf 13221568645)) (node (lf 11745468587) (lf 12214517814) (lf 11745468587) (lf 11745468587)) (node (lf 15772262603) (lf 1130534357884059662) (lf 15772262603) (lf 15772262603)) (node (lf 68726792233005) (lf 8781388847497343172622) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 25840603766799) (lf 1080962877555081268) (lf 25840603766799) (lf 25840603766799)) (node (lf 103916265447589) (lf 819741998432305182) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327135043605) (lf 16845946950) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852433461) (lf 90170020102166) (lf 7852433461) (lf 7852433461))) (node (node (lf 954862087049461892) (lf 79170072281104) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106115288703129) (lf 95663283617838) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810635) (lf 6789068426640514777096) (lf 1810635) (lf 1810635)) (node (lf 141303419248833) (lf 1044942872669356064) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 86441664369572614550798350) (lf 83568118792216) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 11806208975238779568160) (lf 1008911876090413120) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990891) (lf 8560262102494514708488) (lf 1990891) (lf 1990891)) (node (lf 3350935) (lf 130853024677926) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4765048839) (lf 11544059948) (lf 1153056756886061112) (lf 4765048839)) (node (lf 130303739076749) (lf 15033172040) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970472097464516) (lf 16845553686) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104127590605) (lf 8560181040999756775438) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 711647915559436422) (lf 83572547584016) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 65424767508503) (lf 86867190595614) (lf 65424767508503) (lf 65424767508503)) (node (lf 9003002018649834406036) (lf 1130511270958104632) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986667575) (lf 130851950936086) (lf 7986667575) (lf 7986667575))) (node (node (lf 100615985488007) (lf 95667712540696) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548443) (lf 8265006135112823734324) (lf 1548443) (lf 1548443)) (node (lf 8389402717) (lf 891787497707929608) (lf 8389402717) (lf 8389402717)) (node (lf 3326217) (lf 1062977062656868384) (lf 3326217) (lf 3326217))) (node (node (lf 53328528744465) (lf 100066161770526) (lf 53328528744465) (lf 53328528744465)) (node (lf 1630403) (lf 1080976068271784012) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 6051207673089068548108) (lf 15638241477) (lf 15638241477)) (node (lf 3227975) (lf 9003056034351061729318) (lf 3227975) (lf 3227975)))) (node (node (node (lf 79791760533807327459983364) (lf 14228414548) (lf 9076897070334237114436) (lf 79791760533807327459983364)) (node (lf 131403384971431) (lf 131955623329876) (lf 131403384971431) (lf 131403384971431)) (node (lf 6510207049) (lf 118757658394656) (lf 6510207049) (lf 6510207049)) (node (lf 132507192058031) (lf 972858889278324756) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 79724123619464) (lf 9664315408) (lf 79724123619464) (lf 79724123619464)) (node (lf 135802102669463) (lf 8855247897879028072492) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348821) (lf 972886381565771846) (lf 53332287348821) (lf 53332287348821)) (node (lf 7047159865) (lf 8707908120375079010326) (lf 7047159865) (lf 7047159865))) (node (node (lf 48930482233365) (lf 711652309242986520) (lf 48930482233365) (lf 48930482233365)) (node (lf 8389140541) (lf 9298167918430513791028) (lf 8389140541) (lf 8389140541)) (node (lf 778327) (lf 8707610875103090622472) (lf 778327) (lf 778327)) (node (lf 3440927) (lf 134151425392676) (lf 3440927) (lf 3440927))) (node (node (lf 99517413499013) (lf 11543363628) (lf 99517413499013) (lf 99517413499013)) (node (lf 47834058006599) (lf 698139315229851656) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577798375) (lf 108861046964236) (lf 16577798375) (lf 16577798375)) (node (lf 3391835) (lf 135253084520516) (lf 3391835) (lf 3391835)))))))
set_option maxRecDepth 524288 in
private def p33628 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x134c8d7478f87ba1e3a2fbc5f709de101a903c199240b018c044440f8c160c36033840e86170c2c1b1830ca4071774311476d903e1db257bc00f001605823bcc00b02c5102e1ef840a85af20643bc42d385ae0d6c16947f580e61fd20c6c18316c20e1457b418386fe0dec1be8b00830305a473c81831e6d05a60c0818d1cfd05960b4801702c948060f8804304091b5e1cd857b23291b4e19b8333134519c636b85b10da519b633885af0cd947fe2b587390b411e6640e8798977b1af435f8bbca3fb1d0c2d151fb847a09da8fcc5ed041947de3158682a3eb024405941cd86be0d642c481cca3e70b541a1422387660ed411151f187620c128f7c11102c547b62d691eb8b5e1a0a8f4c5e508ba19c28f3c51112d9479604d8a6aa3c7024407046eb8e1a1d12373c6e70b721baa8f0c6650e81440e0d991030aad47661d691588b4b1cac8ec45a38b4a14ec2d151df8e7e03923dec84906ae1f343de51dd85da476e42187ad904e1eb28ecc97123af07444f651d5a3aa475c0f181d912f5475e8ea898303ae26e28eac1d103be077456a51d384c609a412080b4a3a30eb434143d587aa078c0ef8964a39f16242ce51cda39a07740eb895aa39b25940e889e0a397024405a51c989561ada8c1c09101bd376607980f91bb10ade15b8136a30346048c151c783ea090401351c5875a0f2a8e1c5fb080b0f6420250aba1561bec37c904ca157416c37f90aaa31706648c551c18de21bbc82351bf83e618242e451bd823212c28ddc105011546e63048065043d46de0458061020925564aa89310d7624b24aac6bd0d7e255241ec4c7235d1d76417875c8fb746a43f3475b8fb620b43ad47ef907a20fc3f751b599aa1bb466c51b3886e10746094ce5847e0a1a62ac46f127d0aa667282a918a946c641b87f3904e1fca8d7c3dd007e0fea8d6c5c90e1e1ac42ab483387320ef23a8c8330ea220242ca4825906e1c143a9c753104946ae2af871487d70f5c1f551a9905a1f6a8d3cf0d1e5208a478e4e7193b607544af4c65948e278c0e9896698a305ec0b981871ce1310e143868498033204628817b02de305c0318c6497ff310c600816f17fd310e0bd8173188546961c18716a34717f430e4c8b83e618242e4801b04411ab638786ac98ff322c63f86f3190146861eb85cf08520faa356c6ad0aad037611f809501b9467e36587288177044409c40b7816e003405d50e9876643a28cad1950b2946760d883a1028a06f28cdc1b1074a03240df5175873245d28ccc6db0e5d465e1c2863f0e3546561e09193901a203c3e441cb8366072a8c8c4f5231f1fdc3bf518d92e607444f7472b83be07644ad43d592e2077452841418ae21caa09dc13b001e0502001c0070006113404f43d383e200f42f582c5041502361ea835907a5022e046800b0115462e031808aa31301241fb441180e210428c3c735230b432c403477b904e1dea208c3df0c1610428c1d00d1fd21bdc80f5181a3023f9c37a9014a3031bfc3798ff0a2ff177c1fa517d83e60bec110517b8c06088214fc29f06ed45e62b68464a2ef0a5c183517586fe0f028b9c01d02c545c61ee81f10096009a8b7c23f04c11dc64178770987b30fc61e8556900b17b402583f88faf20143eb46e98d561ba28b6c60122ad45ae0898376a2d3009c04cc1b701311fee40c87fa881b0f7c206515f8c0e183c144477da2be1df28b3c673051945963158680a2c71834110516183e6088a8afc83f100d45760958131004d456e2df86d0a2b308fc146515787be10428aac3df0c1e10423b2c81f0ec9454e1c583d0a2a31f543b9c8190ee5205e40f8816a29f1aac367514d8ad211828a5c70d0e55452641787d08feb183c11047e5907e1fd23aac7550fc91e5e41a8796a28f434c40451458fea20fc41847f9901e1fe23fbc7530fed450e3fc880f0f6145061c49110a27f06cc0db80dea27b185c80d513b8d7a0e0c38c51398c2e07ec7bc51378c2e01e46c551358c5619a2899c311079544c63d48827106d44be11f8288a25b17fc30e46278b5a1b92312c6250b5a189a895c5b90b7e1a02894c5ad0b5e1a02893c58321b1449630286e48eb31d6441e8734a24717f4312512180f2356240dc7551035447e8658830a23b160c33a872ea2370e241e55119867e431a88bc34d05d9445619483bca22707d40fb8376a21f443c1df5111847e099a887c3c50e69430e33a90c2a21b11042ab510b8e1a0e44332872ca2130184043800d01bd441e87983bca20b0d0c79051038232072a3d3c8350f4d44061f083e30aad43fe25484f4a1fb0ad487b50fb852e43da87cc37f14c543de11f838d06ed43d619486bd077a1c5c879d0d30f8543c61c68266a1df259c0ee88faa1db0a5417650eb826606ba874c1b302b2072a873c5dd0c391e3e2f483fa8d1320b43c746878e660f141e140e58d0e16dc34440e381c6005407247cb90920ef43abc7570f951e8e3ab87a2a1cb19dc36e8730a1c71cd4870c27721bf21143cfc81d0f3d437633b90db8b0e1cd286cc6750e691e6e41f879aa1af044401350d583660732869c835106543463e090cf907e1df2866c8470f03203c3c050cb907e20f2864c35b060d431e1c383caa18b0e3413150c3873a160c39a90c187820f1641e883f0f810f0e1e2834b078542fe0d8857b073606f285ec43f08bd) (ReplayFast.packedGroup 6 0x482428f8de70c4a489c2fe85ff05ba38fc0e4854708ca1a7c7d2846f11fd4abe955806724f54a062fe9226a2d3071c0e4836306ca151c08e91689c7f244423f891285bb0c2c169874d1c7e4a0416e846f12654a066f98e891f3e3e84076847125014ab6763841b1d8937de00192ab00ce019494b8df71e2d4aae01f8105010d4a3e71d928f0346482471986fb1c814aa67ce8fab1d1611bc1568ab49933325c64c8556a54f3b2420e8ec49bef20640d19299033e05b48dc83d9083a01647648df71eda3a2c16d810d0376023c01781ef029e0b5c00452a59f564a06156892aa37320647ce92992412466637d8fa09c7f3af40dd8f0a8e9b3b040dd8f0e85bb0b6c16e8ece80074a0401c80032375169e1f585a70809000e3a68063000645b494080391c7d1d36031800322da4a0401f800f103e06640b18167076646e486a40579c6e104c71a4003a50200fc0078063254a4a9c8cc816302ce022c1d992a90006458c17d8e3108de3e747d186f51f0d000e0748039007e00a40018dd71c6a113486a853b0a8e118452b400388de3e746f98f931ed2023c1eb928b03de015c3e787d30e9a1d9400152a9a50200fc9528a58a3334a9c940803f00724a9471fc0831bce24fc8cc8e2908de3c4a6f3ce3f1c5203b46f352a580c64a92953c06308194a962069289a5123e742148f92a54710cc2138f96a53718943ef868d25354a860e9896aa53f141c28c89c0a53b17bc202529b8fd6128a94ccf8b083a3e1a94bce3b083a38da94acf75083a3de2949ce3b085238d2948c7db09454a3e71c84331c754a362ed861ca51711348d05289883a104c7cb52878bca0fe278bcf17083a3c4a942cf1508363c4a940c063081a481c93d9280a507482c3125281881a29647ba846f1c6149fe34e8624a4fb0c441698e89104e3e8293dcf7508363dda909d12b24b9482e39f808ca3af0ecc8e0c58921a946f61fd85e91c81467e71c86ff1c75466647d8e3f81e603e46eb483f88de11b471f481990323e6c20e8fa6906b151426f482f9ef208b47b2482d8c12087a413c2ad1449207e40f8f9b08263e5240fc42708363e4a40ec58d0a4d2066219841b1f3920560798e30902744048de480f83b61b5a111c1b30445203630292128bef0f642fb42b782260ada401c6ed2381061e0ef91d682d3061c0b448018e1a467a0fec57f233106fe0d881be83db07b40fe43e987ae0fa21f7c3d707dd07060d881c0837b06c40de421383de084a203c3d9080d10261ec84088f9b10b490547b38f9a1eca3c1c7cd0f051eee40787ba8f7f203c406475f8f7e1d7a3cac81d0f291ea641387a88f7320d43dc474f906a1d3a3fec83f0ff91eae41f87aa8f1320643c447eb903e1faa3b1c82f0ec51d36416874c8b5720542d547ff902616aa29cc8030a711ff63fe85388f77200429c47b98ffe14e21abc7b906ad1ede3dd83568e9f1edc1ab40098e9e00223a6c74d0011483e38f85e3241d49e62df8668a4ef17ec02f846f080949d6303840a827b068409e52738346022a8fcc1f123f1472638791c8a387017c8e141418e1a05028cdc585233546261ee9188a4e30eb488d517f87ba45fa08ec1b502391ade38786b6849307d4124421f83e6087a10ec1f30439110e1f08442a17f076c85f420d83e20832105c1f10415081e0f88206841307c4104421b83e6086a1fbc3dd07ed0ff61ee83fc8c6b1c4431a47298e1a1ca2393c70d0e4d1c963868724854707dc15144b187c612c2102c1f1040907260d981c8839f06cc0e741c78366071a396c70d0e590fe61ee83f887eb0f741fa516380de458a90dc06f243520161ee8804a21715c4885526f86d60d94183526d82a6009a935c7690f9d09a6067802684cb09941ae8268a41700d4905526980ce499e3039156881f0f7c20752658c56199a8f9c36306b247ca22dc5e508b546e62c48526a1f70ec487d428383760332110c06503e646e4304827f05060882931c06524491e463df8790a4c3110423242218442497e1798376a4bb1814371525b807e481a92cc09701c1495e042800d01c1458e0f9830322c5088e0f98223038d48960f992248fe320d43f8520b87ae173c90552558c1a0bf437451bd8d5a46f42ab5213a4261b8a1f6c3d707d948862f192208feb07cc3fa525389aa068429247f585f61fd2928c06d22ad48963069224a49f1aac926c60d0dc5492e038916c8997132c2ab52498ada137a923c601061b0f7c1864769905a1da2922c19f248700ec044521d8bbe4872003c007029d487626a921c8f6b20fc3da8356a48325f44c983b5038d48fe15684bf024d13960cf84e4a47b07cc3fa523b832602228bdc1f322f5139601d808489c3138429e84e487f70f741fd523986ba0a1a91bc6230b621b8a91ac3ab060a0d6c1e552338c06489a3bac82d0ee9116e1ee845aa46312b42ab522f8b7616f4013522d85ea0dda22dc04508ba0fe222ac45b08aa155a915c1f3044148a630092278bbe188a3aec75d00fd489617e82208d0b1a642fe8684a4471a648b2521d87ba4872910c6ab0e3e1b3a3e8c24706ed1d763ae87d0a43f1aac371521d80920fea90dc60322f948662fe868aa3e70ecc8f95217a2921f7209ec00b002e135c163813ca42b151c22f52138b7e1a0a908c5bf0d15483e33485bf0d9d48360399154a41712ec1f652098bd2)) (q (ReplayFast.packedGroup 6 0x1a24032892d811200e48dd482f807e02223f0c359061d1a26017808b01d21f846fb85930006149c2c692b3105e1a24786846f0376279a46dc03f106b177c1fc468980b211bc312868d11b63af401f85df244e17ec1fc85f10bfa11147678ecb094209bc3f386892352084c3708408905f37dc7ba47fb9f3e49fc7d247e19bee4a523bbc5470b411d3603280888be317fc31145939bee49ea111c5fd0c4500be718802f034637dc11180031eea11bc75f8f710b262b5c0e383b3075e2e3c18d8bac8b2706ec786451d875e071a017cdf70eee38dc0018e251c7213a401782231c52164c5ea85a3179649fc41f405f88de3a9c7638ebd0b264a6c93b402f9bee088c017803902da000c02f85f11c4a38ec71c8e370bde13a402e84070fc21fec5b1893f0a3a38d425c86f30dfe390472192551c6517c602f8df70446000c2f892630e9a11bc5e587711bea1f362778fa88ee33b1c2738ece8e9b3b147cd8f132556209c0dd8bd525662b622f8cebf0ee24aba02fcdf7044600bc01c816d00061d340ce87771c4a38847148e3b1c5e38e471b85f100be13a42c984070fba1f848a487fb0f9a24fc71a47779bee088c0018f751d7e1dc66fa8f768e9b1d348cf8e328e9b37dc11180030e991d9e1d981c68e9b3dd47b5882f1bea3b02141c0930169088e017816d00060a0c3a6819f034637dc944805711b6015441a81bb15861d9c0328603044648ac90182d905a624b42378f931d123e840868035055a12fc0a781270ee21dda496c32d15691d9e3a681a3033e37dc56188db00ae20d40dd928900721d9c040894d12824a244968b558bfe48da496cac311b6015c41a81bb061624b40e492b30a8a14ec2718520929b480c2dd85bd0bfa17fc7cf830b125a0724959854512992b0e7c384131f09253649681c706c60d641d7811d059a009c053894d09162ddc18a8ba0929b0ccc5d7492d86422b0a3b3c8db00ae1d3441a81bb01e64a240d1819f0ece0b4c47f847f08de3e4c7448f871f420ab425f892d0a3e24ba3b3c767128311bc7ba4767929a24440e3836306b20ebc3b082cd0ece1b6c7c748359e22104c789428380060a0c7128941252e38dc20d8e39033e068c90492331c4238cc72082d31c5e0ab416d9281107e20d24a0c06722da4a3a3b7cb3f029a2c823b5c065010d1d862ff921e850737dc141819f24f5088e032860304450a0e6fb802f0072000c14181a324120b4c3b085df07f620f428f92330ede1dac7898e751e1e3c2c78c846f05b60ab441acb55061620662ff92268ed7177c3b7803907f20fec2b6845b07ba06ec3b58081014e188c2de85fd004e3e7c08e8363038e279a3b5c1bb01e60b4c71f81c706b20ecc1d7872d0dce1d143b58f908edf3b0476686f10c4617fc76747618506068c90482d31bee3c5c94c80f30ec202048dc841d08de4a947454761850648240018df703460b4c94c92a71e2e06ec3b081c7076a0ecc10d882e8ed71d9c23f846f126a0b7c7d1476792560ca449c4761a55210748cc42dd853a0472141cdf7005e0f7401c8003250a206495680f30376177c1fd83f905064a047cf42838ada20640d482dd0506020447f42838ada206401c8087014e0a0c01342dd8b7a226c901883503910a0e256811d09be0d6c1b1829d05420a641a086250da21cec1e841e7905e3dc2017c16d00060b74141819f1bce00bc08288fa811f12fc5e2402f9bce00bc949924700ad00be6fb88db00aa1d84209846f1be23a1c788808f005e06ec066876b0ede1d8c3c4809f0916079a3b0c0551f2637cc7898031089a023c0dd809f0ec21d9c3b48789019a11fc0f348db9d8a104c761428385ba000c3a682831bae38d47128e3911b638dc02e84e91bbe38ec3a689409bbf00c42f7928b242e101a46dc06722da236c71d49438a9a1182141c283248e0b743a6800312863e6c7638f1508de06ec5e58ad709de071c7d483b30dcd250e6f38283248e0b743a680031bbe37d478992ab03763b247cf894324fe168a764cbcd25662b5a6efcddf1d4e3b14761859308de11345e68bc31cdf15a4230881f8a8e1672141cdf705ba1d340018de7103e01547ba846f050637d623784e91795209e27484eb1f45207e6ef8ea71d8e3b247628ec30b2611bc2268031251612743f587d285073e547d38df51e2a0a0c018926b25151d3640f806722da4a8c7ca84291f4d0b7616e874d1cde067c0d192091c4238cc72082d3104d39be001874d05ba38e47378e3b128338e40018e25248e38dc2748de7020a2502737ce25007e05b446d8e3700ba13a42f784070fc21fec49f8b638b2638a249fc51d0df212cc8de48db881e1bcc721474d85ba00fc1ee80031bee4ac40cf81a32412379c169927d08de24fc46d8b63010239bc8b48ad70e9a06ec95a5169839215148b44e6f9cde3b041568ecca56b39d41568f18a4fb49f47c352b19bee0b7400192b125664ad42378ec51e2606ec4f152b59bce041449f52b38b120722958cde705ba250e0828942850737d4763808f05054abe7ce8f9b0dfe3e1a62ac59317a9250e4a18c5525573e6c2c98f129ed73e247d3822d1ed53e7e238846f1f3d37de033840c85bb37dc16e92471c6e106c71c819f0346482471082d31bce38cc72082ad020a23d216ec03f1bee177c1fd83f90ada000c955808100ce0194957819f0346) (ReplayFast.packedGroup 6 0x210c3a98a63146e289436e86bd25614af642187ad07521b7414a82ed029a2f5a95dc08101cd1c5639f8a6124e2161c1d4871525561cd238ad2b90cee1c5295cd27114211c5639e871514c54ab630b83211fd1477e40f84648e2b1c54422879f1082434c1d4838923be0f2c1b183650756099c51b8637257204141a780bd042209ea8efc8450f3e210486983a907124ab447d80bf04ee08ec1e5826706c618dc95c47159082434c938838907960d8c1d5871514ae02bc4238781108a1e7c2c383a911f628dc05f81c104f20b6c8ef8feca5731c6c38b85630d721af495c52ad869e4ab447d47158aca18e489d87150d721aec95cca5b144a4ade09982d0a56b161c1d4867704221cd442188450f5a1e7c17481bb04f14ac630b8702a55f01ac01352ad817e09da955c6770cea2cca789c5b11e252d9635d86bd16c94aa603080e68f5f1e7c3d747b18f62259a947c65b2295445e36e91bd1f511ec60b681d525164a3c63291170f62297a94bc3230dba3ea435d851523791ec639f83d1233e0eac90585870752284451b8145254e1ec43c09296a54f084418886dd05e14a960308f90a5471974949c0af04cd445e88b80af14c20ea42c39293020a02f439a88470f0207040a38a5ca537298c94cc5632275445e52b8a5f14c24a4c2c383a90e6a2104421884721a61eb43c09299011a0f2c39e83ab14c628dc2b28639028a0c8c36e91170e354a661d4831125321cf453185650c7244ec38d8a25069a3c4451b81450dba0bb294cc58707520f448cf83ab142228dc0a2929783824a560648a58a52719d452c4bcd81922f32947c1d111f54a2e1c48c64a50b1624874527d8716467a7cfc3b51f3d49ee1d4873324ef43340df526b8c16102a933c67b0e69495642090d32275485e90b8a76a4a70b541b58262a483158c35d8718a4471b7485c52178cf628728f7d11f0e3146f638291bb8ea6210a8dcc7bb108d467e1d683d0a333142c846517d875a0a32264c4c90aad45a61ff84f8a1af435c3d251618dc21cca8a1c6dd02920bb286bd0cb1f51431e2c18fa987463e9636e87329f43151426d4f9f81ae47027cac0d705193e4e3a988369f2300f404447f98ff2211a7c7c5eb040d3e1641b87530e153dae7328f5703763be27b4c4430aad3c6613082430ccd3c5e26f84db1e2b01249434f138b7e199a788c3ab0672431a787c04704093c2e1d481c10e663b3e0a186d906113b362f082069d97081c10285ad0016087a764c07108193b161d5833d079d3b0e0c991ee9d8300f41044ebd80d2435a753c11305451f3603587cc9d1701b4933477180d61dc21f6c02d085e0fb2744c04304113a1e90b91c29c5f17b47174e7585da450c27a4e438016082a720c041027d001e0dd80069c7f01bc8be4e3d802e04da71dc0470bd60b2c10549cd939a11e44eb4e39808a0fda71bc5ed00960ff271ac3ab223138ce2df85af0da938be02583fa8fd70034221449f8fd6127c22288049c5313548c446358586082a2ecc5d907d510fe21f86349c4b0a5c1844e218c0249426fac6010c4537ce30186228be717cc029802b08da03dc202875b8eb601fa6f8c1a30111379e07e80869bbf00f40434dd78bd6082a5eac29707620c225e2c6070d412eb61c691108ed302bc23140cb82aa471a02ac5e10411001e02a87690eea001c0654b638ace137456fc5450b392b660cb920487db12ec1f64ac380c6021a55fc47911cd2ad6030808693ab00f413249a98bda082a4bec389079625361b28266928317b4104493f80c6065c042492d807a0812234c067010d118e231853f08d120b632e86a08f9b0a14304916084d3044413491ee8ee30a1441646b38ee213a43e644d1895e1acc08e44cb89a2132a417c33d07951fa62748ec08fcf0eac1e64031806211342d3c49f0fd21f9c8a491a90b4d209e306821e8ff7091c2e447db837613bc56f476d8e4619b23b3c4d907f91a262db86668bf7209c76245cd82aa009a2c9c5190a0e2752252c5fd244512868e187db093910262f283fc85eb0bd40b3413d875a0f3a066c56709b900be2b4845e8007000c032802f1259017e096811c80af00c4945400380ae00bc00180cd248e017c71b813d107e022c0748e2f0bf6389402d8e2908122704203816f02ee1f7c7108e390fd6487440e8e350c4a1a3434c84a5089638f2204c5fd09de48dc721413d80be03349238e371c5e000c7128057005e470c3ef87eb011603a471489bf02ee102471c405f80ae00bc00184a108de017c09e8ebc80bf1284017800300ae033402f846f027b04f44df405fa4ee1f7c3f5846f011603a402f84098c4a149c34684088943033492387fb019a491c7b48003005e015c7628c971e2606ec09e84a08947128c56c81451721128e0a48147157d04f65e58149028e2e3c3b38ad6819b38c400180571bee3afc017808b01d2041401c8f75234e079c044846f137e06ec0b781771eca11bc02a92770fba1f7c8a4876d019a00047bc8e851eee04f47bf85cd0a4a494c25983ed1ee512864be9241038e08441d989a8881316342514057805e1a242048e2f00ca455441780568813000c3448e250b2600bc02d893f248e38dc02b85fb0bbe236c222808b01d217c42938625244e390c2c6868d0bfa13bc41f84090fb6128249fd2971c764a4c20792091c861bb47204689805e))) (q (q (ReplayFast.packedGroup 6 0x18941888a57144a28dc1c0829503f64d04531933d0d7a44c29a0c617203244e432f82069f4b432c7d2533f8922297a86ec3a521b94cf631d871b0abe297a99dc38514c54ce62f38208a66f0eb488c4ea58e7a452a4c9c5650e351ef636e82950f7a1cca1abc99313c610ec4b383a906ae27ec7528a6307161cf48cf8a5925562844893823d01924382752c587070a18ec75288411086434c3fb871b0a5a29740a3850f0db613d2953d0cb1d4b20ec52c4993932629824e0c1231d49264e4f1835724160c4439f85a309fa161c1d4899307160e1c5128a5d14c61af436d89bf8e0a46ec399499393c6161c1d4919f07a20eac51b89930946296450886dd0cf64a9c8ed87369327161c1d489bf1382264c36e80c90cf64cd60a68737266743340e05167817a459a3d0c7a104ed4cc6037821a8f6f179c103435792ce075452f42e984220e840d883570f6e1eb43cf82e88f431e043d0532f842209c2898d13105614cb60fd825326570d5415853198d1a185c1969318a6531cec0465327840e17ac2f3872ca64b1b9480f5323867e02327d2c5791f494c862b29196a63f0d4415842b386a20aca98ec4a90a0613d298dc7f309894c663128fe8a62f08548f85315873a0ef2989c6570c961722988c08302114c3e1ce92c38afe4b0a986c6db26170e74399443b8876278a417c3ab105d4c263fc84f490531efc4145303a1961c562bc8fa888771c5421d8a468fdf12a428186db098a1fbc39952e18b02432c969c3a925854b461c892d2a59b15a42ce528b81564b3286cd0cb107716141d490d888774a2c38a8c65255a10ec41d92e1144a1af49688a62a5e315642b18a5b02662b7c26f52e1a55a20ec35c83331fce4bc49708a5aa5e30ccc1c6813305a20a4c14b92f090771ae41cd81b10a3e297452d858109521aec531910b14ae158436d873310821ee421e8a588ffb1dc4185443b8e2a4ab4632839b251610ec51287fd0a3e296c1c6930325a6298c87c85630e3220ec983c757260b0ccc1de530386664c12971c6770e694b3605280268ffb0e6c38a8c65255a075c47d843b144a1ff452c838d25c64b4c87c92cca5c7168c53087430ad64bec23d8a56a59b0e349698a6325c6296c2b187191062432c96487351f5215042a1867b146e43ec50847fd8b0a296221dc1d70e2a4ab4632843b065223ec52c858506f60e6c3fe839125a64b3297dc0af0cca477a82ec54708c91ff65318a5b06f64b8a21dc2a503ae23ec38a92ad251606c425992fb09fa29742c084a906524c1c1c88a630ce24c0c2b1929920ba295c41888370b3202bc3fe87f3087613041f28460a60f0ca425982a5260a4b4c3388feea60b298431286171fd139d614a8e74a607158427e8a63253220c441b87fd0fe64bfe22384c0a5f74a2c38a92ad064a12cc15292d10ce24b8482552d1864a0dec96852f58bca0fea978d2f5146d4a2e978928b25fe4bea980c5871f514bfe188834d07424bfa7c9c5630e0a3e4c38c52ff94b2161497ec3bd0f82432c7d252fba5160c4497a52f9877a4bde879871aa5eb0e842c386dd1f52210c3d682ed029a297273ac3a109fa147c52e8a5b0b02053436f84a91ce94bce0578108a5e31c5452352d38ad64b4a977c5e907f14bb6304821ca5d7161c974c6dd0e664b9e8dd8702a5171c54523928b25cb075c47d52d798ca28dc19d8a24a5171c5495692d72516291c1c8838d06f20c441cd8a63144a1af49718a5b220f441c94c52e38ace147c964859d1082151c86987190e2e159431b8a57015e1192970c50314b94b5e38a92ad0622319496b85590ace15ac523839b21f228dc52d8a630676289436092dfa20e1c6296bc715255a319496b8a46a5bb12b408e52db844e3eea96cc21501aa0a1a96bc311073628dc19d8a2506f64b5c965851f077a1f0486592c8a5af0dec1cd92d109fa147c52d86bf25a6298430b870b077a4b563ab882aa5a71ce494752d1873629642c292cd259f1ce42d152cd94c20ef43e090cb21b14b2e5318a250d7a0c4452d9299106220dc8658753259213f438286db14b94b262ce8573258f2974961c6db0e654ab652381db14bd42ee418913a85d30ba40dd827098ab161406481c08f6309842f3820a8e2b0e2438a90bb07960eac51b868d0c4a4ab238ac7b1067a28dc3d8833f062242ec38a8c54a56b0e248cf4c558b0e0ea451282950c2e1b7439988430f5a1d4c1768709029a315285dc58707521ec41c492b51d8a0f4404683ad06220cfc85d8a36a56b4b1c38a87b1256a0cf419f8a372586298a963c73b14c14ad695a8a62a58b1afc38252b5a56a0e241e583ab146e4b0e2c38fa91082434c52f92b98abe44ec51252b587120f2c1d58a3714c60e241e583630b0e0ea47d486dd1082210c86987ad0ea64ad495c8a5f0abe296c09982d10d721c641a683212583084417552b58d76297c28883210e091c562c383a90f620e2438a8ec5256a298451b920b07a20c4419f83ad217728945088f07852a1b7410882eb0f5a210c7d44bd78a3e066c373867117ae2d9485d8b918db61b745c84bd7972a2da45eb8bd30dba053435f8f06a56b0e243d887151d8a023451b8311067e467c5128a11052a4ad295fc6dd09fa1c1238ac58707521ec439f8715067a298495f87350e6619d436e8b8ea57f1cf439f87b10e2a0cf419f8a610622) (ReplayFast.packedGroup 6 0x331401e8c910452455464f475d836a06dc11a8237045e324465a8c9f22e21fd40288cb918ba10c40b8805701ee1d72996c1ff04c101460298051009e32f464f87f518b94c6611b8235196a18d464845d3800a33140da81b70ba6009c0f881f311b332441148c9e8ba7308c2aa854307ba0f7c65c8cbd08c2113420988d8800b174c66d8765000948be9138cdb836a06dc91747d384de327a3b2c5db0ec9174e00285d31972176c0d98df5197a104c3e94cd38b6e19ba454c5db0c45174e00285db009600fc64885d318111f660d987d3830631c23b2c6210d3e336a2e9c2271be6327a002c8a9000a32e4025803f1922302411a8227198a48cc64f400598463324454835f06e2099c2aa854307ca174c22884672632093c648804718960f942a18551000a081c2f58cd309c612fc5334005807a30241018005086210646628df51979001601e8c0900520fac3e987d90eca1d7c9968005013f03d4638400580fe001404f532d808e312c01e8c0902f631c298cc5430aaa0f942338c23199211441af837104ce27f2983c2fb15ed4bf62bd91b0a5cb180c10f48a986be0dc413385550a86332461192e508ca3244127844f11514b966118cc90aaa06d42a181b703e245c401384671972114443b52d7836a06dc10481f10b66009a455c39b077d22a60da81b7115222ac01348018ade0e3c400519783c6465a324c6490caa1722969c1e111bd4b2e122828c8ca70f741f0845e8c8f194c32385c8a5931b0c36485c8a58f15e438a91850b294ae611e80c325714b162dc85ad0da94af61d98159038d4ae61d3867b21c54ab61d9815f038d4a5632c8466a36306fc3bec77d0b29465e0ec89e09d4b104c2158d9898cb10ac2148dcc83d736c421b907c830707ac0c18c648e3b158c360871d23623a92898c62d08853a9625485050989111e1d49332830707ac4f1818325590a3e29b844709850a2e147836505152f6e2ae91968877196422f43578b024b4a0c1c18303d6278c21d835697af19d485c47ed8e6646ec5ed43578362291c4fd839b06ae15ac3f684fd0a3e296c52e858109522f5c530873914b21b6c399884110861d4c5ed8a25071e452c32c8a57087a15843dc4bdb86524b125ebca4713f60df41998bda8fdb0df41cd8a59259e298441d85cda60e212224ec6db26390d5e523839b06ae2f5c2c3849d1062432c963449d948e298c4fd837d10e221d49208a5b0a3e159c2ce8547093a18dc31f8a5708be11941f980a71d4a1fb409980810b9a06a2752c9fb14ba1b6c39988490eae0df488a8a24893b490452d851f0e2e1c6c35c86bd09392f5e4fd8a372602291c51b831d06fa0e6c3e5418383060a9418881eb13c610ec1d48587148e27ec96b837d25f9060e0f589e30876060c5eb856b148e0c441ab8ea50e7219642d185a10e4a147c2a3846508be02b43c74bd7948e0e6c18881b117ae3a964fd8a2514c20e045edc39b077a1f04865912714b12f5e2b587390b46168428f857314ba295c52c8a5b0db612a421e856123721cca0c1c1eb0306291a3d4c6bd070a18ec38b883710721ea43cc932c8f4b0f1439941838876060c4f1839b0f4a0b6418881eb25ae27ec53190f5077a18fc3e08a57219615a4965851f25911e960f5834086af4b9452341eb93c610ec1ab81eb0f4a2f6c1c5838714c21cfc752833d17ae168a5e9c6bd0d7e2f4a752c9e308763a941ab50d79fde3e3c7b84bdb86ae2f6c19f843b13c63a960f592950f492f6e21d89e306ae07ac3d28a610e7e20bc90585a306222f6a73ac56b1d492f6e5128e75146d2e4e33d90e10e6d2d9e1d682888f4b44c43d2838714c6297c2bd92b91062432c1d492c68f4b44c44fd882f17b602341e88311067e0e541d687a517262cd45b385871e0d1e963d28a2497b720bc5ed8321146d2f6e4178bdb075a0f1c51b882f0dba28441088ff11f6a3e96306821c97b720bc1e59119062228941c087a517b62e4c35e8587052a07ec86b82b08f4b28dc95e838107420a543d281fb05611e967d287a4a5e3157c89d52bd8d7a298a898c9fb14c20e2c41781b10e7602348cf83d1067e0e545128a11146e0e042c39130a5571f340835295a4162982898c23d0f7907ae0f588fb09122962858c38b0e7a3b125e3c38b22952e561c5873d07a12cde2c383a90dc24cd20f5c35713c610ec0f589fa879f0e1c19f83ce8fdb147c875478980d6086a0f5d13103d6467c955919f0d1a039434686250c2e42c224ed2f1144907ae8988bc726321cf4422881b1082434c2c680e902da0ee459b863b070a1c6c0f585650f121fb430b86970cea127259bcb95252a2cda5cac82f172a4cdc8e28b6906224af298cd319067a161c41d8fa9171d4c6689891c52556436a975d31b106d436e1d490daa52b161c1d4823d0cee1cd4422879f04ee03245e85131a2620e1c98c8a24a2630f243469294978f1a345e3913107924a563128617204144c61c5868d0e8202325e6c48514b12f1e4fd91310c6e18ec31e8bcd06220cf451b83a1178e15ec52b8a630c2e15c439686b925d12f1e1d08bc717b615c430b872d0d724baa5e6d1c5252a2cd41d2823d0b0e19dc39a88450f3e2f3413b52958af6471450883a5047a19dc39a88450f3e4a5413b5131a262471452f857b14220e9433b8735108a206c30b8696a2634cfc19f833d0d1a)) (q (ReplayFast.packedGroup 6 0x1d7a38ec3830e3932962c192b89947078c96947a98ae24a52342c32d0f51101e3428406993f161c93d45f3883e17ca17ac11705e9326e28b929e98c3161c6304c5b8746316a2ecc0370bb1325e0318ec2992317841054c8f875e4702643c37f21e931fe85586ed0dea1bcc82544538bce114a3b3c5e90ecd2506025894098db0e2c73a4c69809647e2128d32b04a1319e2c4851f0b3d318e402845b04c131861d4873298bb0e3c09986cb05a1316e2bf91608b3715a42cd4c4b8af21652620c57b0a0e053427a90bf0a5a1df261ec335078530e68c881bc85c7432c39a87310a6a0b8c3da4c3586ca0d641314c318b02051c0de4c2f8e76454a616c5890e7e1682615c595230a1cca611c4ff21fd304621e85610a71301e0ac83b30609243e86a818291bb0a241468091255d1f8e1bf924088b319940a044538086097c10642f188a611642ab42ef85e20d4417747d38bce0974104476780921d9a088c0630222064c0b347659c6239141138d3486cf06d40db83668ebf07544824685884a10c467545ef80d2039a239c061185910160ed895a87d71a7c907436783e2010c01340758b9e0faa028ccc9005701d4028930700fe3014002807300ea0144983807f180a0014035806f197a30c4237802a80ff331411a8c9080a31a14604402b80ea0d9c46e8c5d197a331402882350bde324420285e7180a1f8c00280f518461d7c005802b00fe4c640b88c4a86cf331411b8cb480eb01d4342890f180a00140388069094a333c6188cbd000a01a41b3806f06e20a1c07a84730fa603fc4914075921e3014002868506e20d9c0d987650c02180c2fe807505124cca602c0431855243e342890f121924462ed8c10921f180c3b2490d993e32441138c0891b303cc23881bb1221226e3498bce8fb7226c3ed8c16919f075453a489b913632b41138c9a913708bc11a8c8e8fb7301c1148c048f9f340c20c8cf28d0b1f3c65a889b0d0a02043e7836d06ce1f6c032830500c231c41af83cb18ba30c40d981bb01e6243c18d890c8d0b0d9c44d806106e201941438067001631c43e7835f07964a8404581051856236434288ce9857179c12f82089137001401c8c3b19b632e463883670f9e0d7c1e581b50a96150c0db81b31856009c0f988d9010e1884616869f0d3216848b688cf113530ae63881b307be060c65e888707fe21f23edcc71036a06dc0318005007232e43ed88d903e6303401383df240a06cc0cc8cee8fb7018c00280391876336c31147cf836646dc0d187db0f9e07cc9128c0d18564554660818318fd30ae2ed8df28f9f30ac92387db18560f7c3e788d898571f6c615913f185b03f40024c2b8fb646dc61685db032e068c1b8836706da06cc2f8830f185e020c66d922f251a1a641438c2b186a31b46528ca92696328a617ccd7010d30b68db8c7103461f6c0da81b7036630bc0c18cc122e2000c64b841b1a211f6e8db8197034606cc0338c7103061f6c631841b18c11f6e8db81a3032e018403280670fb60204005819d0a8615446608c2d25ea0f4c26f4c2f836631b46568ca5195210840c147db86e20d9c1b681b30bb612942f88291061e30ac61a8c6d196630bc6528caf08e61f6a61acc39186a34346848cff04de0b9c2758b229873152c2aa85430aa206cc61c8d23190e30f417384ef03762b1a61cc1b30ede30e462084e905ce2c8c33d8b9e8edf09bc239876f154930ae1b883670522318c6158c5b18c2319c63484e704de456a8dbd1b726a2018c62e5351800a00e40444cb984be32e28dbd1b7269f002c66bc039000932668e688de987706d40db8cd6985b30b40d9934f18764d4464b8ca4987730ec1148c2e985b152c2aa85430aa206cc64c8c2d18d64d4623781bb01e62442688cd11045232a29a7cc6d045232028dbd1b702860d7c1b3836d0112019446c85db0be21894187869f07a20d1a9a6c46f0fb5236646c8cc4a36f179c104825f236e00129a5c4150305325e6818229192d4d261b8835f036e02d405b804304c54d1e01c8086a68b15542a181b7016e02cc022845e8f9f06d40db87cea54306cc52592a113cd4d0e2c381bea683002c073533f80d6039a999c10901c5237666284251979233e999847108de342244dc89b119e076c46e533d90d621440f08888a66b1e643e353338aaa152c2a18551187a11b461a5307993e08bc66252d78b0e4c04866919ca353101c60b515b88e62cfa07acc71000a308c07a80eb181201846184cef830633066778cc1082e10b467f4cef99d633cc2108cee998333046814cd78b6616d40134cc1882a344265cc03d25ad304634f861e8e3b048c38e46858c561a12606c1b5036e0f7401f80268fb3179401f83f88f9f07c401e80268ebb180c30f475b86be0d9c1e545d3a2b619a2203cc11082e303204fc5bf0cdd0176304868080af1a6c3029164805318ac8df4005800a331401484330fb1014e17e86e4805300146628c23036633042e9875d197a17bc0148c09007e00f465c8c91082e08cc1148cb5193e068c9318057260e335c3e78c5d235201742778406805300a411a8237084a08bc0298c91196a327c02392251896335c04f816d033631c462e80f50bef1d6c2fb409f80a600a40d9809f260e31742fb81710eb51d762e98029000a33146119333181208d43ae8c91008e312a999c5d3000a) (q (ReplayFast.packedGroup 6 0x4e6c9a98ec2a7374e6c5925353a2420cfc06e83af07560f1c1b280e91ad201849a9915b27372aac96b899ca6a72c9456480bf1cad448606e83ab15ef2904464c3211e4119f62548c38843319d45db40dda73229449cd88c906720cfc57b80dd047e03a433e8609043247646b480bd22424d4c4c1467d871a037446483d106722bdc0f9823f2456483c00d867d0e814e6e06e8af711920ce419f823f01d24e6c10c8d691ab201e44b84d69871a4f146b4539b9c7e45840e3535387524d0c3c088472602290257bc38d07a22bdc06e823f050e44bc1c680e90e821a6c5d68263230607c400d867d98e219f28c2c3a9273535a6996808495ef232406e81b3225e0e341e88741047e1a6c6398cf2919349c406e48b7852e0c1206ed35301ba4db4107833f0672348c10d878900de4e7c4648d351c5602fc03c898281bb03749b741c584b20dda06ed35306720cfc0e280dd0ecb1d9445b8b25133a2aac0a28ea8916f3b0c0308e2b017e456c564476580c64c6206ec38d06720cfc07488b70eca2bdc13080dd22a52bde07493c51d862326592899d155601e40a28d4a8ecb0cfc19c80e903fe1d9245bc0e915ee1d960429318838b4d4c19c833f038a1b9c4648765056a22da464c0e927911d9603180690eca2c944ce8b4b00f21b7c6b44765a2b646143b248b7916e15241c681b306ee0ce419f80e904ae23249e4d3ad26334c64761d15b224226b2464c06922a522de0e5806921a907161c680e9038a22dc0e388c91d86098245bc1c526a60ce419f88b723c73c746ac82271e1922de0748085001e059a0e2d1e303664d4c19c88b7071a07fc1618c7306ee471c0e2811d0a8a072a0e2d1e3071a06cc639837704ae07148a953c79e3a38ac1378f2ca63344844ce41c5838a03a48f181b3071a31cc98c51e3a6a60ce41c6833f01d20dac14c82b504c2059c464d1e3038d22de45b915b11914f1601c8084a71b0e9c9c653c3981632dc11b8cc6a7830c847da5353a732032e9a9838d07962cbc46980e918e63c8463893bf052e0ddc06583090c1a087c03592ad1c5602fc56a40cb9e424efc14b806f043e180c7948233046e3c346ac81ff01964e1a9dfc20f043a34d430182371e514d4e1c683cb165e0e341e588d301d2456c6398f2118e23c745c5822b052e0c146ac8063270e05549a953bd8c1a01ac10f53bb80f20c7c6ad53b98bfe1b929dad3b516494ede2588556a6c716041d48c5b029a4d8a9dacba9273a2b229d9c3a725854ec62d8861ea75f19ec5fa42bb85760dda9d6c1c724af018492b5387871a018c9c38084a71b19ec2c1938d21be1cda9c3c1ff270d4e761d2939ca757018c0b353a9807209829d3c38d07a14e9607490fb269606dc02880f5004e18dc0589348a6a70e341bb9353025e471a9cdc23f050e44bc05e867327364d0a9d1c3af07954e8614682870c1248be032922a8cfb32e433e867f245e32ba9cfc21b0f1201bc0e3522f8e1e48ba347d011201a1a3c807539d8cee43f49cdd0cd21b54e661dc936ea72f0a4c16a53959b2a348c7e253938afe32a265cc65719714e3633d938ca7230514176538f8b0e46729c6c0c304f14e2e4eb90c313954e260a486e105dd4e1e01d82cc8a730dac16a44b586fe1c62224cba317362b242b084b50892161c29c538586fa28129c1ca05194a29d29c0d12714e94dfe0728f2c8c8b4ddc19d8644a6fb1d24799464586660e741e187c12196290436e87330c87160c53a45a98c8a16a4321426d84da1cc29bdc13305a54dbe9b78a8aa6f31974132537786663c829bac7491e714dce30b8f28828319640a053718cba098a933c58324cd4dbe389936d8e8a3cca9b5c61b0e114da60308069034d4d9e0cd81caa6cb0ffc28590009a070e6c6814ceb99d621229b1d0cd03793b3e6308ecf03794d8629e854d08cd4d7e0fb927aa2cf436c8b39342a6bb02f4146535998e64d629adc53b20b94d6663890faa6af1c441218376a1fb161c87e42e385c609ca936c15724d94d5605f8a1aa6a70e341bb82cd03fe471a9a8c15325b92b0e0718e2a86ab06bc56181a884db0d5413682eaa69706d414c90f6a573036c95c4fbf84223efa7c9c6bb0a2a3e4a9a2c0c1176d4cce1aa8270a65707fc8e5531986ee435404a8e74a5f71b3c16852e9866a0c744d652e385a6250427052d384220c6c7da47fb86d60d741b887faa573036401352af8252009a950c2cf05a2011c104529f8c762c3a94ac56514d549ee14c8026a45f0e3487b9113053617223d0d19b074a1e82907c28922c20a328fcc5430aaa4d1423247fba2261fec1bb51b787360e5c5645191808601528c2cba101862c928b0c06b2455456e1088f1ca2a737a40768e2aa27f03dc6f450ff85360dda87ec0bf037d43d62d8862699e70e3467950ab9c5642ac5a080c1155508061008264a15702fc0618ae09d8709040704e758396435403480e09c8b01141fe4df3803a059a358c6b10b9134d66ac8f1d1a47019410d4d11847e0e3402890fd04c134261aa8272849302541244d03818216140df4cff83fe0992679c26319df0ad41bb4ceb8eae0efa66bc3b306ed333e0a68581037932f62a6845e932718e44c94cb9871a0804659c23f04c532be33e867f0b9114be1d192e88063104c018428f8a5e0a3a656c56b25f532a61d392e2984715d4611475f83a2) (ReplayFast.packedGroup 6 0xa1a9c5c29d06ed4e1e11f911106a7098c0218c9084f300f4105427584f20d4c13a5381a23e4b0a9bec5dd0c3e16e436853758bc209929acc7a70561459e1cb83bea26f0ea48b35121807604da667c3a1199d43f62d686d09353012c4d44ded8bba1b4258ac26704c6234e0218dd68f8b322c3a440bf8f8a234c05f833926f902fe05f87c51e2229449c288d3270e4dd419a938a9587010c02082cc91a7234c9cd93d715860c44528839d07861f0486592c315052b0e9cd8ac311a64f5c9d24ac391a64e6c9eb8ac293af02dc6f647c5a6b24e1c6c787c514a20f0c1e293808f8b275c9cd838f017e1f1464591211bd11f169ac938721fa44dc6c789d7273602fc35c86cb0e3e0b149e883c31bd23cac78687c5049e1d4c58a50fda70e43f289bc9d7226e4e6a9c0c39d27022a229acd39b11a64f5c57bca89091229d24ebc9d715ee0d1c57b90fd9b1e3c8257bcac313af2bdc469939b27ae03a405f90fd1ab2275c244935895ef0cfc57b53bf8d9604cc9df93b4a7b303c46ac53d7875a30ba9eac39d224d4f4e1be825280bb18ac02e4b159606263436e8b14a7a326e45dd8bb7171614549e7d0c7279b1b748de4687872e1b742c18686a797002c09c53c9871e35ec39653c185a2011c16753bf980a0b4a9dec28d051201ac8c140218042004c05953bb8b0e0ea40de53b5871e1b2c9d8c56f0e594d0e1d49342a7374db49cd833f01d225c403c808b1ab14eb62b684670a9a138a9cdd39b26d94e9e104803d05994e961e68f209f0b185c7c29240a7471b3c9cfc5b90c3d4e6e4699399870e47129c3cac32232234c1d68ac29f0b145435d8f84a70718fc5f3536f8a5a13d29acc07913954d4e126871693af01e44eb53178bc21774169517b80ca45ea0afc15f262d1ece3d9882aa07b0ffc81e534583ea07cc144532990361a5a93bd0db0752161c93b4209859a388c104531980c2460a976c6e10e6d1f4638887d0a5d309f48f852db8b6e19a28f2c15f02ba009a70dd1cb00de0a1a172c3a30b0e318417281bc9c17382c70786fb1c35382e37886ed1c1543fe38790fea3a71b7452051cb851a0a1c8adc609245544f600580e0a26f0e3c05f81411bda44868f28a04a1fb4f1401c8015016543de28a8bf68c4f1aac31386cea1cb1fe42784b158d721b2c3828515162942ae1be83c0831f1dfc3bd818e9d9f161c1d490cf21963b3a711c2cd0bd60b426bec07102cd335e14b8cd68f1b08f43c6467d8b02141433e4d7b859e179c9504b938b062e4a6b6c385248135a64238736991715c432c872c9873211c3c08c3085c70e9c3cd82e291a7286c05f938291a30e741e047ab80d20582136c39f21961eac13687b48bb3112c2ec4817874e09de33b82768f4315b422f478d8cf21e823c5c6df0952140c0a684f48c83183437245d5875e44622d4c2331f7514a69de830887db35ec6b682331af907b62a7854109b907162c08c3881bb1d248a540bf81ba02fc32d81c526f902fe64580dd071a02fc396856f14fa25c428a8528817f071405f8c8b1e560374389838d04960a9407482c70d861b241628e771e1a099401985d503da1e2c3c688170fae16a434683ed0e92472a1f6c6cb007201146ac8f2307da14a62948f268b533cac78685d504c6090c132824b0b521904222862923a63cb40098039237e35641138f1c919323247bc92db1b15232689e822f046a3d92224c93f278a019418740bf817e4d6407480bf1c46112446481c5215626e49dd8b8a919308fc6b4864580c2019414344499c4602fc0e280dd0e1a191446988d1089219140e288c89c4702fc1b183b50762322c71190aba5d23c82711c1c501d226e45c590ab15a9322e0e28ac38c8a2942464c8c91715112614b93a50197056c98b40bf817e4ddc06542bd86d60af413140bf838a3c8405f83cd86660cdc4dc40bf838a3c841e683b301d219145978ad5017e2b0a1e6c3cd0c8a4ba21e6cb2f17164efc8ad41c581ba0f3422483ad047e1d9432786610c6e4ad439d83390e1a014487b81c50536388c8d18c8b234d388e06e83cd08920eb411f87650c6e1c346888339067e03a414491d9241e01ac30693c51ab201e44d68d358dba3cc23b2c70d071a33cc1318543058a1cb229cc39f21c911261e68339067e448429c92ed089114e61e6932918e243f419c833f01ba1c341c69319268a1d9438f81c5007614e47114449841e08746918d350c0601e42249136a68b0f3487e8339067e4c643b281ff007209923b2c3cd06720cfc074893f010a4eb43b25329a1fa4e9a89bc99d226e2d3a8e5c38d08b21c9c16291d2856b36547e282271f0507161c682b5038944f66b782291af1448687e8c2f01b943f61e683c71e65393e1fe8e37008a09821e6d271079939262dd85c10d01388e1c681ff2751363e1908337135911264eb867722790f361c693a301ba0f34555932915de19dc2248aab05b208449e0821d25da348c3018d8f1fda08dc80d43cd91920f34224cf1127690f360d880dd071a03a439d865b100205041e6872706ca0e541d5826304ce2c940ff82cb1c6e02fc87e91cb1c461e0c72784491c913b0e2ff93b10dc903769cc80dd1d860eb41da8ad507622e2c36e9345193d42ae03c8145063e3aac9c38d5aa0bf1b7482f4ec3a6de03741d583af1d861e248554ec381ba0eac1d79121067e))))) (q (q (q (ReplayFast.packedGroup 6 0x42aaa61c38b0e760502a60c58d0e9152fe300840aa97b241c24288fe8c9b193447f54bb86525112326c47f11f510fe326843e8d8f197c363872ca9731634a5bc74908b152d62ba85070b294bae94c86c125d552ce1d481c0a9471b6c27c4e43874e30aa10ec21d043616b47215235840a081c00585ad2455454e19e92348f1716043c54dd99bb2454aa23c1d329454d461d094468c8715e4321529582564d42933c55f2529319e1d39266895f159c63342a1854212baa58c37100a218dc1af82669e17161c78548dda68a2372128c38104a11fbe2bf87ee8f7b0e8c3de45a78826169a134c06904d1310636f8c408fdb0e743f64b1f87462c7aa04c1b52811461e2bc91870b2952be6d384291b7d514e72694531f7152b61c28718a9570d641845465a8ca21aaa54c015001602e2a53c6e306153ede6c28fb704563f8aa52c4d50f41528e1cd8c30a9430edc1bb407180e2455aa4fc015001602ca307c60f0b91391622e8e44a913521c6d394891b7d52761c7872ca93715e4985549986c60d64167548b83e2522a995c38d04c64cac133549791920afc6638c0b292b08bc6505493842e1b8aa48c55f14c5523e2498f1d892e295a14cc00f053204b4104475f8b1a1d7a02fc4ad00bd35666ac8f29045e3c72362c29b0d89335e0d98cd6a91b196c9da5487a90e41b420c9084a91707d41315489882e36caa43c42508624182468c37f11a152162f3866ea90738bc2315189900a0fd48c485e905a552062ee85e1059d51fe2ef83faa8fb451c38c547b9c6e0b3a77ec6df1df951e62ae855b14cd1d7e2d2875f0b1a1694477475f8ebe237aa3bc6dd147d51d6283851115cd0af61c682bca8e70e3c964872c985715e4615513fa27e34ae07d80f91a5551c62b8845ea76f0a649db409f8b62027a9dbc36f05364edaa37d1bb0e1551b626e84df0d9a0fe2a35c0ad004d017e14c805ea8d3179c7604cd38b5a334aa2bc2c328ad47262af855d14dd1b1636291c8899f250426e82cb09b5132626784c8a8cf0e34168546583b62162a31c55f0ab62a02957c041255d4f6652481db13c9494e1c69252880b10149ec89e1080b078420253d983aa25928f3c5e507e939162f28e449f970d8c1ac82d49edb0a6416a4f6780760b52699c37d06fe2822078c0f11a6538ae28c91e681e303b40788d289bab019c6ef4d339baa03dc6994d75a7b238aa3bec57b0efa06f26b8c09b13c933be01e8ab4857f0afc67743ed9aea3d9c6b88229046a0fb27b3cd75046e08b41f64d719ae208bc7b34d759aea3db4112823107d93db67e582271b3935d67c58f6d045635d2651c58d19460f5447c546186d60d7416a513fa27e3562a2fd45f1f6a3eec11b8d78a8bf517c6c5822d1b05517e117822b1fd1517614c81290239516e034806b116d51668cb88f903b623baa2bc805058a138293dd11324f60ddaa2ac067020d514e1379010a8a316e42d686cea89f186c385544da1a64c8297dce01049e3dda960c39f258146c62bd839b2361388e71192faa897146438454498aea13c26f9c0151be544de86590cf047e0ec489b54478b0205340e05445873a1f2c961536fa6de44ea994d3291089510e11e82729e0f0c5478351eb92821edc9008462a347468c2fe91eaa8831ae43945383852a4e0aa1fc37705e60a1aa12c1fb1f1930e61d08c38a72317ac3684bf9a7222fe45bf53918d7a50925afcc69041a179c22f49b993724e445af513d801a44f2a1ec00d0016037a701c20b002e16c415146b1a2021ac42ab4df99bf234ac1178e029a1308441908d09258150ee10d8d2300de0692a1cc1b113d914d629a90baa86f29440eb89eca86b1f2c62d543386fe0c4c94c90f3106550c628793930db6185ca17d1bb0e1109d686f8274a85b0cf4046542b829a4e92a14c315074e3c1aa13c22f1f894bb61d192eca75b17f48d34f0f9f1e1edc9008c691e1e4eb2a12c6bb16f1508e78d94219f1e1edc393541f83f63c32908c63b242150761378fc4a7230ee4a0e538f86fe1c6a29ac38304db432c13685351f5146b630591aca53f4a7c9c74c398efe1eb461c529f8efe1eb494f5383847a0e043a7529f8dba30e2908c6bd0e2d30e614a831727212ff62dc921097d30ea461c92c29637434c38b82a78f2e1d3c153825296332c645f48b1b0c7a2ff258ccb190c724a7a58cd383163111661c88458a83b26e419a89a4a8370e441bb54198bce199aa0bc6df0a061c12a0ac01d002e0382a09c3f30099503e31b940e97f31afc5fc46af8d5e1b42a08c65b281f2c54393540d8b062b829f0d40d27c22d7aa06c32906322e2aa05c2950561443e1ce910e895f12bc35b54098e1e0a841bb5407803a003c05a5405803a02d2a01d0cf219644daa00c74125694ffe1bd93dca5db15fc976426d852a09b29fec12314f9264e1c18992a7f716bc34553afa75e2d3c9fcc67516814ebe33b93aea7ef00e405a53f582924e929f9c29d06114fc61d793ef87120f42136c6dd04d94f761ce93dca7db196439253eb8f824fa686592c2a7cf0d749de49b986520cbc4dc53e58c0217229f1c35b06114f8618e8b568d571aac96286e4a7bf0ebc61753dd86520efa9edc4ad09560a8a9e8c35d079548d60ac9234a74b0e8c37091dd18b5174e2f185d28a534af40ac8529180d09e62f38278a737085414343018602) (ReplayFast.packedGroup 6 0x4f945e247dd80b2533c2d587dd0bfa17fc4908bcb0db63362490ccd108da32fa3eec059299e26a4350860906e9023e04780770c6e0164a6789212a0625243ee85fd0bfe33446618cbf19b211b42738bf092931a4466385fd19a1248604780770c6e184c3eec0590bda154c2a0854f100a38bc23293c311a618d492446f58c6a137a1bac07706e60dd41b494972785199e63a8c8d0dea320a1f4c6950d223472047c0770c6e01644d485ed06e6154c1ba836106d20dbc0f888051c5e529426982d1011e4f943079496811f01642a98637100a25042a08465015202bca6785ab011e0fa430186a1197e33442368691179d0fa61b9854906d20a2463981ed9cea060a047c36100b238bc26989a906de154c31b8805294a0b4403b94cf06e60dd41b485fd0c12525a02cc08f241a016404793e5292a331a03ac4711671016602c807527ca32fa03ac075011f016465f4075811e331c605805903e20fa433383df19f61c3c0f881ed0fba1be43798d1f1a4a506403a860b26251f761ef87110aa60dd42a4854103e2345468b85e70dda46b468c4667807a33ec2d5854906d20dbc207889b0cce481ca6f923d089a31645c68c6f05ce3232333c03d0b5615241b4920729be32146028c20811f16ac33387dd011e34742a483691d16243c641408f8b5615241b4808f19f23a2ca7d489b80ce103c044920703460c22047c08f00ce4552047c44b007a0f7c67d85ab0e221c3c0f88cd10c0e17242f5889b1962023c37c8caa811f32c403385410a9e491462484e3011d226e033822d19aa32dc37c8df119851f7633383df0e221c3c0f88c191836181c2e485eb183a1e4637694ff183d199e2d58cfb0d2219cc31b8cbb0d42112c5e445cf9a160a4601e86730b560dcc2a4836912922ad40438ca7186e0a44031826f166624840e780c115410fa667b85e7182a33f203ac7110e1a521202cc7110cce01642fe86810d3a337202cc66719760164225844d00ea0fa4602869b18510fa665d80590896332a03accfb2832346c682807480b3331c67d8059283216ac44d8cca80eb1c441b983690d020394304828680b3331c3338059197633ec2d5870d0b9e3414619846f253a2f843ee914900ea0fa401a86bb0f2134163b88c251942010c1178c0b00c2379a02cc66700b232ea076c6090d15016634680590e1e331c6198771194208bc1168c0b196e0f4c92e91b480b3016423780ed0061199e3338cd091371a545e4466799f632ec333846d1a0a16ac9c894191136346a9e2c0fd27895066388870d283134166828cbb180a53c42268c24a9e311b467d85ab1785341667d8cbb0d42199e2f0846d0e221c34682866719964e46225869117bd34162d58bc3089611346658c051a094a7602c846f2539344e68d87612049341634f8c289a03472c6914c4da9be31ca029c70f0c1a014a0f6c5eb03d918d602386348f23313471d8cd483db1c3c3868e3b03da1b3a2d5c5ab0f2232fc20f8c0a99f7154c2a08461180a117a67ac5a50ebe2412607c3d5194624122d5c791007a16ac64889a9181e377c6824c0f8b5626a401e8c910f22377c60745ab8f2232fc2d58ced882632ea2d5c5ab0f220d841b78941299e20147178cf5011604cc67d841b1986068c6764cfb8f2232fa67ac37300c201940318361254632fc20e8cf198be15241b48373050e03940e7836f198e30cc6508cd10bfe0c3c3b74ceda4120b4266fcd05181f104c67a45ab807a02241b0836f19be303c2d589a899bf1e4465d8413197d303e01e80870f220dcc1b08c0f12822014951862519be10cc20d8d0499bf340420e8d12981f303c21384131a01303e676841b19e11e463c88cdf181e540c01e8067011233eca7a81a3081e53c267dccdf181e540c01e806701120d841b781f10bda26a430785ab086633ec65545aba41216aa67dc22d196e10cc0d18cc299bf10dca814c158dea1bb466f939119f5303e0f88791181e17b42a483df0a821c442a98375235a307c9f28c191c5e10cc60a84d30dda30723c8c4292a0516ae92281a305a1084e0f786a905ce16ac3c88212aa07331c9f2c1f10bc24f92307c7110e1e0f7c30755018e1e4932a7fc70f0c161b8aa7ec6ed20494e46387870d058a4e42223c587088d4f96388870f07be4f9267ec7110aa60dd42a4854119fa33b41ef91aca9f7243c63c54f98db62c8aa7bc36106d21c341e58742a7731c3c9dc54f5886610a467854f389ae1b3aa78ccfd0dea337aa77d459286e2412a76c40512e227b40e98a50a9d7339c6704ddf883a10a46764ce19bbe3382a74c59d0dd5539e3498cd0a9cb16b437154e38c0a1a2aa67c7110e1e07c41ee85ed0b91339e37f86f319cd377e37a8d1892b30e2ca67494980ca377a4a3c94912b218fc4a349498c7a18ec4a449438ada250c2714d698b0e0e9c8cd867b0f0235a2180c36b0601532e1ce855f2995538632e86a28f1b03243c654df8396060a8b3c31d22cd53762c483af0395234e16288d2a477018c01d923a8f4b0e742bf87a511a1536e0fd832b1ee14d1ea4f9346a9b308c47bd47d78fae0fbaa6bc56d09b55356032821ea797005c9e554d3815e0992a68c14507421df2a67c73d0e51533614a93f4a9970dfc6258c2b101220448698757096a1bc41df52b7852e0cec95b54c9904a12d2a63c389105d53161bf863b25ee)) (q (ReplayFast.packedGroup 6 0x357a329c5670a490f8e1d583e28b830ce48bb45b38af232a22d4ce57283a40aa24fc3ad225d10ee7e1826f20510f8e19c8e2487c33faca6c8d8c83cf079c1eeccf7044a16a2106d3e3105d07ae20e84371b49009619e920a8027004c1ef90b908da4282010d11f2641006e2b184a902464baa009c0131c92127c671888d0ca619741ee83e10ad21184010863719f21a6c21d84390ce621bc449885d1a660e742c387351082434c38d85631102147c3e78aa08027338c446849f1c92194c31b869b087617042dd802500261a2c8cf8387003604dc1f18893110e219c38e88528037392424f8ce3111a194c32e80130b661a6c1ee83e10ad2118401085bb0b821a2c8cf8387041a023467c86990872006ca1681a32456469c0f5818287c716cc2e286d107c5127e4278cf910ee127a67ccce3111a17042dd8f9f0d15127e671849f111921de0c1887d08ee21da67bcfb504523fa2427c84f10ee11f443e422187120882678c48b0305339ea7982cc8fcf0e1c3f34ce583f637ba609cdb1182636f2586c0d71619338e43e847f10e931961cd90aa9827105c6e647cf98262172203c4070f9d07ae63281ea84432b5c11092708f9f1f3c8d44ce180b20dcc1b082629967511c86888aa99630ca435e86d9299132ae8c983be87c70f741f18ca78ada138a38ec71d110120a6414870a8e4f0e4432d8726991b0e44947443b8ae210ea642c4bb1cfd2f1e2b7873b0cb62f1a641c65b196531f61d7874107a131ee39d880098f343cc4554c77a5aa1c2a63acd510826353a61fc39d187d1f9e19c87e6983b0e1c60e4c6fa37a4c2a62cc2e72085314e36d81c498931aec6104c3f86f64fac9ee4c37864208447e84c33865a5092614c3630521309e1b183ca98430dfc96f4c1f8706441a60ec29706720b4260dc29706720eac1824c19874e461a550caa110e9219e1c3886688770f841ee843a982b0ccca224c1390de074c4294be1897a3ac25efc29528551e463c8900097b30e8494f4439887221d25e2c70d0e852e368028f75049e37fa56bc3ad19c910e65e2843915ae2e325e2c42708712e361ef83dd083610cc83144398b7616cc1ef8439171a188c8424b8d87be10e41ee842920c110e62dd85b30c460f7420e841320d910bea438423087210bc8314b39882a10846d44b33885a36d2586c3b521a9194e2b48652893f21d41ef8b0d1666127c2098c7a96670f7c63e841715ae320a24fcaa107c20f8c24f85970b32155a24fc3df15ae127a586c3df07ba31e47a38f3b18ee106c49f8f3c95af16ec2d9862295430f7c1ee8f4708263d524acd0cb18cd25261da81ca927f16642cb910092430e1c1e847df8db61c0207bc46d01ed0fbe25f83ee8f2340542778eda8deb07544b942f785ee497a2fbc5ad0b6e19aa027c04f0bed199e36592b68c1f0e1431d855f0e3517ce94286e68bdb1a841328b0c8943128424fc49f1eae10747a444bd897a3abc2758f52897b13a42738eb8897712ec73d84b91d0512ee25e84bb1e89176626e92ef09bd173e2488485178516ae40280af1281153e245849508fe2f7a250c4a10a9e10cc77981bb1cbd153e77881bb1cb9128620d841d1ed5127e219841b1e950dd62b3859c852302341e5838b0e8103de2098e870bb1023e30b861b17b102162b5895880b301644d4894100960d841b7808f01ee021490484d5100a0b440d18089011601840578104810b021402c94cf05220dd430683e9994208b465b4375810a0a44673808519c20a4607b808f00b217b42a0854f07a61bd20f6ccbf19b2139c66140f780b217b48d7808e810b023ca81808500b2533c4d489410096201471780f7197e0dcc1b081ed026648ec044808b00c201949518cf083db0d841b782d12412331c312865d1a26338c37b8d1481ef01647178805011e17b44a0837306c2153c1e986352492068c04592a30c4a331a047c08f03da023c65f8059135203dc0f885ed0c1e184c1ba40f780b226a407b82c5011e304c60e93e50f22306207bc08f01ee07b6a818cbe81ef184c9e1408f80b2533c0478603278601642f6863513520b14605871107ba1c3c04791bf299e183430191b5010a346c68e8c53190630140bd85f3184d023e605808f01ee1a340428059299e26a42d58ccb283211141ba8ca10d1a1c342fe8cd108da3374250858d0e8103de02c94cf0b5603dc605808f198e32842fe8cd108da470c24f87de81ef302c309805906ea26a2047c08501ee332c6028c24810b023c6058059128218dc1b9836104ce2a8465f8059128218dc1b9836104ce02140f6846f186507b602c94cf0522181430489410c6e0dcc1b0826703da012c2d580850b9e0da42a4890f07d224fc33343e986d215241b781cf061e2482148c059128218dc1b9836104ce07b41f486a1052202144a48a76810b01644d4804b07ba0dbc2a781f101090a4602c89410c6e0dcc1b0826715420a446854aa180b225046ea85cf815e2012148c63700b225041b983610522099a042c06101fa02448c1808522e249b4957811c852301644a08805015e375414841ed80b2250431b837306c2099c04794cf009616ac2a4836906de4f942fe85ff0c060a2460588db015e02a40438cef03da018c0e7830f1242173c4a4c46f08da30fa490cbcb171e4d8c56b47dd8a921504a74408f8c6e023c02c94cf0fba) (q (ReplayFast.packedGroup 6 0x5a60b4817b1d21337e6338cdd878a20ca66cc56923bd3356448863b10bd18862de85b503e607c431081e6837b16040a381bc8d671acc20f842b1d291ace6a184131a81166e2b5859b0cb241722fdc6b30bf63e6a668c5bd03e6171ca534c4398860f0a457c8a30d7a22ba665cf2b1987093c78649cd86b20c124a3c1590dc60c3a48dc497092a11fc4a849198dba24d248bc947122e246431c891a938f163466189cd138d330e2428491138900a61468029050d32fe91e849e99772ce46d24cb7851a4d143fd4cb3802a002c05a4caf875e2e52650c14d06321b7c1d090ec993b0a5c19d82d0992b0ffc8cc4c938b122e0221fc247087d32260a385090ef931ce1da80d7038d317e31f8c24989f0deca5d4c4d8a121652623c575171d310e8c9859488d711ac23687b910821cba612c37f25ee0f025f8c5790ab61d4494c4779847e1de25e9c23f22b21de614391110ef209820dec1d30736063e0c781bc97970cd41bf81d3196519f61ce8c2a84bb051c33e425984b209741bb4013812201040094bc5928251a42314bc380da10325c7c55b0b292e062b485a096eb05540ad8bd487fb011472283fd0bd21cb25b9c62d0127024c221401380263af25b4c01328e52c06009935e95ff004c93d4af980264aba566c01323c92376009926c8ff7004c95c464980261fea323c01311b900a600980288bdb004c98945cb802632ba2e4c01322b9154e00986468a83004c32444e580264b221f4c013251509a6009826886df004c8e34369802646fa1b0c0130b91009e009802685ff1074948929c83db07b4733846f211107b623684711cb903de7a58f510df63cd2076c55f0af230ac2ca834b28f9014e8778a46806f00dc07b83e909ca019417f8053006e03dc0f6836906de1f740768065043e481c92d803906e60d8402c82610c26154c2a0870d08c2334c2e594e70bd90bfe029803701ee07b45668613241a0bfc01f806506d20dbc044806503321f72076c71101d92b3607b920d2365014e02984e581ee184c01b93c280a7337401b81ed01ee01641b0854906d20dbc032805307961bac56684e5059a022c28f819929be2da2566cf9f030631ca029c613241a0bfc01f806529ee0d841b483cb0dd6014c14286a125ea147c0444053a41a184c17f836906de014c92d950106112b2e25487ff8ac64baa3fac03f07ed1f76413830904351f5e4ac883083db07b407b80370e1e4934a7546a9a23e31820f6c1ed01ed17d655a800285530aa42fa8af90c722bfa2fac63f0c762dca154cb75160218f45c040f7806e03dc02c8cb7192608c460540f7998e00dc66e805906c20da41b783cb01ee0b3c5e987dc81ef337401b8cc705520da41b083cb00b20dcc07b85f5178a1a7c13192070072172c4fa40f799ba00dc1b4836107961f741b4870d19ba00dc154836107961d1407b85df007e0fec28f86d3196d03de66e8369006e0d841e58bc5248e1aa430180f68d53337401b836906c20f2c5e292470e1e0dbc35486e306111aa691780f78d3a1a7c07b8bf085531c3c38682a51bda0aa401d85f5033e38f492282a88beb0da41b083cb0fb90aa602c82a9192a32741568c4685530aa415582af189d172e02c8c93184a093c66540f781ee32fa1ebcacb0c762b320f7c8871409014e032837306d2340201bc03700a607b201bc037198d07b602c8073992608a46504053806e07bc2a48369198e014c63983d7121e07b4214843700e632ec605803f1be10f5e2a483691d161f340f682fb29bd014e66186f300a633620f7c03703de01642a48369198e324c66883d7197e11b411a8c0b24c6336463994df0dba0bec5c743d783de15241b487f518990bfe6ef8cde83df48340f6ccc7083a32fa01bc01319ba00dc30189110c4a15042a9870f0e2207cc2e485df08be1a749068cd1197e33b46658cbb08da112c5e1403799ba1c441b9836903da00dc3008e8b0d3a310a01bd4ff2496180491489112406188c2e585410aa6117c1b78369061e01643868ca11996324c6688cd91976317c66a81ef0bea18a4225803707ae0b9c3548b9d0ffe1aec3eb41ed99ba0bfc65f81ed0c4a1a7434f8bcb17e2322407bcca11996334407b8cba9913068c02c836106d20dbc90e920924b60b54187834497e301646494bcb80b232846498227181507b666e82ff03da32fa59fcb3f0cf619d45a64b3f967e19dc5f841ed8c4a1a7466181ed19a2106c2368bca85ff32fc9dc82ff0bfe32249138cec991315241b48c4c97a7016438783610e1a0dbc2ee8ce71bd92da6386867119122d965e98b6516d12b0e00983b1047e0a5c87d934b036e52c4561802728b64e6a671c36b06ba0b32628c173009d2f5600980a728d52f265e48eab1ab605c473c4bc998a234fc0b78d4c9543366420e8d9c8ef3004c2f3802886cf004c1b380048b9f003c3bc454f8a9e173c5e4493f888a122c23c85cf179d224e449844f08963842449ce19089a41ba446d3d914d5221e4ec81d512b921f61a683be90eb319c866919a8b8b0cec5ea45bb89de3d2221cc3b302b20cec71243df8db61fb2009c88719c622342dd85c50dc610e41ef887510fa1b6c1ff80131a1a343c49f488181ae4af243bc2971d9d21be35d85630fdd219e06b83b522b121761bd8327077d214e1da8f94909f0dfc40747cf8112042238ec42b0826) (ReplayFast.packedGroup 6 0x1a9a685c39d0f96449a684c6db2586143ca174cf983fe2c0267bc5bf0cd533b601f8ce783461d3266ac5ad07f111a601f8468904b157c35e882522751c962ee85db0e49334619e86e699970b146eb4cc3801e002c0b34cb193e24a644f44cab836a0fa4a584c839352118a63cc19f09a21b8a5e9c3b1047e0a1c10a870d07222f4c1f481b527152f4e1c8870d076208fca58829f17a531062bf94a284b3016412c459b8e72166a5c9c93f0a9d2ce62bc930c87df00d41f7442388462ce2180c36306012dce18b94cc827b0e2409e45c187561702333c38f0ccd1b1e2b886c6966f161ca59464986ca192222bc45716e5112601c8448921f0ec4a1f48cd873e34221b6c36d276d232e0ed91b0918f0e0490848c18646450a343c31d0d0d22fe0ed8c40917b0e9c5c942bf80b20afa45dd197286d19261b9864891730eac617488f99561652441c29d02aa47c243cc3910cca4a4a341c3190d0521a6057937890c30b3443548598e1a506a425c51f23f91a0e14a93a48c4319ec7b142e383e6343400ccfc504524082008c1f103e6188468d91a7109607cc0f888c9034600442e185bd03e621e400c82e30d06218445c8fbf10d100662de801910b121e60d185bd00320ecc42cc18322ae21e49b288829097188442585bd0b6a07cc0f8861f068e469c1d9885190d621640e98850909716f42da81f303e2212c30f888f078e079a447c70d005700ac011484b87160f4493e83ab0b8e16f437285c30d0622e49118868802300444254889863a5112008c0111112121c43c41378722320a05ad0291fda409c37781a12021007e30a8136802302d439c80110ad603a400c801f0b42162467c40b5911e122443c401181d2004400f80b319ce02d245cc8610cee223a45ad32921b522cea45891100e522c698187c085ff11bc17f48918b12072a166c89106fe0b344288335288a220a166c891059a21a418e8883115f0dfca2248ad8ac61aec28194c890e3147c2b391ce859b0b3444148658abe076c1bf832918f244ea166c89103e607dc1668859180e4a140ac83b30676222418788650abe141c65842cd8b6a171c166833b0da2219467b85bd0b6a171c371862310e21b6c30d90b2914b451ca5a42cd873622446688143059a22240ed855f10ff141c3be42cd873622442de85b50032171c16686d110ca0ca467b88a510fe147c82591572082139c371905a914b0ca460f42cd912216d42e381f1059a21fc367856309521f8c35d850305a620dc08f931a859b16f40f985c703ee07c409982cd06b21b8c18348a386ea159c7d048a1999637ac6618de8896b157c25a489d8a1e1b7c38248998a222e3a44bd0d325e122562bd851910ab157c2ca443b8a1e06f2171c1f303ea0ed468742778af21cd20b0c23d0cee0b8a09bc3bf25aa1c22011c5c7026e0eac2de86e5087609dc1d683af0032008c44b833f02c21b740f98fc31dc2084444a814510a9225e2e38137075616f4372843b0dba0c847f8443b826e0eac4344277826e0eac2da85c703e209dc21d87130da2225c45288bb03f63dfa44bc5b50b8e10ec38986d1026e0eac2de86e504ee0eb40f88897114222c40fd86dd1f61225e2da85c70e261b440f982110dba3f8221dc137075e216409b843b075a218242fc67b01922cda21dc8650b0e04dc1d5839508763c1c0f888a50aa307ec7c1443b826e0eac1ca83c71e0e233439d8620854f147c2d142778d7204dc1d683ab072a217c04282771146229445088ad0af23c1a13bc6b910be04dc1ac8277054e1cb213bc85f0b8e04dc1d585bd0dca18dc35c835904ee1ca4153c56f10ca1afc43f4277875e0eac1d686b9010a15441ca85c30b7a1cec1e391d10af209dc46588bb113222cc6548381036208f4153884084ef1b7438a88450f3e225c0f988b1117e08f421d8276912f1b7418c8ff08aa3227446388b50aa222f242fc137115e0ebc1d583ad112e217a44fc4c708a9225e35e886490bf230444f88cd117215461c081b10b0e08f43de413799fa04dc039c1f303e201cc6634137802207d400c81f7026e0e2c1bb85511a2e34fc1e54551826e004400f801903ea07dc1c58377000a02e4a61854300a218dc39685bd21ce04dc008801f003207d40fb838b06ee001405c8ced10be07cc0f8890d03e20144638838b0796150c31b872d003200142aa854b036616f407e94712412243c8ab8d4d032e128400181fb112d04de6858d1d026e0f242de85b50c4618dc3538cd5111d04de68e8d151a1618dc2da801103ea00642e381f7003e0ddc2a885430aaa001405c845f1a8a04dc3688d4d034649241fd4d4d802200640444d458022006469fc33f011104de0088023033a04da68ecd1d10bd349634887349a3b0f2c1c381f30b8e07c40f38ded1a39347e1968f709a3b21940fd81f1065a33dc7c64d1b8b7a16d430f4d199c0e093c7bf4d159a2a07cc0f882b49a2b07d40fb8d1506ee345e0f881f3121934561e48d049a273dfc7e082271b21343e06b82869a1701448898d050792342c42f81fb1a1b07c47c14d0b870e2192682c1f303e234060f38cfd8b7a16d43114cfb9ee2360c1138fb499f3037c6ec4cf78d7a2242676c0110032007c0598004805707d40fb8389291600ac1bb4ce78cca0e44a45417fa8ca22220b4c16902fe06240c58d3e82d305a46cd817d1a89)))) (q (q (ReplayFast.packedGroup 6 0x298a8bbc511111d45c658a872ca2bb2f3c3265155890e292a8a3c55f14a9450e2ad8a4ca23f105c7aa4d1587e602c42314bcf890e125c52c4bbd847e345248dc4871236126c5e74b518686235c79c49a184d2137a318c631012e110a46bc9a111ae2d424d0c8d713412d861a18f3893430cd419489a096a3269c1978b5096b72ef45b086bb16b52afe15185b9245525164a284791295239655f88e48cc70a5c18746518cc6194403944c58d76131215dc05905752c7e1ce83a7163d10c61da8430982726a46eb84da883310646094bd1892e121c5e8511387e2535a887c65b2221441e14e8858a203124c4e250f7890e124c5d750f3920e23f423d88fea1df1b7446650ed86424b02872c8a711ed438e48581d511c1438635f90db8e2a1b7418c91bca1a31f5c94c493988f224e213ac21104e9433636e91dd0e2909d633d827518cd430633b82750b6541be8378902a0fb0e2c417506f89362a1267bc5b119ed41762c39428a0b70bdc14f82e30511412e76788069c5738ac87b89d29c7b144c35f870a98ef144c35f861518ed0b5e7158e3c82a32a142428a728013054416b8008a04f157453450158cc2193c0394fe19c56148c80b4fd18dba2e227e0d12b05452e9e36e8ba6837f4d740df4fbf87b228627dec5b124f13eee031816a9f6b1f2c8634fb1914e28fa7d0c8a716453e6e30b832d0e153e5650c8211147d3d8e1c28d349ea71b74a7c4f2b920629cc2418a5c9e0f432c9ea8a72853f1c3c14f4edb823a009a1eccc6714e5084e1ec821280130f640044ebd8dba2e7a75cc0bd02864aca325c3ad071208fc9169270827b18dc02885db071204f411f91d9093e192c301916100e61c3c17b4eb18aee29ca468c8d117493a4619788249d13240c2438a729d0f1b745634e7f852e14a273dc789043601bc28e4e79819222f273ac3b3118602448e04e57a63e1cca724c0bd15ad3916920911f0e2930e661c919c9c7b148c7ae4e19873a43046544e118ad230b2703c67b221d37b619a888e9b9b0e741be90c118cd34d692091471131215686784b58f82201c41883bf10aa1bf425a42e5875206c486790cb05ca1ed2023c2051f1e011a692c37f1f520f148b348d18dce34d23fdc7fb11a121de1d5833910ed229619c93989117221486a46ef8dde1c6243dc091034e4da401c802690e708f46f343d987b2222c43d847f10e5221606980cf004d21b61da83e9038d218e06992ac90b7157c452913a909b1b6c6e644fb84220bba1ecc4fb10e6221442d83a907b113ee4368d2529ba050c44284fb0fee210c42693b310c521364398f9f109a120c43d4dcd865e1c12692c57f1109340630a870090db34044364d1b8e7e168a682c56b0e7a167a680c873073a0f644424cfd84d2009c1f984dc99631b2c88544f3a31e13ca655c0450f1d30962b491ce981b102c20685ad00160fe21ecc50b07b12f4e2b587390b3d0f6e16c86e71b990f661ed83d917a52f5636d90e525852f4e36d92c30afe439257cc7b915f12dd639f93ee96d306ec23a44fb87b60f6436d84fa95f321049614acd86fe22aa561c8dd0fee210c1ab49a38d7252b2218c3e9039d109614b8e8905a91066212907d08324262212c431084a41aa4a3ccb113b92376296852b0db613c246bc31d06460c644d148d58ad61cb2462c041280a04e2461c5890a82072a459c37d0779229e2af92550e2921ae1ce837f2996157c1df86f70dfa47bca4d486182b24af40d280cf01a609a2428ccc315b11fee3e090cb073a15e46928c248d63035c14545ed8bc618b4039401180222f4a2e5c0111955004e00880128b9300445ba45c780222b0a2e1c01117a916f60088b688b6b0044358455380222be22a0c0111599139600888dc87d300443fd4361802217b2171c0110b950b360088c0c84d300442e441f78022154a0fac0110a8107ce00884e483e300441f4417f802209a2039c01106c1009e008802680570754a6840238096332a008ccfd1a0a008c17185bd00221ce4430401180e634140088023069207dc0fa817f19ae07c40f9802a82ff341400880230692170c2da838d071e0b3433488a711aa235c31d817e8b7b07c40f991a71a0a008c008933c83ef34140118011068d05fe0f981f120323dec1148fbc805721448d3401183e607c468085bd0b6a188c0f881f31192065c0d18011067621ac0158f7704523ee2015c011067607c40f988c9034607dc0cb886b0b7a171c01586e502fd00ae2de85c703e208a475f82e70dca00aa435c1f30b7a171c7dd900d1dba07dc173932483ef230c28588c482ff07cc0f888c91f863eec0d186f31f7100ae0f88f8080230044011c2e30b7a008c1c488b300550046008886a80570b8c1e3802a802307c40f980111192346c0fb83b906820b8c1668739128e05fa0fbc1f303e2478a008c2cd07720b8c1a080110e72251c0bf8dec80230ee41a0819703e607dc008830f0b7a171c3714ded8b7a16d40f981f10c46469a6f5c57127d90b8e67e82e29bcf0e9c8714ddf899614926e6c6df1e61366e28f83749b0716248ff4d4f847a0e646a749478b7a07cc2e381f70766251a6a7cc670cf643826a6c0c91a8b08f440b4c498666312269fc6db1e6134763f1883121964c3a68bd1ef06ad30962af8c249a2b0ed442c40479282011c2704d0d8ae21cb2315c6a50c56) (ReplayFast.packedGroup 6 0x914013528fa51e4ade9ef8a48a51f142453786b7144d4a2e916821525be2fa44f2522d842a29a2912c7ad09f545663c0884725d931362ba8c4c98970e3466b47bba5fe1eea16bc58d05ad164e2db920e842b08540f0855d0cfa164c10a81e10aba48b41ce81e12156280a2c9d22522b208540f0855d0cfa157462581e10b264a2a625c1e10b1a52347158c4b10221d5c945c1e11879164e2ae87c90f7e312c2488592a44b0854912855d03c219f2916c7c90f7e4c7a912c39d0af2078492a8a86a2b308540f0855d0cfa4564516467d8a121b6c33e515983c215741bd935c9d230eac48782909be71b84984493f86221b6c4124215842a4c9227ac1490dbe13d210ac215127d35ee2488a849ac30ebc11f88a48d6f1b6c7484215a45a1adc10a4a9d98b62a72129c23d04a5229606b8e1b18e51ade35b8fbf256e035c3258c73114a2c8e6f9905a914b4f5c2ae8f11114a19cc0fe884108f24a3a452cc7310a61ac41ae82fb23891ade2ae8fbf0d6e4f7c1d78b23114a0e1c78883cb06222f6c42187ad08f2285451d8c8984224e225edcc5b27662832591c83121964ecc94e48a58aba11e494546b783aa276c9d988411086434c3d686b713ba44ec5b989f11172277a35bc1d50db63c444ef8149063d0856591855d114a15e428c8a4f1ac2165436d92c7076a035c4038809101628d486590d30ea607f4339915910a61ac45ed836b06ba085c10a833728961c1430986b90d4207dc6448d7b05f648940e785450d6d32264fc8a2306921edca6d48a58aba2294586857318e63efc2848595100e432c36d81fd1e6219cc8b186b0914b15747df850919124b1c4ef88a527ae277442d89f0a72343fc171467f8dce34fa325cc73161a152406b83b503662b5c8ac864b00de19fc9154fbf88f229ca6b0ca4f13c232261d48c889647157459185191ac24f7c9c84d618a3215e42ca8807219635845f493b313b535862bc8595100e432c7df4b239ac21b9c2ae85190af24b1c2ca8807219634fc5918c67173d2a769d98a9ca723293c4358a0e9ac315742bc85190b2a201c40490cb21a63584527938ba766283a6b0cf111ac24ecc1ec486b8db6390a377c3a5191112d61bf839d0af2532c43584b50f86432c86986ef2935459e4589166a7071214532537986fa27f29bac24520b5094e0fd8252a6d30e147225365936611f4471535f83e217e29aec579073a37b29a4c5f712214d1623e89cea67b085c1a2532588f2124c47f531f8a32312a98dc0d101aa009a989c37d13b14c361a48f3926070cac3694d11890a28ea3b2c48513fd00a69a587650c6e19840288d1121fe07c406a8028a177500c85d505b820a041c01c80b88bcf08fc8b794b10bce016482d52dfa5be25a2977c39f25dd4bde0ef88fca5df0844a2152eb86461b7427d52df83aa2792871d0e303b2077c4bb52d583aa276a964c49113dd234e39d838b0e4e196c13388d304c54ae69e68714a56f075492f5293a5261a9a957c47d12d50c7e18f84faa55b0e9c9c1529f86ca30ba78ecf1d11f915de2bb8f62a53b11e450a529399a618aa948c09b13b1080632b8200a51f434c945ca79227628a291fc38313b9443e167863700a2096287bc3ab0b1a0a42866c675154924de2888998923743dc49b472180161c82428c3a3219904f634f813c8427065c4284181806a48fa02dc05b042505a60b481808593246ca5e42bb85920aea623c4ff188d230e1d988c28a0b0df486143c386660f0a00dc505003522560ea88949a07075c68145f98722443a2ebc06127890fbe2eb83ee857f49c411f83ad29620e2415f446b8b0611aa109c5f9042533ce6708cf2913b0c8c44e4c8983aa322265bc3b5196d171e1c685c6a4f702f46f352798722196c39652558abe4952447c55f111d49b606492fca4bf11e44f3488f86fe223a92ac37f1bdb14646f6524d88f229da91dc47912d509c6139847104e1461e28c9186a45b11e4525522394a6121452552158aba284a908c5771549481e1208243088547be50f932113e547961cc90aaa3c74f5450e4bdb94aa2f6c4fc43c5863a1c541e2911e99bf0dfc66f511f86fa20ca4a8c1f10209248e4a88677124524e633b8bb8926f24e449b418d9a66447c0c651e18b6216e47b4c23f1ed2483a701ce032395474602891d12961429663f90a49f0708d47c151df924e12144914c63900a318c1314651847e085c32882f687e315b41f884dc86df0dbc130429f87560a7a7b4c20b0d36098a390c00f157d193e390864f1ed1477632e91e0a3a318dc9a451c7842a2b5a8e1c6bf15d50afe15f8260a37f176c9ba51b58a7648528d9c36b023a0dba8d8c345079546b613386a10486538a590d2c716413ee601f803b09b9358650f913b141534ee7bb8fb9045240321a9c35304cd1ec67e2902104523e0a328c70f0ca233820c2c23f07121ec48a04181830234ec6ad81851ac14676243849b14ed1a262d68688997f3a2c65f516b847e1914043803d275132166428f5b097e3cf27e0c1b522d53c6678c82648c571a94315868a86d30eb41c491d915ae3f0489591290fa20da27e0c3ad047e472c8ec80171f81179e13385e704c1447e1c18a54970f447c7b04b858a2229325c1cb87170a0f9c5c14cbd8a7a32f2889c6cd222546662428a8c8b7b15c42de51978a2e144452d51838a2e)) (q (ReplayFast.packedGroup 6 0x173633b93f88a0b0584528431f9482286c0a2831e84db143c7154161951228140b0938514ea0e7489388490eae0cd498a4161a70a05844ce8b0d0ae609b41ce85cd0a0903761c780dc8a0b4f5472b43bb98d21edc233426d98e6050c586857301ae0ee49c292bd13a6272c1ce9127108621243fb8757077a141406b92bd0cbd0586136938506664c543e090cb264a432c0b093d5174109b6136938512e226741d983bb067639fa1ddd0e90ae64af405e89d10776334c5f78ca91695334e42288490f3e1d5c0978d4516392fbe1948cd293a34c543e0879b288a35145a5499da28a4e1468087c1073a4c12282c749100212744e8426da28a4e14136850501ae26741ce8b0d0ae642ac3e090cb21861ccc5f786e11741267695e930884db45149c28505133a0e7485587c11c320e741364e19969605845d24cd3a7262c724ced385133a43a42b98e1919a526764ce857f13a5007e285801ea66b118c23283f30882009a8a2d385073617348a2499d9c3226723c6ca1b0f1a29d232fc329134910ee19a843a8b7b197c2de5333847a479499a93d28a0b14145705325a7aa2d023e5c7cb18cd4c7e19d83b31cfd463e3c5918f26a14bfe53a847714bd4ade36d91bd27654abe502837d06664a4ea228a82a45b0ecc29451b98e8e4a3a8c6d0e9257a15cc93d4df39be629aa4bfc23f12fd086610c88b4a29707ec7be5145a7aa29d2877ca1b148243b633b8f09931614e275cc39d2869395e5f78ba10dc24c2a6f9c9ab1511340686593d515c1234652083db11a1334e2828b40935711ec53a497f91020ed445247d78102009a097c329116504a6094812f004d1e6630b92fe8ca70c6429a462b8afe1b6c98e9145248113b621e867b09d9158635e83831a2d0b96a2892030c5500261728e5712e21cfc2d180090ca630b2004c969001225c41728e570e7e15845ba83ab12b61b9c0b281831a021b6c7848477029a26aa2b0c0090306158423b897e8ac325c472b800905ca1cfc2b0818307521e648cf838712de1f5c6694561972a0eac39f808d0b46149463d834489db158436d84a923721cda23ac4ed08e927262bf8583139133761c189608faf4e043eb44c589521312172c2e512c9262601092c285cb395c4b8800905ca262466e8f2a931325d46c18c988faf1594990913b13110b964b489711cae0b943eb4d0188ee272266ec37f182927560f889d50211334e23b89ce98bf20c4865922c8faf395c4b8800918be3e7c4af8c5f1b0625ac4ba895d0fae4c8262fc96b08ee060a4e2c23d0b0e271240bc6e720510d3e18e853910921d5c422879f10861eb436e8833069e0d3440b8eb905d92be61ab86db0a16210c3a98d0093af047c08e47bb8362160428184a90f7523ae8c688ea938b19ec0648de6935f0dec1948cdc85c30b8459b44fb8642084427d90ed03764cca4c5c8450f3e210c3d690ee90fb258c370896e801300244b88e570e7e3cca42bc6e71e6220e636d896e8f334a4c3cc86a30bfa4fec311479999a622a2175c58707361b7418e8c9f261602f4421884905161eb43ab820f10fa0baa004c96512e2395c00482e5a5a2031e4ba837f066651144b7400992e2395c004896905ca031c9b242e592ba0b94063839d21561f0c8699321268a23b2172c739018e275a136d3eb2155031e4b48965018e257212ad2b70815043e8f3917f0d4d031e1ce810f1f3e031c4ad41f783ee452a063c56b04aa0e7413680c7017a4d0c86787c1215509b64b08c3f12dd09561ce8739021f25d42b28c5e818f0e3c394914b0d921b0c17181f70d4a180c145409d89522be2004c009013a4abc46f4009801202764d8898b132a37344e24009a63e00242b2809d1322261c1bf863f073a1c6c41890cb258626ba04ec09d12b9031613687c0813b37cc99088312196319c4d9400992be25741c2863f047a37cc42b897b03620e9499088311072433c86582e50f6a1e649dd93432586095408780c7018a0274004531f92e2395c98f8d83137a263c4cf8dcd139d4c7e4ad895f10ea25aa6f9c5651be533ae675930aa2b3333c33b9158a61314144e551c9852e0b524ebd1c913ad4bfe2278696a2e30e448b852f7857a2c52976c3910cc2177439652eba2ae4944a2a52b797864ada8b8d3b522e1441e11f83b1220d32eea44842f19754ade303920d05151b4e19686d2a51f0394815c67720554a2e30a852e934f0c844d3522d98ce25aa8e4c8df0136257272bc96912e611ec4b54221844247626f9c39918bd26be4e98f9f13351ebe9b189ae863f0c7c3d792ee98871b7c4124ac18292051c5604c1d8a320cd46214a6f8a1215e41d186e1057614b4615454f81da08542a746b78ade1b2c9e4467da1a6268a0e2c3a10dbe071215dcc5b029237ca0afc5090d6d03b610a80ed03c2057c81391c928f20e7415d948d26f20cd46758b388577078461f8a2682bf03b40f082150cfa29a2076c21501da15642959027239251e45248509071631ec5e3873b0e52289c4fe86b90db60cbc1c087051042208c86587a703f6395a076d22d2516085495b928f0a1203b497b8a490db63c4453286e71472316c0a488430f5a1fdc9758c41142611bc06b8e5481db4a3c5248c4d100e432c28481b3075e0e1c5378c5b0db64ecc0768a3914261ae435d82970672307453382cf02be4f0409682bb25bf) (q (ReplayFast.packedGroup 6 0x1d24a76930c8b1705b488242e194a2015c2c5865b02c20e445178a830afe143c36d82e10fda1ae49d88a7c8b171d24544928f1435058602b81610cb6162c43487690e625234717473182c2015c2c588690cb61da40258dd72215148629081a88b9b099413381ff06ca090427281cb038e15140698129236512e600880d526be172c883415b82b612e22c5d2ff14d512e60aa81f082c31d3c25c81608a0b0b1414844b980ae0b3e33280af04ca442c4be83d30211058602b874f07220024417816127e24ad41e8808d06ca0cfca07877a82c3015c1c8874f001220bc2829337067e44641b18365072a0ebc62e80e502c2431471b858b059e2fd45a78be70cf60c8482b844b206d0b3e36e85cd0e62210c3a986dd0642185c46692b1206e1c2425c8b4682c30e4431b86610e3e393c167825f01ca162c0b08bf5169e2f9c33d83211c1a113481b416182c2206c555458b8b162ea2466c8450f3e210c3d688cc8b172e6c5648b250cee185c45a844b1fee468c7fd450580ae0e443a78009105e1414055858b122208fc1d6826304162bbe2d69129241d244602b8391105e1a5e34b8a888c8711ec5d0458b80ae02941c8882f0e1a18dc12d80510c8625fc1d6885906d203540f8811b0b16193a469cf31212e41ec467c41303051dee3bd881b15922b8455d8aab0b0650a240dc5cd0f33185c45a47838ade45c2282c05707221d3c004882f296214143c141618b9a05823c1c05707221d3c004882f0c87190c34b8b4f175250a45be4697a3a61a5a3bdcaef169e2ea482e8b7c82c31dec2e690dd108a206c0b087991c091dee7848ac88e9f015ca5b8df28e0f1cec0468553a53e234a282c23f075a061442c800f0e420a8c895849e863f139429e853b039607241b180d3110a154c08e42e1873a2a0c36d850f25860cd48de427b875208f433d80c90e9e0b8413d418fa5ce318202bc057031e530c52880570a0a063c32c93b5063e29f225bca1b10ea29d218fc39d00ae14141c7818f19161ae454186db0a064b0c421875306661c120c7c18f1409064639d9322831f141402b891118f64f7c39d93230fce0024a1c89ed14d6290453e86dd031e49f418f8a1b0cf6233a0c7c5150fce290436e814506460ea42c393bb031e1dfc3c1877b0f5a1d4c0c882ef14ea304411784b70e0d2bd614b92bd02b2218c19d80cf0252274a27dc8450f3e210c3d683a109f5274e9d381a484bb0ea436d825c939b437c977465f8ade197a4e5c0d125951bb63768f80935b0d6c4e649ab853a04ac96e4983a086107c6d045058a0a015c48893df0e760e2c8cf882f130628ba4c6cfc51f4a40ba4c1ca4113da417450d4911a55e294240bcbd913d91416517850514820a546c7897127ea2a0a062c381018a447a32fc6590c79141602b88b913721414528463d8b864cd2297c3b310c626ac0e34505a70a4a4a02bca89140a1414297838b00ae20bc93e93370cbe19d45bb8ba103f61b7440b863d1d9a3b0c7c0463d96ee185c89c90191f1e18f46868bdc902f07ec3db91391f0217fc488465f8a0a14bc1c58057105e4cdc3128617203644a48958207224a44e480f86dd16ad14e6900892d01fd14be28280570a5e38d4877452f80ae1414297833d0cbe141402b852f067a14e459286dd0d2f03942e688168a73141402b852f067a14e48768b568a73141402b852f067a0e2c07285cd22963e3c3db8d0d0a7114be02b8505071620bc32f8983163a14bc34b49838cee1ac459147d18c2e0cb44e946b1865a1a5e0fd861713a5197e57a90ed160514be58e83191649015e282838b0cbe015c29791c518e63c44373869723a6185c80f4697a246486c358452f81ca17340f7c6170c4a406a0b0cb3b1e122e6a02bc65f0a0a0e2c0b087d1238a49f4788831103de15c430b86970c4a290436e901f00ae343435c852f0b0e503202bc05717de406a34bc617130626b41d485870dba14bc39986b9108a527440d86370d2e19d44e541ef83de29ac520863d0c2e1b744c693491d8640924c6d019203e17dc67b86e48fa343bc2828f110cbf058432f898d03dd197e28287d1071647141a287d118e6035c32f8863135705742e18104931b0584282865f145e15c41c59327131a44e48918bef2295263689c89cb0cea448c8a547d19356263457a83a70fa12c8e7848b56933b0c5c4ce49ab8a0a197c2b8838b264e26aa588c3371a1126ae51781fb2272468c2e68f7c8cbf141432f89ab0716471418889710c2e2c5c588850f0db650bc88e49ab8cbe2f9406b8c731646197c5f280d7036614141c5870d13552f960b0897114d618f430b8be517df19d44678ae097cb22d423d8ae093574dd4748465f92e2197c5a0847b1675197e1d389ab0cbe2f9229ccccd148214e442092ad16e211ec5bb48738a1645a23e8c65f162d058646881611e2214123c6c58310e5197e19b83018c2e34220b0c1610a0a0ebc1c581b30cbe471458680d718e614ec468830105f61f443589327275a1a0232fc0e50b9a3cb210cc50f256d0586502821917de197c0b08ad5266e2aac33b933726fd08665f7865f0f1a4cdc0b08df30c2e15c406e863704312fbe5178617283e3b3479449d39fd23b347b8465f940a27b432f897113a34b5c520499d865e2d5a32fc5051e22141451789710716197c2b79327283d197e09d93fd1ced) (ReplayFast.packedGroup 6 0xe7c1088321282e09c43d1882a978f2d1c85c89398cf624e25a3c6db1fa11f3e23584f08a0b319c3e7423b994a292a081c0c722ba2fbc11d896b18ce210c42287ad0f3e22f45a3896b0cf60ebc1c394c312ea3c441e5896306221b7497792c112ba0d340818e4512d908ee2a78bef075e163411d94c30a0a3c44a618bc70cf6319c422879f18224bbc2428a42982312145034bc7874e29dc19b86171a1229ca11dc3870b1a31f42bc854f075e0e1c78883cb06222f1c33d8c11070e4a8c057823b24f60412608cc6710861eb41d783cb062230445018c8913ed304633d8c67108a1e7c23f92ef146d2fd67ca9442978f2f1c51d884304221eb49c48a7297df292c23f8a4697cf455447c4be591be121c4b54bc79f5228ea3e7c5b314ed141688586650a0a534a081cf11075e02bc32e8d1526b61f3c0814bbd94522e9e2428a3093730c744dc40c7818e2df6514847f144921ae283886a969302bc32e8b7c818f031c4e34b3da53a284a4e3ca1508fe28422e6c6e71ea63cc225ccb49090a2cf2063c0c722b9090e53f848514e1031e1dc858d04861d24063931f063f1b9c072831f01ca1b9ca3b8b3f21710c7e36d90b90cf619dc53b4243818e4c7c12189c715ea0e345d3865b291a173425c80a5063e49e435c91970fc22ea618e92b8974f1b9c1dc858d0e8a1f8436e902e95eb27f423c89fe938f0f143f0ca3908f228ea121c0c7039e0e643f0838f19162bd435c82432766141c36d92b71086211418e87530f3e27dc51d8701047a08b413847e1839e34cc60a8243940629cc11e83c50cf6463451f40ed94f2373450440c781da031c2a789c684031b6c5d340c7818e0ee42c680ed0e92200422c8243169d03b607687e10402031a5bed48310d11f863f080ed81da22f691d89688fc3031c32c93b50af2090c4ae896b047a0f1433d8de716fa258a121c57903c2090c2ad8a011b9a29c2121c1e1073237b48c3837d0cf627fa063c0c7048625d44b9837f0af232a41e0c8490eae0ccc4194243818e0e640f085790fc249548cc40c7877216343a283c1048603b40634243871a1974a7092a30d4e090c90c43c1878203b41cc896912ea25744c4896e878334cc1e081e112ba20e411e83c512c625ac45e8b7d817a14ba1e0c57907320f043e090cb18ce1f825a8c48514f11f3e00b87ce8403196c25c948d015e1da410083fa969f25ac5a3c48512e52d165ed83d8839f02bc1c6865d0b99040e44281032756073a5a1c3d9004229a2592c49b090e2d0a591c55b26b92c6e2438a149607121c5a249d1890e28a24dcc6df115926762838f2a81bb15c433280dc922300e48fa48cd890e29c23e2c38f0d961f144004827a96a4fa4403481b89de3d5240bc55f09691f864b5925514f11ece3708c5b0f131fe4611477b98b627da3bcc0af0cba320c434474f8d7a1c1441088230fca434c9b74731874a315234bc29507021f0c34b87a728151c9e65087b3282d1c1e2b68cfc8d5717244d585c28d2f1f043e187b521a64d4a321c083033a3b6a2a9d201077515061c18b1a8a4705549f9422f87623b3a115c22b1aee3eac1178f6e896f0b1ca57443186b61f82182c00f001605aa170c5ad040d08ae1158229046a3602115cfdf044e3722037c06f045608b411b8d7e84573f741158dc6859f3204601823518d50b1e2138433086a36a2136c06922e617ba037d04f1b3e08bc7e64057801a4d02008c05700220b3c0374161815e199413289a90ed101be02b801108b21d24025c3910cca442c43492a306d60d943b4804b199626a43558e2e80531e2469181008023015c1c8870d05c200440d98029047e214c06b83b5177a43fc3bc8287269602ac0f8860900de405421892f70a765272014c01105c200a49ef80e51e2205849d786e70dba40a20b0cb9b0c862ea2014c05700220b840b0816d07221c341e6802910020c1432d8727191a09b425c8cd704820b1c25b44b9815633fa25bc241076614ec29e85412366034c0e742c7876638ec13280ab0a820b1a136c34704da2902182c16102da0f3425c402982c205b41e6805705c21d24a468029068e29040b0826d82da1b9c36e852304da4132014c01103660b840b0816d00ae0e4438682970766335c9ab8241005207cc25b81ff19961504712860d060912de17080110766015c0d98391052e4d5c0b0816d005207cc361870d19ae090432d82650156150425b866324ba1d8435044b78c06182435042c7852e0b1c09c8e250aa60c12014c70d0722335c12083b3052e523432d92790a7a14ec01481ff0a82073c06991b3058602ee3ee83048053099492980ab0176072a008c2e100ae0e4438684b7002208fc9cc83ad0051004600884b700ae1c1c34b44b793da0584008816d29da2742008c2e100ae004478884b68d570e44365910f2769154e00b882680231c3400890fb01aa172a25bc16102da53b425b89ec85c30b843988df3145e1cec02b8727178e05840b686ab027626740b08057178e4ff452086dd0aa63a4a398c05705c20eac6f9873b27dd09b60b6826c89732a2450d943115050b8602b82e102c205b439884b914821d3ca768817145d1d3e2fc8137008612e411f81b301ae0ed47018bbc8e630b840b0816d13721cc41a1874914821d3ca768b508e9f015c11f88532256449482f473180ae05840b6801101ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32c8f8821721d24af42a280d90252069408e886d007a487c1694b33821a06061f7915103012b4687a85f08f93530c3e247bf8f921efca5a4099848a034422080a701312a76083810901aa170a4dec645011126ee5438ccf14891a069d081068b7b16b42d785bc885f42f434042038cfe3caa09ac13504065182211d489197610bc2118b32936b457c92849b1883e42123a8c55f0ea246aa0fac61103e926160e381cb23ea4d6a4bdd35b008a46d24bcc3b51c36071a4b4d0b5213213bc78248e5a0423e0c6ca48cb807a3d9a433cd95284e408240ec3b5036608fc65c838d2722219a361c54f0d851b2696f91ca8d872394880848711c9192640e8c9b1e4d07ce06b81f30e89181e9068607051510fe83984ef1dd10b8e24e8a3c83e70e3c32c8c8b0d921b0c171843f05161a8430181f28c0f0a1c89591290c0e1922414c23f071a4cb22c7d19d120d0b5e02584b9018e0b5c2c7840510523c444b1888f90be25aa43fc14d1df920a64ad858f880a3c440ea89df074e4b0c36d81490646489442142d785ae3c442c747af8abe25d22c7c82905ae012c25c80c710fe223c1d287af0abe163a447c979130a0e7c5fa487f90fe163463d873b1fc121fe465895a8b1f258c0a6887e838b333c0a690cf100e52d4296858f038920a602582d7018e2fa47888a6f13bd1bbe40390cb15390b5e25c804b05ae1bbc414897512f6163444787c50aba25a24bdc88f0ab625b2447c399104d20a61cc85750a0e0ccc44746ef89720b5c063897b00960e9437789bd0abe141c97e80c913651bbe2c686ef136a1f1441489b08ddf156c41342d785ae012c25c80c70dde31ac1cc89bb1862433c3e08c3c93771bbc6268c6a8ddf14242a7838f19161b2c4dd839915a2051c377852d18a52b464dd8399153e209a4ddc9bb074a30c43c08847276526ee568884f8ab621aa16bc04b0972031c16b8c7d1376256c283884f12e926ee4dd8485136531f66358c4d0dde157c5a8cb51151931365928c4d10221d5c8ba89f098d7451c37789e0919725cc8ac896285af16343a482d6809712e4063804b070e232c6358c8118fa446479583652546320e7df8a68990331f40c88f1113d6280c5438a3f070a09ec5394c7d93d607544b74c6b818e12e44f5887514e5232e02584b9018e27ac7888a851f2a232c86042d790020b5a27dc7150dba13ea632c9d913e227a49b489de98ab1d945034c29820e041404085c2983b060c23f896a97d7075437a8b27890a25aa4e6c3a7139a09da3ebc0830fad2b8e23f89e2930f004c0d648558cf619dc571404b9f7e29a459381510972293c02581db074a15ec543837f10aa466c53948cb819229ca025c58d1e561f1402581db17d6232c43a8986982308f4997427b8362319c4208845108e1e7c3c0827a97d7156c43a8a70971f03244ff48cb8af6232c2ca80c910221d5c8f289fe9657451c1d292fd0192292a593c0c713d52c962af89f0964704240828b2180c2022258dc68b0bfa1a9a581c24115d704149548108955f279c23f818295474c4c8ca4a9f8ab627a24cdc55f150d26669268a6c932b020c01349918abe156c57549878a222faa4bbc817151924de2ad8a7e912b121424a8a588cfb27bc24289e68973282c015c02b018e12e444a8977067e0e1c389858d126e19f4046911906ca1d049518cf1142519f64ed833f070e157c4c3813313e638d488c8a0d06c64c04168867d1081261e71a8a1713e64da450649778056225471a85cc912b031c44a84b90abe12d450744b9805612e450f819116f924de4ed81d911e5247624a818291c330a462e44b9818e12e444ac9db03b6283a25cc0c7112a287c2c688e1242a1f1425c48e191c20e6c4138a1891c3163459692e1100e52d4623855d16561f145934895953e2abc554839d104e16342ae855b15461f1455346b786fa4c1225cc55b142d03762c680dc8927464c1e142bd829a071210ad4c30a9d00ae50580c7042a00ac4af92d50a9e530c4ed8493143e0eac14b833920962252015c0c7042a257c96a802b0b1a276c15e87410fce124a15ec5190a9e1adc6588665221621e4a6982bd06ca0b1425c84928d6f2384249829706721ada470c51909260eac14b8339097121de8258594897315ec50b904b171d124e96b8a0c8057124c4af8b2513b6438c25c8895100e21dc87184b90a32157c015891d090e2c8225cd4c311c108560638b03141e2644507858d29da12e42c694ed042a283c0258659276a24dc4ca89771332261c2ad880f86fa203a4cac659276a27cc50b837d164508562c6821529da283c25cc95f097215ec1cd9255143d12e655792110abe307210ac4b9042a26462a7899b12ee26540ed839b1053157441344b98b1a53b425c8cb122161ae4414895f13b615ec50b855b183920a649b899116622cac2bc8b8f066e185c41444b98b1a1f145078937163612e42bd8b8f10221d5c63289f296372ab42428aa496072c6c4794141871e0502427c55f109d238658189288927153c4708493132924de28c893696fb28742428a14964b2c948ef42159322085459340c7818e271a2dcc5b921f91ad604080d3020d031e0638b7c85471ad415149d193a219325fac55f104d20ae0f3892d28bd15de4b081df11e9040e52a8a4b13f215dc52640c7818e040c2ea8bee8f472fd45014271847a) (ReplayFast.packedGroup 6 0x27406380d9098b035c1f1c6c9020d0c1662d8a8685c711fc4f3428f8252040c291815511061344a4940d9803e0a941179459018e2fd41178f2b0db61b9c2c680d9042f1d1481740d9854a08bc00f9459018e163410b833b02b2199c06c4217842e267479586db071e007c11782a528b2031c1da858d057a0e8c62d88490eae0b8c32c82eb0f8a050c14742eb839625ec4c242e39236523c35b88f0851f316c42187f7051e308c64588cd0d722ea449d42bd946a078c47b40d9876a071c06c80db02521482147c91b291e25143c48b38842f08bc00f82a5042e031ca2c4217845e007ca2c828f21d20a5c95e84390676032c0ac854501b2484c6038129042e09f408e81a5243e32dc01e82d2851f08bc3738f2b0b1a1d2436d902e845f08bc15282d7051e02747888c7301ae330c1c391c515b2041a147c01f045e2f940ef864c813b007c04e8aae845f0e1c152833f057a08bc389833f070e027488c882f06c60a3c63242bda38a031a117c5d5045d09ce2c7849b0db6185c2428273126508be04e822f032227c2117c22f1c6a02744f782a5266e00ac04e89df0cee2732139c715064250ba117c5d5013a27620e2c6bb1a2d00860108fa88207026461480d50b864c44013409d8206007c0ea81b9183a0e1c04e81b9054a163419f81c50056012c88c882f06c608bc147827314790a3e09989d3060a0822139c85f14e108be152804b095213fc2bd81b117b61b6c0df884314761fdc3e7420389f628f20e2c33f186202320dfc14d0f65027604e8103803e076c5f7409d803e027415282d727ae2faa04ec58d067e0644470819104860a9499b802b032206fc19f801f02060e3c2bd809d0b7a4ecc42188450fee1e7c0e2849d0f16050c521829718360f8c92792a0838b08f41d2857b0cee379c0dd82731846083c36c86e10b820b8a04ec507054a4cdc01583a50af606c42c681c514da02741ab884110861fc43fb849d02860a3c08f822e838b08f42bd93b30cee210c6f387f7037612720dfc33f054a4e640254103803e07544ae801f0372064448e8a06803f0a9400f80c7020606fc5928202820707142ae8103037e0a9400f80c70b1a27943e4867c838b0a9400f804b0a0e0a9400f80c7037e19240818667009615d43778594837f0a9400f804b0a0e0af42af81bf038a0a9400f802b228e31ac8f287c1219e466c53c42bd854a007c02585750b2a20443ab802b074a4bf406481bf038a27fc8f28b2a837f0a9400f804b0a0e19240e282bd0abe38d40df42bd854a192419f83870206007c01583a502661df40a18c2713a50716152864902060af49da86370cce1b2c1c7801f00560e940d8813300962a640e2823d23ca0df499987c10f6a07e49cb41c5838a27da15ec6490206163463d833f11c1040e152801f018e012c2ba82bd02062644a3a82eb0b2912d64f489d91ec627c2081c2bd054a007c02594630a0e12d4152801f00560af402585750b2a202440890d30eae13148f28102898b282450087e313f112d6152801f0096141c1528649057a518c00f802b074a012c2ba858d0b2a1df44048143029a1fc4117811f1c6a29142628a3c857b0a9400f804b018e0af4015884f13d10af6152801f00560af425a855b228628048f287c1219e466c53844b5854a007c0259197057a00ac1d2857525fa165406488110eae12d48f28a4a896b0a9400f919700560e945c792fc857b0a9400f802b074a012c324833f232e064415e8297075612d42ac893727921ae436d8ecf0c2e208438044b5854a012c01583a5057a0eac14b91970c920cfc2ba8876857b465c413852d0ab60af451e42eb900e432c9d9802a845f0cfc2904203854a007c025886b0055007e00f8a91040608bc4ec837d05d62c9425a89f085d71924333916713bd08be00f864904064cdc4f0401f845e007c324833b26ed007e11782eb003e205c1be9167148906fe52281c5150d007e11782eb06fa007c3248a91266e15ec099858d071e1b2c40093b50f8a1a6c0df84fd0b8a157481381c5147106fe1cd92e309c20c444a088ab28c20b543e08363219e06fa2e2c37d0dad0bae117801f0c922a443df8801276a199c34d82eb13ed007e3248a91045e0e6c30786671a661efc85587c1219e42fc0a185c50db2203c2af899b29222a34199801e901f2a44324860f067604cc117839b0cce1efc85587c321a6203c27e918313464b8a3dfcc6b14061efc1e1460f845e0e6c54b88bf21561f043e190cf21a626ec307855f298a333c54248bf917e08ba54bc64915224cdc54b48bf93ee22fc501422f8c922a4499b8a9f0cce451c11794b5149d08be324822f153f192499b8a99946a0714527460f948a183c5214a97a9822002117c22f100d2a462bc8203153e2a8c54b86491132201c8658a9916724cdc5484aa3953e28042ad83a9104e280a54fc203170a2a7c62989e128ea080c5514b85970a0e6c63e90ab0f82432c59c8a7a970b2e146298a4c970b156c32493370c922e141d48c2b258e1df436c8a3502861712117c297067608ba63ec55b0a22203a551c579073a2a8a635c55f1411314e99b8648989b1aec5264a93a52235c454948bf999e1dfc3fb88be98634e643a242038c92080c61886c998e6055c0a9888101ae0ed404186c89863080c06b8106840719241018bf5852e056421c833b10db)) (q (ReplayFast.packedGroup 6 0x1314063827702ae06548f7415781b2054c0ab80c705b21b9c00f856f07164f7c0729327059208ea13bd4291425055e0ab80c6841b0c6414a885082af0b6415e415381b2007c0a980c704ee055c18f8fa1114e08345cf431f81b2007c13b815702a6031c4e381e3276509de2b690e9257a218c0ac8547019e1aac4d58553004e09a4041941282af055c54380d9003e054c0ab8a1f018e15d40cad4291489055e0ab819527be09dc5278a3f05d70f145014277832a4f7c5f780d9003e054c139cc4f018d065600f80d902a606541d38b3f04ee21143cf87a2832b065400f80d902a60394063858d0dce09cc1c586c7040e0b2452186db13ee19dc0fd8fae859315d4a1442738dce1d245e34195803e03640a9858d07721d2418f4157803e03640a9815727be283c00f80d902a6283450c850717521ad435c865f19160d6c94a4157803e03640a980c701ca055c0ca8b2d07162cfc57986c7040e452a0cac0d9003e054c0ab80e5018e1634373819507161b1c103823b942a287436d84d10cea3eba0cac6e701ca1d245948b310db62f5a0abc0c7189e28620a9c56d161a31cc36480990476151c0ab815309ca06542e183f307760132138c37b059108ee5868c73013215140ab81530e0d083663381e3912e21020a7c9230cf619d449341218d7e14a2080c67f1205036608080d903c504061068101018e156c06c81210af208ec0a7919704e2165440490d3253241f42018a0884e3048408085790ab6465c2ca880721962d145ed8a188477156c47f88f30cf6465c60c420d82020e7411d410181b23a2409080d9003e19fc08089d117ce156c2bc83b5232e165440490d325320564254880b0ea6201c3f290cb041a1b64397944908da29e49eb8a770d7e0cb4958420d867a0832080c0d90242007c61f89d081db316c51040d981da040450b8a01024229c423c8dcd14ce0364526410181da04844408a3d07b629ea076c4c5018e03b40808c8305d609c2080c0ed098a031c09080d9143213fc5f885c1143d03b607684c5024209cc0808c4710222bd43ab8b3d23ca1714525427384e603b6262812101da040211dc0c702420dec2bc855b065245da080ca4f1432280c6e68a7281db1314063855b024213fc2548c47100e202486587f121a64a645ed90e910c60564080823b0cb22954076858e8477151c29d8545236a11941f285c309860a744eb414f93f208ec5074121829e048478e8479291e23fa201c909143e329453c43258a0e0c920a7c14f0242299c23c8a7085930c4c75c414f859213140a782eb82b20cf443183af105e454c1ad87dc829f007c090814f05921314641827189fe2e4c59e93df04e10b2609084c50592320c00f814f15ea2cf42e28c4f14950b260908273898a007c0a787e115ea22c413942bd97b621243ab8af504e70e0415e8479149628541398a3a857b0e045098a49147209ce1898832829f289c23c8a2882431644090814f03c72334480414f8242007c0f19197029e530c1398159067a3cac25491970b1a274420187ff023e1482139d4c3003e274413984871476229c53c4273a1ca24220a7c12120de078c13983af0b1a053a139c12104e5078e0908f2b003e04840f184ff09520b2415e90e9257a056429d854705d6141494c86c10ffe20dc08f87f309820f942308091016600e449f81a485d7048417541e391ea078c511450594aa078c48442eb857a0ecc0ac865905d50af615e8c5b0dc2210442190d30fee1d4c61181430a0a031c94c860f143e16f452a460f8cb20bac1ac8c8b0d7214a618c94168a0b007c1da82eb0c6e19640c6871b08072f4448443258632310a0a7c33d0521048619283b901d206e40b681e50f0a1dd409080d981b2031c0a79197080609c451e88a71501100e06c83af067a20bc1ad852884e32d1442090d325322a1c52286bf06324ada0a7c0d92986315483e82430a0a031c5a288450f3e053ca148a3a829f0e9c33d84850f46290c35f82708243036406389f30702285c50c84a909fe285428280c7037205b42e08a1f25321ffc4188121114e18ac36d87e5029e100c27845c1a9862df2296c4ff15950c9619280d9018e14b45268a5514964344507452d864a0364063852d0b1e17045388a010b8b19ec11e918c8b83170411e8c4f231a19ec53945c1941243444ff458f943e285c68e8a188a5b0c9406c80c70a5a163c6338a7114f250cc51d458f909216f43ab8a010b1e28f22dec8411092434c3ab9299141229142c7c313223d14b60638a1f142e4a6441890cb0a5914162ba8eb0864b0364063801f064a43a44318159076615142a381010cb24d6ca3885c318d20a7408e91970a5214140d089f903f63dda282d1970af2031c1ce837b076614a418881a1077a3ddc3e085050eb104060809222864b036419289f9149628d4507867b13990c9606c839d064914b638a8a0c864b031c1bd852d141a28ec19287ca8a5b031c1bd831311620ef2282c4d10cf607ec4ff44d183f627ca080c39d013a21243ab837b2229027628291e31429007e00f8591013903663648c7301ae055c0a980d8813b08bc080809d1946007a080c101013a07ce2a788bc82030a9404e82d7045e007c2c694ed01ae134429786e703e6149c64d81012159134604e801f045e488c0f08b4e82032d1c0f0887c81b3170c080409d854a) (q (ReplayFast.packedGroup 6 0x37601081250cf900065c992230b1a111406e87130e8e00040ed89ef13ce0e74893884121a6052c072902b13b5052e1bf855f0e3618dc01080af175a44ec0a54001888a00021efc50307bd12e637a89ee88cb143c27a44198ada4cd21ddc56d0c790e7e2be8872818b0ca406242bb8afe0aea023c4cf008d08560b68214864b0e7c608431f8ef247aa0ffc1ff0e4104f634c813c826b1b3409a4313815620a216bc881263d0af60da9106854712e458e420d82da1922103c2a505ad012e152804a8237046c151402b854a00aa0f2c16d0a9d028e88891ac81431c34327409d87225042000c02112fe06e405780dd0e2603a4125816d0b1a1d1c072809d14a607945258a0f0f0e19e43b18e1d01460004050409d81ba0084092897f0706157c35e87191062432c04e40dd8042163406e814b040e22345248a6d12fe284c2d9802112fe26bc50942078042080c52a81db13e225fc50f8a8d0b1a46e2101d4b90041052e092820c81bb0084152812527b2037452a81db13e104964bf80c6804300844fd847f13fd008618981250042007c0a58183144a07ec1018a6310b62972101c38b0e76508a0a5c51702960c9410186bd25e220dc3a9846484070c7c8c182030db62a1a0a5c313024a008400f838b0e76530c9eb882f284215441dd8a270aba052a092c125179a2982092c125003e163415e8c69040a3b34103892d001616b48ab874108310af600f8313177a189426041258626049400f838b0ade4c9c15e8bbc898307ec196913914c2186c7c58a850db633447d642bd8c4a44e415e44b587fe2b0a24dd201125a042224ac1fb1a3d04960928a0109361254092801f13ea282494c883121960ea424ed2c31405126e24d83130716127439d8ec527ae12542bd812513e650a44fb449b824a126a24ec125140e04943b2449b803e27d224bc35d22f91256010812513b11196196944e824b11944668124890f215486644658a220084232848703064cec4f1857b1a6a298a243c497024b04943264465824a0c4c23288fb090e530ca47448791f6126c5304465824a119424b83132986122c47e4465892e0494010801f0ab615e4232859510161d4c47a89070c2a0cb471e4465892a1192235c831253507664f881d9121111964f781d9120d0f6e97d900e824b465c0924273930e06ba121c6751451080e5318c61065a186ca1741c594561aa49204157865a20920a5c4b90296288427d92c682972ac436e82111319049600f8021029604940ab81c50af6080c31f86bd19e21d42101c55d150e2a0435f83571082211c3f887ba82af0494010925e8297049418980210716052c9eb873b185e20bc04683950622157400f81570486080c53d90e1147d080e41382730406285a139c6bf08ca4adc50642438af209cc35f824309c909ce55394291589090e35f92b713b5055e373848715622ae436f902e82970c4c092801f0296055c6bd838b092229fc35f846514860cf48e284d11439055e2488a308297049401092c8824b007c0108273038a518c09289e91502158453d4125803e00841898273038a04944f58a69150e4bc441890cf2196229c51f833d075620bc1ad8c6109863c2a092c01f004209cc0ab81c50d1a518c0748243036212a42ba86bf07520d5c36d87ef1082210c09287f10fee130424e84f1029611ac2d34243895215d435f946301d20c4c1dc802102da007c4a389f1096a20dc29681e50fe61d4c0928787098245248d087de838b518c51989dd145628b41c281c482af090c0a88021062609cc00f8bbd07b611940ab833d21ed055e5228a43090a055a1edc9ef0d0a27c2139c3130042007c1c58273298620bc1ed89e51472299c2328a6887b72d4c5598b6d037e2dba139c273098a0c4c1c584ff067a47142828a7f14f60cb430b83db06ad141635f8505150a2864196861728de16ca282c6bf06ae1b6c4218753065a1c1227fc4ff147a29ec18c8bde89ff1afc27f90db147d13fe35f846514862be451b44e5a1b62b1a268c32d256d131600f8bbc898702f436c85231851121e5158a2d037e2882128c32d03f60942232c6bf06321c9a174c23d05d10c561ac93e685d30a5418a82e8880705544d5431386262fba1edc6db285d0f1623f8a6485c70b8c4f143bb8a2e2892189c02106260eec52e847f14e50c9600f83248777007c1dd8c3f14490eee00f8c3f064b11fc514431f8042279c0108ae28627076c55742eb90ca2a32164c83b14e50af6530847f14ed09de24889e484e7008433e423b8c36278a106ca2303b627720f1c56d0aae11043834195852a0c4c9d24021979e00820abc32514750086010864c82a723d461f88f881b312b4924402181b200840ab8153147e220410640d982ae09cc063802102a6036411d81e3271606545ed4273910200840a987e08043055c01088a7018d08365018b4314310086139815702a6007c5868c730ae6050c010820d15f50086106802116dd09ce0ab84c5064a031a0abc27302ae28fc4408a0314e6171450c427384e6055c0a980d9098a09dc0ca8a4b13f217145074277948a28e451a849127be290a139c15702a608ee13988810fc1065695e886302b20cf406789ab132a21820abc15302ae007c0ca8a69150e08ec2488a4f27be2a1211dc2eb143106566398a2d028608320abcc5b1082434c16c857502a6) (ReplayFast.packedGroup 6 0x4b448ff92cf0ae6147c15942c78cb237ac8da8cab26b50ace4fa8a0105230f7c501428796b625540eb8287156e1aec55e42878d7a470a077cd911ca603bc797420787ae2a3a0f9c1f3214a31fc82886f7216507ce35c880318fe429c37e905283cb449c42487571165078e25b82c7086e10ac83641e18d3e0d4a0efc001124a244c6b4894e83b7076c7f486fd2019076e37d86f91fcd076636886571629075656f9248839f19d48a541bf8db60ea44df416187060ef461085310d2d057e0008af682af00049aa41258002474a063c4a90a061ffa011c1d7187d008675394a0803f2edc000c4c50002078423f40018002122c5f780c70042055c00f8a29145a008c5d3401f824a076c00f4157818e00840ab80d7024a057c011852f1f61057e06b8c73075a1c4c2c687410522467c1ae8853050e182471f4157898a055c0ea82e282af1304010c0c7075a13142c6875f036600842bb801f047e49c495a8cf323ba1b0a010c02117c9031e2af84c502ae07540b0815f018e078a0afc15702be2864978883121960f620b0c4c502ae081c010857682af257c24881ce8043057c7954001898a000407481df02ae25d452a81d900420e241d783cb1e5620bc28386db0622291418288430ea61c2430d8a6282af00040ab84c50b1a05841ea93df0e5505860ab802102c2027639d809c82c345540004157a33a00020a8c9390925000600081511212008c543415180020544a61873b03ca049446f8021013b064404e4151800223e40118a4e81db2134410882321961e9c159873280032d4491194bd01da52f40008125037e007c1c591c5068a05440ab812482a3131400084b909ca2c9a076c151062e03b45428151062e03b407280c70002081c50c85b3108219dc0b08a3f0dce51dc5018d21255905860b0812481db031c0f980ed16e6344218bc1510002081c26284b908b211e42d988430ea612140ea89df062e131436e85190e1218540c144858002131424284b888f339c4262415188f205445be80ed03e6031c1d3832b060111e62628001040e0494268888708f213960ea867c88f300044ad895f138a11e2268c3ab071602bc332910b079621e4a6983d30482375c9a080fe899f0e3466b8159067610e4a8088b6898b122c324429d99c20a72261c637015e4502260c0ed12dd11fe8ae800112d611fc4b343e987121944938429d83660ec411f838922820ddc05880a9053a0fa48e3802689272cc433a8b28890b121423c44918abe0e0c35e8c5f0e31122e000915c890f19ec4f34479800225aa233c781108e4b0a22cc96103aa2772220c3450119101647f80c911e50f16301830a813b4fbc1b2809c87031b6ca3b431f80c6058a175d2c524050ba61c082e884ef0d6ca55425392b6258c447895e838f1034764806d038d08be50481fb146508564fc81fb14450836332876883e7008c07680c714ee057c07680c7004604940f98a8d14a628741c58c6710821e5c19782190d72442c6868a070c6e0e0412941f38aea0c9c1bd81e11c0e28720dfc0af0cca0e44888415781ae14ba076c02300022d3a011c157037e008c106812500020754076855f03c70494000858d29da27740f1820681db16340f994c329d9008e09281bf018e008c00f80d702ae00045868c730a5e041c076853b0a8e330c510884316be1b843d6875300060c8c9c48229289506fe0ab815f037d080e19792b683e707544f841bf845e055c0df812503e608545f48a6f040627c2117c157037e0a94284812503e6085450f86db27660e9c7218843108a1fdc3cf88dd14f21de4237846d23f628220f9c1bf187e2fba0dfc157024a07540df81f3298627c45b9820381ae14bc52241f382ae07840928001080a035c5b9852f146906fe0ab81d5054a04942ba81bf29861de44f88a1f14122dcc11e8a4514f214bc33d927a837f055c0f08bee82af000432481250002055c0df94c30f5e073c4b081e3845e076e05782be839f081c4b041bf80021634a7681250002031c06b810512c202bc00f4157837e141c36d8156837f06fc09294c3000225d20dfc001189e25920a5c0d30a3a018c0834125800207ca06ec855090e2ab2015c33b0b8d00060108001009600ac01080010096122c1e2404b8cba21a418f8b49015e008c8bc81cf020a042422092ba8057296423c8a5680471974434831f015e2eb2000c0210002531c44a8a4300462a342c68741011a229c19f8a308047008400094c7005615ec0118a4301ba287402594291461012e88c833f00960d8c0df8c5d14fd037611f88791331008e06e802100022e4c057910b0cca534c01182c512f903760a580208057008400094c7005627bc521812512fe15e4a148a1c80570084000802b01ba008400082a51726008e38680af221615c4332845929a621e4a5880e512fa0f1c12083d31bae008c31280ff001e002c9b0846701ce151c9b381e3232e1a3a06ed4c7047e358443c82768057531c09289dd13be4cdc01585b30cee262a000d22301ba225400089ef03b60baa000c1db112a00844bf8a1d000216343a38a7701ca18820edc895040626620a5c23f10f22e4a06ec14b000203741cd8977146200844cc838d015e19946589111005624dc0258a770a0e49b20a5c14b000212143fd8a788297000406e849100424e0c2bd8485145232c453884931131)))) (q (q (ReplayFast.packedGroup 6 0xd9c4ec82bb075a4f5c1e7833914110d9e2af873f140653741d78caf02860f3c50489f5070618aa101ca031402080c4ae42bb857625744fd83671412530c4fe847713fd0d9e2af8339067e482a19cca010ac627d42b08a028577157c39f816d067228242c382ba867327cc50094c313fa161c1d281b113fe13b450142bb9402257438986bb252e27dc3f389f5027619c44e042038952157c39f8515057627dc3f389f50d7e006c1018a0927ae27ca170c4750d0a0712167c1fb038901be76587b71d9a24b403741fda65207f2161c50f109902c62d692da80ff4594217400580fe06d41af81b3075a02c498d80d508e600141e580410b86002407a87ab06720bec16640f597fe3114601817118ad02c61af83ad0796014431b807f06e206d41af83ad01ea4744a5882630162175c1b3864700d201ac16682c300a218dc0d982cf25020b84353873f19ea3562170ccc51ab201440d98bff0d2a23aa167c0510c6e15542a1845e81eb06dc0d980df00fe014431b835f293e0b3c636875101ea014431b91f9122d0b3e0d98cf518e10b36486869700160d9a03fc72b067a0dc40d983ad00fe0a24907806b247a336c3018367000a4d3c02282e103060b3a03fc07f059a18940478cc4859b06cc39583ad06be0f4419e87cd1d1631c40c1833f0d3a0b84166874880ff31c40d9807f03050b8666081a3080d01fe395835f0ea2189419e81b5036e0b84035923d004e00141b3934f008a01fc8d442e18e560d7c3a88625067a0cfc39781a30fb61d2465f806d05c2455a3a8c73f233d1d263ed89a9080d1cbe2a585430b390b3603082cc8e570eb41af83ca8d2f24346489307181114c68ea869703a614c2393cf2d1ca206ec76f47218dce368238dc38926e11c66199816088730a5c916843902b221b238ac2c506911c462ef85e50d4d1c3ea2892028e0f145c10886668c87065c32146339eae4214467906c8c5f0dfc97c421f8102087a258c70d071e335c1d98589036615ac2df85b70c5e18cc371949d276a155c40984b10cc6005c10f400180024ff2008c0010021002600080088df3000446846f58002246217fc00105fd023e000808e8ddf00049f046d780022fe2363c00128711b0e0008b18817f000405f43cd80020f32360c001236d1ad60008ba48d53000449a469980022aaa34bc00112791a3e0008bdc8cff00045fb467d80022d5a33cc0011735199e0008b8a8cbf00045d5465380022ba2328c0011745193e0008bba8c9b000458b464980022bb231ec001150518860008bbe83d300040f4460f800227b22e3c00115b917160008ac88b83000455d45bd80022b522ddc001176116ce0008afc8b4f00045b84595800224ba2c8c0011349163e0008b788b1b00045bd457b80022dfa2bcc00112e115de0008a9a8aeb0004587456d80022c222afc001140915760008a5e8ab700045354559800229f22a8c0011209153e0008a748a6b00045d04531800223a2296c00112ad14a60008b3a8a4300045a5451980022d0228bc001165d14460008ae08a1300045bb450780022bc227fc001166907562b3851f04d2075227dc1330d96137a27ac4f509f613fc1148ee309d240fa116c233045a3dba282cfdf1f56089482844ff9f8e13a476944fba08e08a47e444f59f121fa47c344e5998e08d460544d1891a120453244c594a6074c4f744b7898a23ec25b88fc898b130452b848314c91306247847d14b112e604880fd27ed12de247847711fd124e006800b0626039a248c77f0fee3102245c70f0e2201ca242c359129911fe0008a4088f30004545447580022a2222cc001143510f60008a1b14822a2c3298a2e87bf000479b8d5b1d5606b40bc800883cb03140b0c00114a104be4d78c6681930ec42918102818b00041eb8a8307ae04bc9428f9f019228b451f80c5143104be1eb80c9145a0584194839d03ca147c53d8a5d07be2a1463b812e87bf29748ff8739058e29cc23b8a6883cb4b3c53981e51509058606483d7145a0ca41ce8a8713d61af41ef8a19087a058451f443d865210f460f8a7a887b100c0818a690c7e321a1efc9c514e50f66201810287af03241ce92c310921d5c35b4317897a16ec79842b394fe26e452140c98566032418b8c4f150e313c1eb8f0710610f5e0008a830d1a4a644258a7a862f000451782b3019228b43468a331a3a212c51540c9856603240e2800115060e74961884121a60004502800115162a2489d877924cd07160008a2e81930acc18b8a31145a0e7436d857f25862104422884721a61d543c083d7146627d44ee837f0ef206c40e28a270a3e159c6cd85650a8a1c6451486b9087a137c3dc813102560324505931b12a2020408340c98afe1cc433d80c908e90f5e2c48d9b14663474515431785660c5c5018329073a1b6c2bf8a090d7a26fc28589fa862f0c5c1eb877914d229cc23b8a5c87af1de41eb839d2586210c3a98c3f0db60ca40c1850b26d50f5e194928512fe0f5c1ec91cf0ab2286451f8535150d0f6619484fd0a3e29ec5398a3f150e1aec9e743d786520e742bf92c307be210486983d70ab2159c89d8a8087af15fc36d91cf09fa147c4df8b650d7a2fb423b8be2862f2a142bf83df109629fa159c2b3062e28c4514848114490c5e1bd8329189e2a146858a72860b44dc3e042e383e20422159c0010022) (ReplayFast.packedGroup 6 0x3c4429c82a9092a006a119cfeb1ef608cc80c42ff9e220ec48e2835b060e0a141c4838b05fe1d6418486250a721b0c3b183e085ff47141d8835b060e0a14346869d05fd1d8e3b18fea85ff0ec418481070ec6041401c80e91fd2391c8c082ff11363f923b1c33723020664004475f87624b6213fc27f24dd1d6634d866c891f123c2ae409b8aa2026c2ad474f8e9e1074209907a8e9f41a421490968e93026c00d434f94220d3c53045298b7614a496986788e8f1a340af472f802211e2395c697083a36fa34bc68f0866106c6da468f886e10d44d8462b898a12f423d84b18962279225ec9e703a6292a0dec4bd037905e67ac8d6702f23ada0c4c62b031235540bb8dc2831305cc0c48ec7044e08d476a8ef90bbe1d720c5c18b0c5703740e98150831718ac0c581751df518ae82481771dc9044e3b3811300be51ea204c4df0812235229ec53d15bd185697a8cd88baf0d242b1c38d2391158616a8297068d150e7ea8fdb09de3b5229fd209221513b627384e91e0510be7e782290a0907ae217842903d505c675a8d6502e23a0225acd410852351a258c1d31491129e560814515b512761578a3088cf383c226903888cb18940478f608883158c624442f885e10ac2098db4885f36a420f9062880f221495943d7a5ea0fdc3c78d0c877f14fc3bb4367818a2d6a159c53f103d0a9e3a5808f1ec211d415381828293294c54283bf02920d9c1dc82b308ea15ac28f83d709f615146cd43bf829225ca1b3ca7f14c20e742bf8367073f140c2548bd486cf0ffc53b42b3951a11d44b9833307720314159833b06ce347453f43678266147c0d78a6114ee37dc285903c85670ee442582b2829305241b389ee829311d40a483b311220efc0a1839d0a1e4b0c3fc8c408293290c1ce81490db64b0c4218a610fee0e7c53b43bf94ee0ffc530439b873a33aa15dc32f02450a46148820285271d0449042918902153a011c68d00460a4c0088741285a0234668808f05210a4e01181e500461a34008874705ae0a4a153c481091a1a3a149c08f0dce0a460928625216909269618bb48407008c2ae41ef8c4a1d2c81040238d1a3e7c07280230cee1a340f741678db63af2090c9210881031e022810880473e7c50a84811421006e0a0855f0036008c4ec8589024227e46828a0929ba050c063895d054e280c091c57f0db6143c3a74121818e25740a0839d06f60c9c0908a07077a1f04865912713fd04861ce801b0282157c01189d90b122f4c9668a0913fa159489d883121961272063ca030282008c4ec855f250a27dc14a82a7274a050ca6e8c4f13f1006e0a0802313b2157c00d8a01018e257494289f7140604848dd8c5a818f050400d80c71401006e2af801b09fa050401189d90b12366c501895d13f615fc5b982a70db627dc1d981cb02861d3c504873d0e7227e4503839d0c2a342200dc4fd0282157c01189d90036281c09184af12ba280c4fd82a70c2a059c684839d13f1048e500801b140e0504501857f04062574063c123140615fc0a0802313b2157c14880c713f232bc50442038282008c4ec855f250a27dc4fd83190d7e4a2a00dc4fd0282008c4ec855f0036257494284af13ee280450182030dc215fc3f689f88037157c01189d90b1247fc2d0856714020504152801b1405059e01189d90abe53740a18141140632bc153857f0db61d3c504414182ce050450489ff13f2157c01189d90b1209244788f9f13e6319c420884321a61fdc3f18a0110e225744fd8a030db60e7c0a1814903960ecc4fb4249857627fa0a0c9ff0282157c01189d90e72281c1248f9f091223c2124c9f30282059c4fc839d13ea157c01189d90b121c341c78739140e0d3c4fb83b319ae12c412490d4828327fc1cd8a090abe008c4ec814111e23e7c4f9816713f21624633884121a61f8c149439b804627642af8589067315ac2d0414182ce27e44fa855f004627642c489ff0b0605040ee895d250a12bc4fb8a01063a1b7498588411086434c3a987e3141215ac1c787290b3e1ae495f414193fe160c0b389f9073a008c4ec855f028228246998d2513ee4a144ae8335077e1f04865930f140505064ff8489140e27d40a0847d13f90a4e50085670b41059e4fa81671e2227da0b3c55f004627644fa8a030db615fc64794dd00d2050c1d783a318b6210c3d687f70ea64c74500856702ce44644ae416785b20e1c0b68465118222740b384a705261ae409682d51282138a153c02313b2157c197831912ba4a144fb402394060ea496188470f02008c478833913f20a9c503848913fd0ce6011840711e1008e011833912ba157c1cd8a07054e1ce44fc8a091a6610bc50085670a3e03140998d9b140615144ff84df0d72345c4fd850b096910be2af80230736281c39c8a09054e27e468e8a02879f03f41394023879e27e419c895d085e27d450183d7004623c2217c3cf13f20ce44ae855f1406168c28f8a01085e27dc3c587f710861dea217c55f13f6168c19d82970666186c82a842f1b4606640cf89d3262e0d642f88308885f107c2159045245240ea203cd0313fd0f3e1538a07073727ec24089fe86cf0e6c2339446854f06e4153836712b90a9e2af82030e7e0a9a1b3c9d90673280c0a389ff13f61b6c1ab87f9073d0aee24189fa8037282400d89f48407157c39f8a010406)) (q (ReplayFast.packedGroup 6 0x1b1409a807287b3059437392dd09aa0a22184c20702463e7c164816500820dac13f81070212095418481eb09aa011496e931a86131cfc31243079e9e107c6b342f19a96107c7574207859209fc39f8f9f0246081c12a82e70c4a090a173c1650261081e29e856702463e7c164827f075a01041ae83cb048a091c39f8b951f7205941a2804700be4c6c013905b0c0e019431291130cd2081c0c191a6840f1b9c250861b1a76106c7eb909721223bcc173820685930eb4020835d079609141b5827f0e7e3e7c091851f0a7a0b2404086428593095431280ff04871a5c347872b1b6503fe373818304850106020856704fe1cfc1d68b95024603fc99b851f0a7a137c26e85b90bd21b44895920e81ff01041d68f9f0246059407f805f05e103fe0918f9f02ca03fc00483ad04fe1cfc37382c9021204144da931b007e189418442c982463e7c0b280ff075a09fc39f94a9239626d407e931b008a189418340ff824609fc37380410e7e0eb45ca8f9f01fe4cdc362816500be0b2405685c32636191408342c98ace042432282c9077611844a180b10bd903fe1ec80410ace09fc39f83ad172a147c081853d09be06d401b80ff07e21b4466c940922560f241e7828c87b3010413f873f075a2e541ec8a9d0c8a0b242e183bb0ba6250a1ecc1231f3e059402083ad05e34b741ad91b081ff174c9248ca70b2e0bc2020c04101fe02641d68645007609a404440ff8082042413f80ff020e00dc06a85c3075a3f041e484d5013209a44da801302463e7c941830783d604c6183818310ad03fe020810701aa04242e18115025a0eb42b3827f0e7e2e5409192cd0a923f041e480ff23d2174c26d40ff8dce46d426c862503e501061d680410262035432280fe826301041d681230262490c084430985120c1e0c184a31d5104c609581312636472a020c3ad02460104a5480b901a2472a17dc8a1003509fe04683ad0242168c0d1810712424ad424d812304fe458430188e484ff0eb4490827e859300fc4de42a9894e2b045cc412182460eb4090428987021d3a121c3811e61073e0b98d48827716c4a724123875a0bec091920b24e2073c1218b9502763c4424d829f05121af4546429f8b72487a144cc33003508be35e86bf17f5048e117833d06220bec0e78f9f1e220b24091422f85f6073c1d68b9505922a320e7c24305f60eb45ca813b1e221a34144822f05fa484c24f849b1412073c53c422f85f60a2412183ad172a3c44938822f0fa10a2609d829f071208fc938875f05fa172c144429f84860cb417d813b0db23e7c121829f18c24474154429f8d7a210c3a992b085130eb4144829f24b9090e78883ad05f62e545198f1105f63e7c4ee83071462185c1849271003618ec12188b486133c441838a310c2e04ec36c82fb1f3e277463088430ea60c4419e870912c2146c512430785f6482c164c33d02760bf417d8f11075a2dd439f82c90936181491b87b085f73c440e281770c1e1cbc17d813b0db2318442187530d7a1c1438184330ab905de183813b075a05dc9e88c7322c6343a183c307031e1cba183c72f1e220b8400d42fb862249c4397813b0db23c4417d8881065a17042d98c611082434c6b693210b1e0f642d342fb9e2208ce19683370b2104ee1198011027611e2119c3ad172a04ec1198a8d075a2e5409d8f1116ea126c1178a870db63e02119c23302760eb45ca8f9f067a0c4430b82fb13e20ea46848a8685f70eb45ca89c30902273a17bd0190d22406a164c3ad0ea21cfc351835d0d4a176c144933d0c450ad62b5801082ef035c0bb864b0a5e4dd213fc8671d9a0ad20c7c713280105de1d880d70a3a0bec687413b84660cf41888f1102763e7c13f873f024605dc0c782f7059248fc7c289e885ef210442190d30ea60bdc00d83070d7a264c94c91a50986299a183ca2b0c2e145435d870a85ef231c6b68a2a85930ea48938a2914e20e0c7c2418f9f3e25b466e895b248220c486c896a82ef3c441198311067a04ec7cf827f0e7e048c18386bd02ee20e44ad8617031d05de09d8f1104660c4419e8f9f04fe1cfc09183c907621af418489eb0c2e1a1400d823f0ebe172c1f0870b09fa0dd42a482c9121e0bdc42380bd230a1e040bb8b3687c33e7c4f5882121960b22184c50f0d7a185c3428f9b0036208c11f90d3234a18dc58a93870db642ca091ca3113de25cc542814702450c1e51889dd12c228b41d4830084ff04ec7cf8233067a0c44788827f13ba25841d48a2d1a12186c512427f9e2204ec95a849b0b460ec41e8835d0ebe3e7c13f42ff8b9e022213fc27f00350a162dc920284ff1af438981fb1e363ecc2dc867122ae134c0c19203251104ee119827f028631cc19e860f0af2051c31e4001827619c40008e8284ff08cc19e83111e2215e40e281230c7908ce78883b1046602348e2927106b60d741c5830910a645f40a180bd00360a1413f860f166e1e0442383570c7909fe39f82ff0d0a277413f8a2885ff27bc59b8781108e0d5c542428588f228cc39f828515190aa63428a94850b0a1433a832d1fd90a163588b1284ff111c41d4233811a09fc3af83b1238a0d6c1838309050a08cc08381050072172404442339e220ec48e2835b060e0a141c4853907161d6417f873f0552448c11942a9a38a0d6c1c5838907620c1c14282ff0e7e) (q (ReplayFast.packedGroup 6 0x15740d689e329ba050c15d8a5c835b29740dc8183035a4d8c51b41ad8372060c52e81d9148e1c4c2ae83a906ae2fa436d8841108e432c4b390d30f020cf49dd8f31028607fc52d851f035a06a42078133144a0a7c35e8f5b09d23d420ffca5d0db63cc409d8713096621bc2359241229e047c51283791939076652e81d90db61e920ecc3b903b2014c2ae81830b1243a451b871321f20c740fcc3b900a615740c1858921d23ae451b41d98e2643e42ae839d03b2259c0fc81831f3e29645088c6710921d5c19883bc83f329740ec89670e2643e40f0c57f0db60cd41cd41d98aba076451b928513c6161c0c1871321f2297436d83330735076638990f9111229720c8c1d311dd04f63738b911e6104d61ce898882631bac67440d582d243ac004402d81d2157c0168cf480b3531c01686f880670e249c384a50bb604d2016c389105e00cc016847f0aa2016413582111cf61b9c0928fc280b30ebc1c4805922d63cac37386df018703ec6c940598a32120c27f403380b2183c0168033038a0cb40c8838908ea1cec417847908fe049463085870d7a0e0c42094290f4e116409e940a80b300b4027c7470aa100ce01693370aa2531c2ea845908fe030c13a854e805b531c016833f266e00cc040821b0dce049423f8c3708b100ce00881910e8200b419f93370baa013c019945e809f00b488c83650712531c34680430baa4cdc19f81910d3e12141318107014a17bc0d28133059611fc1908fef0d761562016d4c700220e2401691c5009e1a343bc804324ce10f2027c0110e820642019c109020e029499f402d802206443a0803703220f1c0fc823f0712035402c82610156531c13186571ed2457c00891e103b21a6c89786410c6e014432381e112fe1a34021877924ce0c44074816d1f820ddc08b81a709fa081c2c3821d006600b469e8d911b0e35bc157846d0a1100b611a8f0d1eea3e0475f8e85086e00b462840339dba407c6c58e8f1ef2400c019841f009d035611f94c70261016602c81f903220f1ca6380d52556016411f838922fa483c00285ad06ee07fc10540d583f208fc4bf94c70d1a010c3bc926703220f1c188838915ae127c16680d50ce60ddc17181171f82069c27e82070b0e08761d487351082434c89d81c4840f14442e085c50b061af488b41f9a98e1a34021877924ce004421e41918712467c22c83891d8a11fc046833f27e2071482e860e82d720bc67a4165845e28c20abc16d29da05841988f20827f0eb4452409d82c211fc2a7837f1f69026e23f821108b1010e0b2857908f205ac23a8157013602740214137838a0dec0b0404388ea05ac23c815703221bbc074809b0cb6010c13285f9040e26a410e83411fd63f8c228852880871bbc32d83911966501c021813704c6086c12093f7068233ea021c6ef0cb626a402182571bae082c3c185b10b5a04fc37283411d1a3fc47f18fef097e07e2103c3411bf5026e0c880e9040e02dc04d801b19ca24b476692351bf1081e24785a68323064405f80e908fe22ec103865b0dba091411f932b12f1091622c8211271a153a103c47f01d202dc04d8f2b0dc21b9c704415788ea05ac23c8207038a11fc0ab80e9044309c479542078cb215c4a6187c9293a11fc38c86b90ab20e8c36e80e90a9e160c4df85031e5507e636e865082af530c0b040c382ae1a640618510813703a404d413d847e0eb41c481f904c645bc38d813d280e32cc8e891cb097213941bb8abf1191077e1ac828c82d705ac23c416588f205ac0b2816102da0f5405f81df0cfa1a1c28441df82da0f5405f83270b15026e3a4809b0ae905960b28478830b02fc2a8416588ea05949ef860e82d700442a8416582da11d40dc81650e5e05ac67a81850b0e077c35485950dea30e20efd3d7030a530c0ef8bd90dba0a8c6b4850883bf19e423e8534830b4f5c0dc80bf0dea077a0b5c65f0e5e14b40e880bf02d505960b2801114aa074c96b865e82d72f642bd4165830a0594333816d037214c435480bf0cfa0c9c5b04165837205b40b2816b0a62061433386a90d8202fc33e885d0f82433c6818534830b05b40dc853125ad05ae008874502cb11d439d847882730ee4062411b86d64ba2039c23f02460eb401b8073266e046c098c1652741046e13f803700e64cdc1d68123047e1cfc5779271071201047cf8107000a03541bb811b026204e40d3811702d504e67e086351c820982098c0d1047e165c2cc81090aae02bc3188593088501ce1d68123047e09fc39f8aef24e201045ca834526960c4c15f8139263602bc32393a11c36002493280f519e5010609183ad008208fc938803700e6147c1a2934b06264c6c340407384fe010411f873f075a04c40c2827f00e600dc0209271047e0e2439f8123075a0d14312934b057e07c4057864518c6108a0c2c27f0e7e01cc0208625266e00dc6cd82430a9608840b2c08301fa061209ac75d093d01ce1d6827f0e7e010411f8073172a0e2499b812315de147c2b38f9f006e060c638837706d24f6c35780d101aa2682039c12300e504c64da860680e73e7c17340419f3e048c164816502620c246fb827f0e7e0eb4020835d0796081c18486250b2e048c16486e7048a0dcc1b88073020a416c01c8ce7051644a4144883d08a901ce312828104fa1b9c123836b1f3e18441ec931b068a) (ReplayFast.packedGroup 6 0x3a2c3524179836605a68e6819111f1058e03182fe82b70e04853415180c64eac8eb816282834c6c145412d835e05a4004406d801e005c0444013802601b42688052822f07c41b7406d80da004e0098011195a14fc1064115812e0412036c01125a229b400892d100a611dc53b4013802601b400892d1048d01b6036810681a70504029406d80da004400992d104aa02aa036c013041a004496882b50e1a01b428f8bc303d64bb430e85b701a601a41368589019e070c0848443220607c2069c01100da014c009820d0a3e002496880d3195e021408a84d70d6605bc0bd8c7481a70ad400981eb25da004403692d10c3a16dc106870d01a6172c08b8589019e072c084844306c607c426592dc822f014c28f81170011034e009801100da4b44029820d0a3e0024069811781aa0456072830705e202d606e8147167d02860e3805280db01b4052810880db0284073806d016903563158008816b004c00892d1015718940f540a18026083400892d1056a0e4438681b3195e162406780d3021216840f880ab118602d406a83630386045c396825f0142045416a812b068603140118a528257069400488d71791045e15a83910e1a1c7c13185eb022e155c35681150daa0b140d2800902ee2f2208bc54d088604741658e3281ab06cc0088859022e224205ac365240e440a009c01304ae134c06a4013816a044c00981068227004439e808c8027004c06ac109056a0e4405783fc8027004415a91cf0256124c09593b5002202d40968cb10d960ad48e792d107221c34084863700a200240528c0504b60354a4c801302262bfca2d931b02ee03940c583de8257004405a812d056a473c9688391135204ac08480af001205a4981817f0c560f7a095c0ab025504b61398108816b02d4084412ba2de015a05ac2b502b6442c1c883fd0156095c0088085020e14f420480b526360af4095812d068502d6083815b0722095c88580ab056a004429e840900261cb4330825b04be0ff405291cf0c6e014404292d101ce01b409f8179026603140a880e5062244b405a417980224b44072811f0622002415b8859076e0be40c4817902a22cfc0de80dc84af0ad41c8872d0c6e0144394910b0022165c08480a507fa131c050415b856a0e440ad84d325e60ff4084415b856a0e4408480af07fa1d9c365825704ea069c0ad834084eb0d2412bc0110e7a168a0f1c1e300a5091e029862503c509162468052838f1c740e34243895a138a07fc05301fe45b435942418d263fb20acc01102b108d60298b871e8d08ce2f291ae842f0ffc02940018dae0002109c65d0539071e6ae841f1e75048639f8120832b1b6c48140db80a60ed406d81950ad230b40e3834683f32e3400d41c78b124d9c8e7419584aa1a340218713032a04943738216832b035c06d8195024a33441098f2a832b1b9c79581250329036e06b8255046a15a42c480db239e0ed40e5819901ae3cac2f982550db6364c20f90088187030c79840db81b605dc70893990465036e12a80d7038e090406d8087007e3f942098fe2838f09040e380db22da035c79586e70db6260a0e3c3b5038e07e45504241876a470406b82411e56095434680430e260494373874521420ffc2a7424184aa035c64782359e56049437382138a9e0ffc80441958a9e149c64a4177866e0ccc4d341419d4a365c20f903080fb01f4029413f8486014a09ac71107f5035e06b8107027e3e7c09a8177042631ca09fcf9f026a05dc1da83cb06ba04fa09ac0d707c6035c6398135198608d209acf9f052211d406b852f032a20741528011048211e42ad863d026a0502120cf9f02c106567cf81c51f3e004423c82411f3e035c0ca852f001231cc0a182bb0c7909067cf81e4832b3e7c6398143038a058423f81950c7908d60838c7300c61b24044422f8b5646440f541ff838a30fc0b041eb83d6014a0acc55102b21c4c3a3804282b3046c2a880bf1e22303a08dc38f0e1a07fc117833b0766335c95e8159012a516c08d80e0845f1c4c027804283ff154405f94ef005a0cfc0ff8ca50a9d08761f38052840f13e429984f6840715fc36d850f137d06fe2c081be83ff4e6422c41f9886e107c81f41d988b2153c6a7801a8373146c02941ad898e32f2076c32f0a1e1b6c2bf80ec83071b6c795413d952623ba07fc4b5085610dc74b405380a6278c2ae81ad14c603fc39c8a61027a4a9c3e0413d80a615740d68a6301fe060c39e83c3148d03fe02989e3030615740d68a63027a291c07f90b112ce2fa452e40ff80a603fa09ec053030607640dc813c83b3014c0c18a25187e29720dcc05303060ccc79c89e3035a298c400833b14b6259c12e8a5c80a715740299285146e06b4531856b03b2297436f85890b3e13f40dc8caf148e0c741cb813d0afe07e44df8379288107662ae81ad14c632bc5238053250a28dc18e83970b121ce41a783b514ba072c75c8143069a4e92029c55d035a298c0dc8caf148e259c02981d90e72298461e87c121964f5452c41d98aba16240d6833914c506e60d68a630aba080c6c18a60835b076452381ad13c60ebc2ae81b9144a07fc52e8207070e0f44788873f146e29841d18300840f0e1c89941ff835a278c0ec8a47037228942ea896683730764523855d035a278ca6e814314ba06e44b392850d0628da0dcc1d9148e))))) (q (q (q (ReplayFast.packedGroup 6 0x313452a42c192021aec48441f59e56168c14387390c4a0c4c0fa42218c4a063411d8632828303ac00f81970346067404181410272088429e8df704920d9c3fa8671054f0a9c17c82e720e10a9e845827320cd09262b385d884430ad4009862503de24b46fb821b036604ec90983f9044209240fd8b59048a28c2124cb0b160a19d410b909284433e9c7ce82f11f2d086e496862516ba2f0489c8b0683df185c0a441418346065c00f8df704360cec040808301d6023c0ce85a30a7a51740f787f5054e08848bd86250d3e092402a81411bee1b9c00d82b901fa0e043938fc31dc240243b78e5485730f6c17c8b8c854f14f40f787f50b4637dc93f8220837f0c4c0df424983e246cc87842218dce0e0411042398dce2d1c110c20d11a5086e00f81a30a7a0cec04180eb011e007c0cb81a3033a168c0f7818d1bee1b9c10d8625047606cc74390a6843707bc0c687f51bee1b9c10d917b24fe1a7c110889313c9088607e828b28a61e44554421b831a1fd40fac63305fe0cc483041ef8ace51b20c6c313069e2b9a075c08f003e065c0d1819d0ad203ac0418081259a15142d18df7031a278409c833b28ba07bc37387d70b86026493082111a461a6c34f86c503e9063600f81a3259a152c2a485450102020c2b48197033a086c15a804b03ca1f5c2e1809924c208441d4863709be041435c809504420cec062818d14aa1c5c41890cb04920d5c6338b2c84430d041db82b905820dda10dc01f034602040418197033a07ba108c6151cdd07be966854523fa04dc2e181e5a8ba0b741a041378b464b342a285691cde336438f84df25e903ae07581370346007c0cb831103ca07bc0eb8a530912292a0f7c3110346065c00f813701d6079447f890719b218dc33a879883cb3cac2cd8df703ca03e448488af11f107967008de109d237fa075c08f034644240f289e7026e3cac6fb8217062638540758e5c83cb023c4774137811e04dc4778f2b034604dc47f8039032e37dc189821703ca06ec77841e5956a37dc18982171cb904de0d1801f032e06740f2833b026e14f4a2e8f2b0dce21ec36d80f31cd107960d1801f0682065c0ce853d05ba21ec09b80f31c9904de1898f2a823708a42a141179fee400c178900c82073fd41838ff281b310fc830408f833a068c0cb801f00bf017c9598ab5033a068c0cb801f00be16240e583b5227a4aca02fc58903960d8c9598083110a14f408e401f803e0cf402f8f2b0676058409b8311288901de2bf86db0735017e00f833b067a079200fc1a302361544008801f067e017c33886d720260d3c189867e80bf046c2a8801f067e016404181a3033a017c270808f1bee01dc46d8819249212b4614888502061be409280d90626153c10b908c81b31ad4326858d0c920ba4290408f833a068c27080810106086c8ad922f075a16b44e583f901b21f5a03bc92d059e34ea02fc01f00b20cfc496811b0aa200442dc922f050a068c69d86e90102455c0cb82cb036618f200fc3410236154400f80110102020c0cb81a3033a0e3403b811700be3db46fb878f011d01de0d1819702361544008807700be38bc6fb808f8e8a1b9c09290a1215a0bc48414077841a046c2a88011003e01dc02581ee80ef046c2a880810022007c3eb81f102c20e740d19457020a033c03b8625054d01de34682110085007e08d855100ee035c008819706220d0400f839d011e15dc283837d08820ef432987c300be434c3eb93210132171a047c11b0aa2083403b8341003e08e400881970346023c11082cf862618f2110cf6b22f60a2c34e9016811f023c1104239832e0e7400880832636017c23c82118882156200fc3410236154403b80d70022020c0cb81a314aa199c2b685bd041a084400f80bd2636017c310918f0c9d007e33380d70b7a0e84145801f0ce6161439a884121a635b4990864f0b76017c61442218c4a1d2c735846503763c12108d26322f648f40d9862080ef046c2a8831100ee348c10886670ada145c383820d04721e4c3cd832525de02f433980110e8a16a2108c11b0aa20c4403b845908fe0044108839d272a1d2c346804306fe0ef43e38795041a08e208dc22101d2046c0b04221867e016449680e904423c34167803923ea2052167c059125a03e46f74221867e0b3c02c801a823711fc1cb822107720c440e2811b013a11e2029c61900a50e46216805280f701ec02943738906014a1b7c48100a50da623b8052869f144c02943438932014a19cc42b00a50cc62148052865f10d402943178a1a014a189c50b00a50c262808052860f10840294301883e014a17fc41d00a50be620d805285ef105c02942f1882a014a173c41300a50b8e2008052859b10dc02942cb8866014a106c61b00a506ce10681b2848309047f442c9873a0e7a162c3b3099d00b601688ba857b15bc27d417982da05e215bc0fd12210ad696780108237004408d42a38bbe46ba14ecd8300210a460b6930c851b0ec42f34289833231e2140c48b0b6909f66fb94bf03c509d6036912084e7109c029425782be154212ac551030a44642d242478f2213a42738ee0841b13b477c84ef214d071e18b8be08387002428f917e837b3b643c884eb201106ce779908509d6425a0c8c80523124dec26686cd07f23ee4875418b891e156a0c4c2f70d261a54811417f83d6) (ReplayFast.packedGroup 6 0xeb4389800100f20a4a027c0010087010c23c8011009d00ce019801b24e20c4402c8579000211fc0378125074601e430782532602161c42188470f5a1e0417781c1041e392203cc0d701b60ef2037c033031e006a019c713075a00cc23a88c705260712019c0330c1e035c2a8818b0002036a019c3ad000211fc0d880330af244640e2829506321af489d91a50a564c043de8841049a4d62019c00108fe0c8c0929301005b210c3a981b903390006000801100f20e2c0b5800100f222e4008855108ea185c0ac81c50c1e4e7422c8f290066006c76683b6800301e423c8001005a11640918256805b00b4074807900de061c0c281c508f2000423a86bd1e5e4df49b9402d805a057c00d807908f200040ab415f80f211e4000847502be156c23d854e82bf00b41c4807900de11e400084750d7a15440af81b91f35057e41190d30d7a02bc13591a5160618dc31c8267015e156a0abc23d08ea11e431d860f074a1b1c2a0879d1a9a153a037c57908f201e4000847500b2006c31d806f07560954170406f80b2006c19e81231c6a01bc1db81c480f301e4008812308f23c4422c863d038a0cb435e8313256d01e62a88f11038a01e42bc805921d2006c29d854703f60ab42a9818a80f3153c2a8807902ae122423a41578aa2530c0c5407988f215440af83bd0c7a3c440e286bd07060cac03c82c304061164411835104261e5c3d390d30562006c128824f0e2d03b635e83830c7a0aec0b780ec80f31af410c402d9e220712000c001005a006c7888390805b000409184591e2207143bc92672276055c41840018c1e0eac2a88255038a00041258059005a15e403c823708b221d42a7423787120eac1e58059230a08fc85d828d05fa0bcc933844918060fa2000c713075609540e286bd077a006c1d58255038a15440fd8237055a0cf478785a5000215e21c8c1c50496126c1db425388fe051430741218012045ca618975022e048479586db0af21cfc12987e70dce40ba129c009022e530c0908f2b0db615e439f89610d7a40b414f902e82430e444b589c9022e15e44b7800905ee0484a6186db04a6267c4c7823d1cf1094e36d873f0b4613f4905831102420ea40048e11137e1af44b087e704a50e4600481170af238444ad42f78cba1cfc057935b170108de1568ecd125a3e3c86b8d91046e407208bc96b06de25ca081c11702060bdc1c8900087870d6491c43bd831615421dbc1fb05590ebe62781c48743010c23f837f11110e7e15d8a2281bf024407080db01bd0e6e1cd82cb05f2397a1cdce5d05fe39921c2d45103e50dee89483fa85db049417691db2601075e52981d713dd0dde6d782e71b750d5e1738db8847308e4524432593ce075c525426f881e09ba178c325060e0bc483d4325a14e0bdc8394309811e069a174c2f9065e361a156c01f1eee0ab41978d6e855b007c7bb82ad05f23dd2156c30d003e3ddc300860b1ef21bcc7c0426fa41a0c2a00fc26f003e3de41668d6e84df007c7bc833105fe3dcc7ba9209081e1bb47bf401f85d23dd41848d6f003e0b9c7b982a3007e147c5908002803f0c246b782e91eea0b9c7b982ad0c4a007c13742ad861235bc1748f7505ce3dcc9048f7f243a3a147b882d3055a163410b850884df0c246b792331eca00fc1748f75244e02242fe80611efa0a2c718883f04de1462184c2e906023dd2174d2471ade0ce49148f7285bb002c1fd42cf9bee2f0c08341979e8e0cc417381971ec108e64f281d711f9088628f820d162200220a6c585061212a40a6821709e64d420fac47108da124459b41e59da23b7c1378e26838f19ec3c641bf928200bc602914c833b08343844197a97e3d520c6c3850035056e1de87c102af25642a7413d82ae15e2047c20d011e068c6688df7003e18940cb833d0366056c54282f906de059c84b40d985f2400a00fc08f003e068c68d408f811e00fc09e808700ce017c06c801f032e068c0ce8f2b038e06fc966854503ea0b3a09ec08f00be036400f81970346067404085a30a7a046c0f285c31bee336434f80c19e523c9c1838f24811f023c02f80c101b2007c0d1819d16c604f415a8df7031a1c3c110413d833a068c00f80d900be2d8c04780c104722f4c9688547268e1ea409e8de8847306740d180d90182023c11c833b032e0b3e7958df70dce071a11cc671044308844f4405f803e065c0d1819d00be189406080d904763ca2110c4bb190906360c68f4b1eae0bc479f41f58276168c19d83fb0e720a7c92441bf82760fe2060c0c101b2068c5258df7149e0c4c10b8f48831b063418383911e7506367a482f71e7903066fb80c101b20634373833b0272054c795418d81b2065c0d181c71e623cac062814186760e02060c0e91e56036418881a30b02065c6fb81c70db21b9c64f839b067603041bd8a2881b337dc06c40eb949a27a40eb890081b303ac00f81a3033a14f406c811b807e09241fb40d98346007c29e819d019a05040d18197003e3cac2d1808f062207d406c8739037e088206cc1a3032e007c04780eb028207d415383d31e561c3ca288671067648bc37485fb0366046c189887f01b20b3c5c1411b9e56063408d41f58b460c4479581f5067608e4110873913c21b6c4f888ad13d108e679585a306260b0439c86e70c4a21fc11c82cf83ae23da160c2c103ae)) (q (ReplayFast.packedGroup 6 0x427a0a6c08301020534108815584d204dc1cc414d8fae041405e82fd06561514041808114a60314094945d049205545428a7713de290c0a68a7e85fb0bf41fe831b06120f8404792eb0c160e121fed24705f90fde17692ea85fb0bf41eb83e100660fc680082e71fe90fa61f4906105fe41b21f4c2e70662421217ec2f905f907e68e2812322b60f0a012c26503f10006012800083ef07dc00040db81b6000205fc0bf000106fe0df800084430884000424984920002066c0cd00010bde17b80008387070c000415182a2000209bc137000100be017800084230844000407380e60002020c041000109fe13f800087cf101c00043bf877e00021f1c53d00010ace159800087c3366c00041d583aa00021efcc2500010f765ba800087b739d400043d9918600021ebd2cd00010f56438800087a7336400043cd914600021e2cc9300010dd61ba8000878353740004085810a00021decb9500010ebe6478000874b12bc00043a398da00021d0d2d100010e668fe8000872f4a140004391a56600021c5d28300010e0e9058000839b0734000437da39e00021abd14d00010d462cb8000869b147c000434b8ace0002196c73900010cae2c48000864f1cfc00043238e7a0002190c5a300010c762d080008637167400043198b320002184c56b00010c162b4800085fb00049668d9b04e600cc7f9409d813a29b41b48bb885e70bb494642ef85f209cc79d41a9861206a2176c5f700261a22120c6d306920902170c2f9200d0b5e346862485ab25bc10b896a858b1dc41ee42c38002159c60942bb85760ce41988dca857741ec1668dae8563031c0f542ad9dd641ec277906283f707ec8794295870e0b52149c3ab219220ba118c2ad19f608941188d78851f2c6c351417f8d4e041c084845b02fd0a3617c8fe484f7078c4a088c884e30ba412bcd890602400212acd95059a0c0481094bf2015094e6e9830121350946225844f1c25093e1738ffe849b51fc063c03f018d01768ec805d15ad092e18982170db619ec1038d68805b0cdc0168732840f0ea42c08737108621143fb875509e2081c29b8b68845b0b2c1398f968407080c1168504848f407480986ff1fdd075e0eb8906847b04c4710817e846f188c2f883c484330cbc17c82731b49084e01f83d683ef1ce40fb420f84ca006a008c6bd002107de2b581f6840710bc7c641ff8d7624520dec247037907760ee8a4883fb07f419882e7212107f683a82ff20c907ee1a184c114d907a6127801a83b30f6c00d41bb837627a20e9cd5d06023cea0e7c3391ac9071e7a082e71e9907167fd82e7200d06c60d882e7060236aa0d8d065067236da0d3cff7033b0b9c801418f949e074c4f5418b8ac20d220c3cd5d0662358a0c2cd27089e35220b8c17106720cc46ce41719b2e0b34819416b86723cfa0b0cdc10602421a0afcc1514e5056e76481a682b32e245da8ad3160e09ec596415796b619c4115413d8cea07f2003c1bb000e1e140f4413182620b9c1808db0826336f419c906a825f0ce46e341258db64b0c8dd870082371c7c78b40eda62e0b4ca28862281b71fd4134811a8197032c83383011b59032e19c8356817f283c5258a4f0cf6071c10682170db602f4857909308224aca04ec36f048a2eba04dc171013605ec0b78d528137073c739409986fa006a037c04f001101667a382e71ea9013e25883690979010e30092ea806738e43fa8108805700ac79f82e71e9500ae19882ff1e750046106870a800301bc019800102c2153c027801108f20dfc021801b00b200ac22c83c118cd00ae19d802b066604c202cc00100b253b404c8311027901be0e2805900020584037857929da0c9c04cc03300b2183c2a7804f002211e4021801b0002058443a8acd060a1162037c00102c204e40274033806611fa02cc54f009e035c22c8c6710921d5c0008161002211e402c81c502724ffc076857880b3153c02780d708b2319c0088479000205841bf805910921d5c16b83cd106501662a7804f01ae116463388490eae11fc22c800102c2013c008847906fe0c6c419404f8002154402780bf03fe18f2027c001181e53bc02c81c5009e11642a78001025e058202cc00102c2303ca77804f08b20e640ac8479263e0dfc23f831b02b5013e00081610a9e18f4027847f00b2056423c837f063600040b08d0b07410166027847f000205840e282710c79013e31e8043003608fc0008161058a0eba021c001008611fc02781c500b2061460794ef067610e202cc04308fe013c0e2806f06760a5c02c83b10196026c04c828e813700040b0804f038a0e740ac84790ab6499c31f83330c5d016602781c5008611fc03782d700b2183a03cc12900f205542e487d7021101e619d829713a60d6405d406f8002013c0e2815908f2010c23f824b02c201bca7680d70a9e076422c80bd18ce14bc420944d0ab501be000804f038a05649b6405988b227142a7404f80020584627863c80870b64019c0430002058418e800102c20e5c16c809c8003000423f832100661164000847f0a9e19ec2c18fa910861eb402780590af2026c9c4863c809f000423f8fa9108a1e7c019845925de006a019c04f00de00cc41890cb000211fc863854e80df013c1d6800108fe0d2c1a68379031a0f2c02c83110af201bc307825305d901be0278383038a) (q (ReplayFast.packedGroup 6 0x54c167803702360d4431b801700a205b429283270d3e04ac0a981f1009e03f4030805d01ae072c067802306c60ecc26592dd004e00f4014834703cd017607e84b1043201740fc816f1bba0b9c6ed405d841205bc226805c843301849224209889a3b9c17f8eea83f3378c1738de4809f072402741f1859e00aa0a9c12b002e1a6c196869f064e054c01581f904123cac90693c7051637dc6ba81f08413005c34f812b02a62f0c01541f983f200aa0a9c0170d3e04ac08d8351064e054a0f8c90b123e2f2c494415382da05a41c881cb076a07e492b81ea825718dc00b8051065a0c9c08d8351063200dc714880523ce179422d87d903de0d3426984c7227e3cac2ab862d0cde054c0b481cb03e20ecc7e5812a82a704042b1815283e347cc0e5411585fe0cc47f94017802e07ea06ac4c7001a034202ece9705fe3a5200bc11b0046077c10c81ef03d618dc0288351006e005c0cf8dde8047115c08a9130802f077c10c811b03de00ac0f582ed06a20c6400b866d06461c7c39191650046017406a409d897a0dbc262405d8106068c99c82d302720272011c39103960d8c1d9805d0046020c0d182090272294a02ec6e701fa14941218885007a232c120818b02ee29b41008466802f004c00b83c10e85005e0098743002e077c10c811b03de07ac1768351063200dc039805d043e07c202ec07300b907c61c480131e26077c08d81ef03d60d340d1911b06c6388c13c81e680bb07bc0f5852500ba041402b808880bb18dc0288457246207c200bc1df0432046c0f7802b03d618dc02882ed06a20c6401b8015002e002c0308065010244c41f38105001214942ab84ab295218ac02e91650dc603741068b3f044b424c173907681bb086c06e823b215e424c2778f008437051c0f28a1506de287210cc3f703f5084636d82ba83f32f0c1c8411b8422189408d81f88423046c34f81f984fa040a0eec1dd11f904b61678102823720142f2845b0fb204b40fc811b06460f2478c866c82371f640fc91e706960e641f1811a83f31a7c0fc412d9e2a1f6409641ff8c2e075a0fcc193027d07be063928683bf1a7c31241d9862e07b20eac69f225907061b9836911f906de34f8320835308640acc1591b4e0b9c6d94193981a09f20b4c169193106460aa8191042e4272024d47f054601240d740a585de02920c8c1550cea075a0acc301067241820aac32511fd053613281d88253003400a8086824b1014477411384ca0bea06dc36f06e6241a06cc305036e4432068d1310aad01e61938340808f0b040ff80ea804302042068021008e19cc06880790226084203cc079011e00841e78081081a03441cd80470ce6036c06c81138d42116c08140d981b211c45dc40db892e471203cc0d1008e19cc0478021079e020417e840d0a7615140418139020616ac03c8191015e029c2e18b01025251749d38ce30b92077c9984079811e0bf409c80d10102103429d80790322040a03cc0470ce6023c01083cf051604e40688081015e029c03c82c481a3011c339808f00420f3c17e832b01060204309838b01a2236ca3f85df0b5602bc05385c30d560754001917b0d721d8414586250c460ad42dc829906f2036c08983331fcd044e58f812502b1036e06d8333168e08947e140db881a0a32068c081081a015602a83f0814b3cf41738f4880ab0be41398ff2808f0c84023927f010210341709010808f0204206814d011e00841e7832101020bf4206832b0106011c19680130226039489492131d8201541d8852318520fe40aa81ef277e234c09c86db043501568ad81e6808f023c01083cf0642020402380e503f21d0a023c04701060204206815507f604ec047878f03e5011e1908327011e00841e782fd0a7615140418055014e029412480470266000c09c821480ab020417e840d06421a6c04780210a8e151404187d704d2100c017915b0b56079a025c2ff21190086190808105fa1034041810501b602540688055045a0ad40108193009605320c9c3210a8a1a7c9ad883504920f34099828480430c9c195854b0a9215140478bfd0ee21a6c92e935b0492064c099830b05860084132839280970a9c08280db01a20c8411683270096293c507824b1495012e0828321045a0c9c17e83a900aa02f42b985450106031409981a90492050c02581c10036433c3e086b6854f0bf408280db01a20cac24389da845b041406d80d1010210340728625029a084659f8313041a40320a6c14d05960bfc844414da1460be4849405580aa020c108803301021034312815480ab020c1088033010210340aa82b506420c9c04182110066041406d80950102103434f870f054e0d9c87880550572006a06dc1050642020417e840d06561514047808301ce053419382b505e21a7c9ad80db045a1c3c153836702522eb407693171d810bc617e80810fae10342a2808f010609a41088403058b1b9c8c0426981b608b40aac3e906260d3c53d414d85fa0204195810501ce020c0a682110082055206cc05301b24032116c2690491053604082fd0a8a036c0a6832b020a039c0478083045a4e6458081290732004c1c78208845b04e404e8081081a023c1c5811300e60fa4336892d045a0b140c4414d85fa0204195810501ce10340478083029a0e2c0898041266e048c373820102ca19c4108803305e2) (ReplayFast.packedGroup 6 0x46c145924728a607b44cb40bf814a0084017803f0e9a236c312811b0516045405f811f07be491c06b831703b2514c552843b1651035e0528021005e00fc3a688db0c4a046c14581b928a6286205fc0d70c4a0454052802f11b6046c08880ff248e008405f895e823703f419081198d3e0f4a08ac327064104460528021005e00fc3a6945311b60f7c9e38097062e063a07fc02f014a236c010803f0e9a0a8c020828b01fa0c841e981370d3e0e6206bc0d701df1a7419040d78bfa00bc05282a311b6035c2a290e72491035e01780a507ae236a068c0d1065e0be46de40d19b8a0c0484740bf9432076450a40ab836a12b422a40a5859e095c16782e8812f0c4c4b7407986960c1471c402f825a189409682b306421a7c0178097001206e403c804302b1025e0108043035101e6190832702da1a7492380a500f20534952810480f305b401c80fd00da48141f384bd03b2063a035c35f06e230ec13194a8805b01ac7574011805a02ac00883bd07561b9c1c080be80d70b9c756402d86420d340558011077a0eac373808509a6135c09082cf07023cc40b78ea105ce3a6a008c02d14e600b45438321069a01e40558121005a27ac046831104fe13f450c8c671086211c3a987810e62051451f87e7002228b2016c0ab06420d34090827f06960c742b9807901a201ac55283a7005901ae190834d015604840a380d100f2025c13f80d707560f441ad820d1e0a2d5418792e500d6019408340bf86420d3403c80ab012e0b3c05f40d786420d3403c80ab012e0b3c3738167017f3bdc18082e705fe0c841a680790156025c13f808d1e063bbc6ab80bf0c49034610b82cf201502ae06b8321069a01e405580d1031e3cca068c0ab06420d3403c8f33097a02f406840ab864202ac1a6896481af02ac190834d00f22782068c32109fa051c36d81f5040d02fe06383211be2489c00a85b715d6116c14740bd831e085c25e40ab86420d3403c82cf077202ac0cb8f5509aa134c063830105fe35ac7b0923311b6177c05e83351e7218946f892271032058c148834700c217f4218810529c2109205ec96b042e11bc2369277130102ae190834d059e02ac16a900a81570ee41a5831d0ae60c841a68079031e0e74016c6db0059025e13f826d02c6041a03cc32b06420c741a5852480e30cc4097402999aa455a011cf5f05fe3d3200bcef505ce3bb2006c00f13a9002e01b863702360c641a880170052002c943800d05da077c028807103d6008c0cc8557023202fa005c029002e046c00583230cda1a241c4862500e201e48c581eb100a179422d8f1880f3005c014800b06461a24038862503de013608a81a6801700a400b800b001a07bc17681df00e200aa006c02903f5002e01480170236002c0cc81fb0052003400b400b8052005c03c800b001b0bb40ef80710561002e03c8029002e002c78a8ec90155002e03c8009001600a400b811b06a20c6401b8097009a00340b8817d01fd003601b811b06320d440048179001a479c26380d0809b00240bc800f02d202f4026800b001e20140f580711afa17dc17a83b304b1013602691e70bca134c2638557198618b42eb866a817b116c05b825b03d635f46258348812f00a43124079805218940148017023600dc29285cf1986022c31b8051007600f41a882ed01ae47dc01184c90292090414b85630eda232a014c079005218dc028869b065a1a7c193801702360d4418c8037012e07ac06a80ef017a02fc08c80230aad02fe0a88885063d02f629281110c6e014401b800f0b9e330c01e8151004602f426482d30ac60c4406b801b017e04a453c8d4f143d04a61ce812914ca337c50941298aca18ba077c5250c6e014401b80ef004613240678a870d7a28b2088cc97022200ec1d9815d111503be2928009028603bc1ce822081df0e7c52a40d58d3e01e404b81eb0052022a04bc11b0052149431b805106a20c6401b80d5250d01e6764801680531a7c00b811b069a06648f381eb08220aec5e181070305005e08d83510632005c193869f065a04ac0148009069a025c03c80ef0251054e11c84c1008d05061c0907f066242ca094c19f03460d3409493f7028248346ea81e6828300ac067814119de0b4c14381e703960e5c1da943a828307246ec804681df18dc02885e30d9e1ab4094913080f3005c08d80290012025c1a6812b065a1a7c0f580ef034a01e4910867102820aea077d20d0342517a04fccb3081901e634f8f2b069a0cb419384fd034a027c03c833b0dce0e0415d407986221a7c0f5920d1e560cb41938079072e03bc1438d5881df1b6c2bf8c6e813f06941a680ef06762d6c04f40ef8dce084204fc1eb178603bc47c4097859e046c0148009069a005c095869b065a1a7c19381eb0346067c0418153019e025c5ad82d30fa6327416886e7053607e204bc081033e068c31b8051065a0d4418c81f10dce04ec10486e3051216fc04f87d712a2025c14042098c1a26b464e813883e3067c0d1834d0d360cb434f8351063207c409c81f98106020416994690fa60d847118c9d0c220d8c67c89cb287507c6040809f05421f5c4a88139012e0db4a334153869a18dc028832d06a20c642f186cf00461ab2067c0cf06620b9c84a40cfa0ce0bfc83c405d9fee0bfc7f9402982a604ac00b869f0052013e16781ea8053)))) (q (q (ReplayFast.packedGroup 6 0x1b4c65a404f87e6035c263834d0eb6010401b845501b22bac084814b0111010e05682e7066240fa016c0071e8a00b40838e2103a500b67a085d11e8618a4029806300ca018478f93c700b6019c01640338c4a001c292804300221a7c93f80330256013c791405381123e4401c8112809f0ee40e28ff308da013c0b18ed709de063c4b7404f90c60224006809902bd00ce1dc83470105001e1a6800700a600cc027824d00e20e0c5688081168e020e1998fe2810309347ff40718c4a013e0198053069a013c04080711c5e46bc2d6922b03cd01c600382cf00b9013e027834d00a600cc08380710b5a4584a2f40338106014c003834d006601c4053804e80e3031c1fd4033810601c4029834d018a0424083813b009e00cc2f285c90ffa1a82062c5af0b5a020c0388053000e0d34186805d00661794350868b02760322056d03305fe40c2041c05300e20e0c003834d049a020c0cf8199046e177498b80ad02722d6c7fe40ad86120cb4392408380860d3408f40718c4a014c0038071105e0eac091835b015a020c0408199017502b6417834d0066031c1fd813b04ee06642e4810880e3014c1a680ad018e4bd401d8071029100ee1a680c725ea1e3c717819f05a604e401d8a52815b014c0038083014f0664137805c810707ac9068fb680a7020c1a680530066068c074408383460d3402980330106041c0f5817f1d16002c3504083869a068c094405383460424083834d015e02b4041833f067a0814029845d28fe32ac1fd83a3007616b48b080a702ca08aa053c3270269014e04181a319a20cf4083800700a60c9c11e40538c4a0aec10080531fed020e1a680a71c5e020a053c1a30212029c22d80c501d3189402740c5814e068c084845b018a010c34f8130818b068c02740a7834604240568107069a020ca3f8071014e04e40a4817f0d420cb43b88156814f068c08480ad069a0feca3f833b21ea008c1c080ee8107068c01ac2cf01f5001e1f282cf000e068c07d400787ca00d40038463015a029c65e8769059e03ec0cf819901fa1f5c08e945d06b60d8c1028139079608540014007859e0cc41739003018a0b9c01a82cf07ca03ec0cc8ed903460e2c0cf834d02da03b42d885ad0bba4c5c085810d000e39f47a88b331e69001e0d1838b0c4a020c0cc8081069a2d540b680e9061609dc97281f704d60ec409c8367000e148c98d8e62821b2d4c5c18b9706521afc820410b85b245ec87a810a81db068c1c5862503320d3431185f1046e17f430186a3065a03b4085c10b05be0b6c7ec410b98b23f1a076cb83172e2e6468e8b9c818b0d3401a82cf05ce112c226821d005e3d3470b819901fa3bd41c881bb1cc100d616780c5021204b4222833905ce0f940b680ed019604bc6a1803507de12fc3ea87730216066c6a8810d024e0a9415784531ae5042e6a18107021211140b681a51b3201a40c0810b0b8504be06283e501da032c19c82e7034236641f281eb0bb604bc0ea86f1014904be1f2813081db03141f281eb025a0424057834d07d604c2062c2cf018a1894198819c818b04b40cf82cf010606640d1833105ce196432a865d07064ce4801834d046e1c3c2f880ed018a0d9c5a3909e825b002c09682cf06620b9c84c412d80160b9c021900a8257010c07d4129820e388408fc24d01f703ec08dc2e70672361a07dcd8506023fca01dc03b05ae01c60c481071d1607ac16b81890d1a031c1bd403b80e200ec16b81fd24d2062204dd00505ce3fe201dc03b00e30a8c0c4803f07f61a34894403b85ae062434a8ff705ce49a4801402f80e200ec0d8802f28fe01147178d8d06020092017cd8d060200bc6c68071007606c41978161243a0d3474f8f2b1e9a03ec0bd812111c6239c06d857d0db64c2c129884110860cb486987f711da23749c7402f807606c40388cc9005e046c683809a82370c046c6409b81360042088c045106a51fc0d6845481370d441268109018e131c22a883480e300ec0388db705fe371a038c2cd0602424201dc09b00e200ea04dc03b0c02492c928809b022249fc1c881070672073c6a988d91b9d044619c8d38813700ec19c8dd2807700ec80c9229241a00ec04d90751fa637d42f082271f31026e01d8dab2452371a01dc2cd1b5600ec1658dc08077008c2698dd124d653f2014c34d0047102c20685ad05b9005e00b84d5004607f46fb80710051008e00b84d5004652fc0d840299dda3d040b98daa8047005c26a816d0076491c08880231dda41940ba903524e637c4036806107ce2d5472d934d2049008e92382e72009005e04d801700463a8c92388db1d3e0b9c74c402386620bfc74c80291d3d005e00b809b02223d7c011833100523d02088d24711b6071a00bc09b02de044477f924711b6005a088c33105fe3bb477a802980ce00fc01440ff81fe0bfc1988e9481ff3a741738e968097407c025833105fe41a2025d01f0372012c077901f241203fc088909f02361bec821411b9c5e33b47d182291fb1044617f901e81ff3cc480f84d501fe03bc0b782ff24b63bda07fc2ff1d4103be80f82ff059a36ea06bc351002102961bb8339060241a204bc0d7014a00840dc809681af02946fb9001005e0bfc80640bf8692198c1a3402f805e03bc891402f814a008405f896f062602fc0528021005e00fc3a688db0c4a) (ReplayFast.packedGroup 6 0xf647e81950202011c812839109720942018cdf7000e068c1c18f2b03320d34346803d00820cac1c8831d060a1fd40e084b900b21b6c70f90a1210603e4171803080830664795834d006a3cac00ac0151e6100f600381a307063cac1a686e702760e5c8d78197006b05541b9803c8053033c0158029008d00ce0678153005500be003834d06120cb418e82c7096d00960198f3080033cac36d8037003e009406186e700020e5c014c37302a9007e014801e804b00d401b8f2b069a009401e800107061b9c19f80a501de255471792270c06344a012cf2b006a0d34182832b072e0c7437380a501de38bca3f869f008a00bc13280250036085c68c894b0d76254a01ec15501d615fc10b82c911f100de01b81831e622d540064037805252fc0054035869a00b4a28840b006a0424655870f03d500d6016834d28a2487c2058f2b0db61c3c077403382020dcc0b3402d869a0c1419682c70639005e1938a4a801b003418082cd1e95002e0058186802b206c75d40139d5e0bfc7594005871202341e88365075600141a2835302da023c2ed8321038637d4098400586421894046800524e6000c1c483d106ca004c8df8df51c9e04c2009c3a1011a0014001833f07120f44009870f118a3f2a009c5e1180a088c3514005800a01cc08280130bc2301401686250c4616dc1474013800a041c08280af0072004c1c48015002e00b61938624802f023c190801107a237c438793cb07563f2c1a2401587120e0c1e582f31869001600a88a9002a00143128327051e16bc3114015800a038c00a809101ce005c2fe802d0c4a0c9c351402d815e004c1c4825f05da04541c1832707a2000c19f83630e1e4f2c14a4017815e0e2400b802d06a60bb408a8383064e0f441d580070689005e00b802d86ca0f743124017871222a41a94005802a0e2403983ad000a08fc9de8017094a4e1a00bc23f075a4e642528cf2802b0e2400a8073047e50f413082bf192100561c480e300ae2bac8df8109002a02541338017005a04546f88382805b0bb430f401785ee1892007c3f502761b6c07740098a4a000e1a6800f0012000c0458017003f52fc93582ba802f00241a68003011607ac5aa80a4801f000c0c1400b859a05aa004c34d0006022c263800b06a23cac01b8017064e00241f980d9001e007c69f800b006e131c004834d0006022c00b832706a20fcc06c800f003e2d54935800c803f05a41ec834702ee0e04390400f80fa01ec46f4009869a002403e834d0012002c00b83270006022c00781791805003e001800b06a200dc00784c70696002c01b83510aae000c00f88fd09aa0d34045801701aa00bc4028009064e134c0c2844f005a34a4697816902fa2f0c69681cd031500b6001801f11fa002c1a6808b002e0354017844f05fe34c491388350b6e1faa00fc00300160d4401b801701aa0d340048327011613040ee801f18060bfc6b18111227d007e1a6800903ba300c6af8bc301e2003e022800e802f000c0fd801700f6005c001834d01b601f4473401780160d44001803707e618941a6808b041a305c6b1800f01b634c407c88fe801f131c1a58557113e0a0a006cd6305fe357a005c003069a022c12a40038006035c1a6803700220b3c0058105001a227c00b800f064e1894026400f820e041401c806d02a20f9c007801f0d3e1a6c016802a801f003c08b401781ae000c01b800b020a003444f834d059e005c16a896f0db608348018b552011005e00b8105020e00e4036815107ce0044026927f005a3c941738f22805b02f425e8e4b08e2071200fc625013a00aa00bc105020e00e4036815107ce022403280110242010419380e50c4a062400b820d016a089200bc1e5169a086c556400d801604140838039069a022400180af00220d7c2aa8051037e18dc3d094a509a6013c0c58121064e18941068c0080170b3c001834d00160d7c0da855500a211cc31b81090f4252941dd80af045e134c0278069031603d4090400b800600dc167834d001618940068b23018e0132006c0d701fa227c0f5400b8016000c1678011069a003407e806116461064063800f8d3e0132006c0370006035c084889f0069002e1678011006e000c06b834d001e01b459180ab03d618941938b55014a0284005811b0065002e5a383db007a1b6c4db40038022002c01b80d70696003400184c7100a031c1fc85af00d6024c2ab4003859e004400b83270c4a0034005834d001207f40f5806d01fa0ebc0a880031e221b9c0258201048a1a541548edc8007005c0068011064e18940f58039069a022400a80b90712019403680fd02a20ebc015804100160e8c004827501fe05f40b78043068a0f1c001820b23da04ec0c481e501ba2d32001c1eb0006098c1b5830f053e203406781890939005e1a6800d003e014c00480110016481400b805b16aa03f493f808900ca0a2c033801500da0f9c05c806f1e624f1c2e6830b017e30d438a802d05ce112c71680751e9d016e0448067005601b490283e7001212c4225805c80a70b3c00f800d069a00240f580a116aa029419b80d3068e0f6c01ec6db031d007e006803902560b3c158400d869a0424591803d003e0b3c06381090022002c0828061001a014c0f4809a80a737f41738dfe809f035c02783f309aa131c269834d006e2c8c2d5845505a6)) (q (ReplayFast.packedGroup 6 0x561c880610656072c1ac8949002a00140008025002e0adc00f834d0e86084c92c8356803f3cac1cb8df70dce06f200bc001004a0cac1c8806103962524002801501c202a424286650e85005600b80150656252200ac01b00020c841a680150fea37dc00cc625003d0056190834d000a006c79580011bee00648d7801d0276005200fc005000200ac00ec0db02a9006618283bf08c200e422f80010c4a301404385f500ca006200bc0170037001c01040178642005c00280011e560d34312801b081e203409d91af032208d200dc0010c4a001402f8f2b003a09bc00d401d80021894002805f1e56348c0f38dd5003708344b4401786560c7418280248023007c0774005800a000406d88ff068629da002c0070009003e1cb86e6800b005c010808f000202341918f2b000a241c008882f1e220e24007801a8023005c3738021000a06540008011029e03948144011802e0084002808f24e2006c9cc808d1e560c8c0008021120e003e49683b7125624c431d86170279001601383050636005c0478001005e03940028389105e003c0084005802e023c010832b005e038c6ec949f003a1b9c1d5882f06b602ec00b808f005e001400e86e7060600a42ff882a8053005c047808d003a00bc0028323053e0004371802903b6091a00ec017011e0234010832b005e038c6ec803901660074002832300623eec14994d50c0600b2018c01700423cac6fb81bc805f0eb40138017011e0f2c9389399011a0cac18280210646000401882b7062a0f0c9098609225244ac03f86d1005d00c61d68027002e023c1e5835d24e24e640468547064600041ab83d30bca44d42e98fbd01622d9c371802fa46607ca013c0170042009200bc017006200bc01389a9119100c600b920d027d009e19f8026805f005c0f1402d8b7207ca014c5b1273d009e9cc8004804b00040fd40058002003c04b85d501c6000407280051e5a03cc7284005812e060c000833f012e1754071808d06463c440728005004a189c0928e591cda1bf47334025a2320d8c19f808d064600040728387000a42a482c86ff0dfa42bc85b94812745004637390111fda1bdc814400fa42e19d433b8a14800b0014099834d004a0044047800e804b0d341f182bc802304cc1a681af067e004400087428023005c1a68097026600041d28f2b004a0cfc047815b002100961a680971e560e9400b800121d637dc046801180223d747b083071ea9005e00086248023025c0ff8155042e0c4c8424005869a04cc1f180cc80070014008832b00060c7418284b6802300044b580050022279c5f48a728023279c0e888fe800b00940088027002e00141c182f7062229cc53886db14f206347c94005802e000c01383c5004a12f40024027802229c401380170022000c5328a4b14f209fc35d810f043a0b948404027802e009c53c8d1d14e5009e0088a70802f0c24001831d0ae6005c27e8027070630bc0428311072a0eac35c8167137d009e012801107420a7425e8027066a026403b8a72804f2b3c5d9825d176900460018010800b000400240178642000e013832714e6000c68e8a4a800729c41938017004a12f4195800306e90096000896a802f0cb400080170052273c0128bf28053005c1bf800114e607844b54027865a29e2012c1e106fe29e2002ca73004a00144b5402593662fa45674005866a2fa403b837f15c900060128001000a0c84014808f035204fc34f83d3100a009a014d4bf1bee4834000800503260f4c32e827a804f0ae410740258002009413e8027004b000404b8f2b0052009440281c1005a04fc01f87f507f2021c2fa85e900c601949bd820309ea0aac49584c116d500b640288db244e180c118402580520004002802d004a025c7958097007e021c032806303ce26a45e2838d0cba028c10681b2804b00b401f8024805b00040028029027e046406840298002025c906922908d20fb471789a902663b240d5402780020152012c00105660c840028049106a1a7c8bc400f812e06bc01f8354800b000404b8005001e040c03c837d1e560c8419380c102aa0c4c10b9000801f003c01c802528fe009c18281b7236a0c6a013c00f0072025c6598086804b2d541ea800f000a025c19083271e5649fc98c8d3f012e055418981ec801f09c4002c005012e527c2064005800a49d4a5f882c800b025c04f4001804a001c002802d000100160128007069a00147958027001e07aa013cf2b0db6007a002c027004a001c1a6816d038652fc014832707060cfc175819b010a0f0400280b71a5625540654029800e3cac01386db297e05b40e18025069a029437383970069009e0128007006d00966fb802503460d3401f8233000e00bc018803300520d4418c8383033200f41cb894907225054030804124c2009a01ecf2b069a00d469f4025800e00bc01880330052068c1c18199069a00f434f846300721dac18580410722009401ac0351e55010603080de807b3cac36d80428053068c1c1834d081e1b9c09d8397235e453c5aa802880670d343fa802f03460e0c003803d081e1b9c09d8397229e2d54019403d869a00c400380d5005e068c1c18f2b033200f436d87f50081010e02182ff05ce0ab2021d0690662425a020c24f201100f63fa8f2b061a09bc9239451028200f42608d3f047203e41c884b91c15) (q (ReplayFast.packedGroup 3 0x23fa000c00b001e001400380010116000c7958009062e01f4a5f8db28007001c000808b027e3cac18b807d000649d45e18dc308e234da007c0070002237a006c00314ed002e1b980028013002c0048f2a801700040054009842e000a002c0050011001e003800b8012025a003c097000b00043128013069a00140068023001500160038005000e3cac00986db002100160078004802706640094005800a0554000836f03ad004e00d8015000237dc00c8df7000a006c0d1834d002a000415191af241200740098df7054600040028f2b003a005c09d8f30802f13bc07b4015800a000400a802103461894167803b0099) (ReplayFast.packedGroup 0 0x4006834300050006003800101b5000e000800701b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33628 : (runProg 6 (evenMask 217) (s33628,get4 s33628 0) p33628).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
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
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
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
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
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
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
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
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h20 h24 h40 h60 h63 h64 h78 h80 h84 h88 h100 h103 h104 h107 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s33628 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3739,(R (R Z7653 u24 24) u88 88),(R u1 Z4 1)⟩,⟨Z927,(R (R Z5095 u14 14) u78 78),Z927,Z927⟩,⟨Z1774,Z5966,Z1774,Z1774⟩,⟨(R u113 Z2604 113),(R (R Z6975 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z172,(R (R Z4164 u14 14) u78 78),(R Z7767 u64 64),Z172⟩,⟨Z1190,(R (R Z5176 u14 14) u78 78),Z1190,Z1190⟩,⟨(R u40 Z2036 40),(R Z6326 u80 80),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z7197 u80 80),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4761 u14 14) u78 78),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1400,Z5441,Z1400,Z1400⟩,⟨Z2244,Z6576,Z2244,Z2244⟩,⟨(R (R u60 Z3073 60) u64 64),Z7384,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z579,(R Z4931 u107 107),Z579,Z579⟩,⟨(R u29 Z1505 29),Z5648,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2395 45),Z6815,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3465,(R (R Z7510 u24 24) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3858,(R (R (R Z7677 u24 24) u64 64) u88 88),(R u65 Z30 65)⟩,⟨(R Z986 u84 84),(R (R Z5115 u14 14) u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1826,(R Z6044 u80 80),Z1826,Z1826⟩,⟨(R (R Z2677 u84 84) u100 100),Z7039,(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨(R Z271 u14 14),Z4314,(R Z7796 u64 64),(R Z271 u14 14)⟩,⟨(R u93 Z1299 93),(R Z5225 u100 100),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u40 Z2054 40),(R (R Z6404 u24 24) u88 88),(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R (R Z2889 u88 88) u104 104),Z7263,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z469,(R Z4816 u100 100),Z469,Z469⟩,⟨(R u60 (R u20 Z1422 20) 60),(R Z5524 u103 103),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R (R (R Z2289 u100 100) u107 107) u124 124),Z6693,(R (R (R Z2289 u100 100) u107 107) u124 124),(R (R (R Z2289 u100 100) u107 107) u124 124)⟩,⟨Z3198,(R (R (R Z7423 u24 24) u80 80) u88 88),Z3198,Z3198⟩⟩,⟨⟨Z607,Z4979,Z607,Z607⟩,⟨(R u29 Z1565 29),(R Z5682 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6837,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3542,Z7536,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3882,Z7702,(R u65 Z66 65)⟩,⟨(R u93 Z1076 93),(R (R Z5133 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1906 109),Z6162,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2756,Z7092,Z2756,Z2756⟩⟩,⟨⟨Z309,Z4462,Z309,Z309⟩,⟨Z1346,Z5249,Z1346,Z1346⟩,⟨Z2157,(R (R Z6466 u24 24) u88 88),Z2157,Z2157⟩,⟨Z2965,Z7309,Z2965,Z2965⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4862 u100 100) u107 107),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5561 u103 103),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2316 109),Z6754,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z7448 u80 80),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨Z750,(R (R Z5015 u100 100) u107 107),Z750,Z750⟩,⟨(R (R Z1630 u24 24) u64 64),(R Z5739 u107 107),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u113 Z2516 113),Z6864,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3614,(R (R Z7575 u24 24) u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4134 u14 14) u78 78),Z7734,(R u65 Z115 65)⟩,⟨(R Z1142 u88 88),(R (R (R Z5153 u14 14) u78 78) u100 100),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1972 u104 104),Z6258,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2778,Z7140,Z2778,Z2778⟩⟩,⟨⟨(R Z349 u103 103),Z4737,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1374,(R Z5287 u103 103),Z1374,Z1374⟩,⟨Z2186,Z6508,Z2186,Z2186⟩,⟨(R u63 Z3018 63),(R (R Z7341 u24 24) u88 88),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z559,(R (R Z4908 u14 14) u78 78),Z559,Z559⟩,⟨(R u93 Z1488 93),Z5606,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2334 45),(R Z6786 u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3372,(R (R Z7478 u64 64) u80 80),Z3372,Z3372⟩⟩,⟨⟨Z796,(R (R Z5062 u14 14) u78 78),Z796,Z796⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5794 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2552 113),(R (R Z6920 u24 24) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3647,Z7630,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3759,(R (R Z7658 u24 24) u88 88),(R u1 Z18 1)⟩,⟨(R Z932 u84 84),(R (R Z5100 u14 14) u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1791,(R (R Z5982 u24 24) u88 88),Z1791,Z1791⟩,⟨(R u113 Z2614 113),(R (R Z6980 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z4170 u14 14) u78 78),Z7778,(R (R Z191 u84 84) u100 100)⟩,⟨(R Z1196 u88 88),(R (R Z5183 u14 14) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u40 Z2040 40),(R Z6340 u80 80),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R (R Z2838 u103 103) u127 127),Z7206,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z4766 u14 14) u78 78),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1409,Z5459,Z1409,Z1409⟩,⟨Z2249,Z6586,Z2249,Z2249⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7397 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z583,Z4953,Z583,Z583⟩,⟨(R u93 Z1528 93),(R Z5657 u107 107),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2412 109),(R (R Z6822 u24 24) u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3472,Z7515,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z35,Z3863,(R (R Z7683 u24 24) u88 88),Z35⟩,⟨(R u20 Z993 20),(R (R (R Z5119 u14 14) u78 78) u103 103),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u40 Z1830 40),(R Z6100 u64 64),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u49 Z2682 49),(R Z7068 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z283,Z4334,Z7828,Z283⟩,⟨Z1321,(R Z5229 u107 107),Z1321,Z1321⟩,⟨(R u45 Z2084 45),Z6422,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u49 Z2895 49),(R (R (R Z7295 u24 24) u80 80) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z488,Z4824,Z488,Z488⟩,⟨(R u60 Z1426 60),(R Z5534 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R (R Z2294 u100 100) u124 124),(R Z6716 u80 80),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3207,(R (R (R Z7428 u24 24) u80 80) u88 88),Z3207,Z3207⟩⟩,⟨⟨(R Z614 u80 80),(R Z4992 u100 100),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5698,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2491 49),Z6842,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3566,Z7550,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3886,Z7714,(R u65 Z70 65)⟩,⟨Z1091,(R (R Z5139 u14 14) u78 78),Z1091,Z1091⟩,⟨Z1930,Z6184,Z1930,Z1930⟩,⟨Z2763,(R (R Z7108 u24 24) u88 88),Z2763,Z2763⟩⟩,⟨⟨Z320,Z4496,Z320,Z320⟩,⟨Z1350,Z5253,Z1350,Z1350⟩,⟨Z2165,(R (R Z6474 u24 24) u88 88),Z2165,Z2165⟩,⟨Z2990,Z7314,Z2990,Z2990⟩⟩,⟨⟨Z522,Z4874,Z522,Z522⟩,⟨(R (R Z1465 u84 84) u124 124),Z5568,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2320 109),Z6759,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7454 u80 80),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z5030 u103 103) u107 107),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1645,(R Z5757 u100 100),Z1645,Z1645⟩,⟨(R u113 Z2521 113),Z6871,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3618,Z7581,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4142 u14 14) u78 78),Z7739,(R u65 Z125 65)⟩,⟨(R Z1147 u88 88),(R (R (R Z5159 u14 14) u78 78) u107 107),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1976 u104 104),Z6286,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2782,Z7156,Z2782,Z2782⟩⟩,⟨⟨Z353,Z4746,Z353,Z353⟩,⟨Z1381,Z5293,Z1381,Z1381⟩,⟨Z2198,(R Z6532 u64 64),Z2198,Z2198⟩,⟨(R (R Z3049 u107 107) u124 124),Z7355,(R (R Z3049 u107 107) u124 124),(R (R Z3049 u107 107) u124 124)⟩⟩,⟨⟨(R Z563 u107 107),(R (R Z4912 u14 14) u78 78),(R Z563 u107 107),(R Z563 u107 107)⟩,⟨(R u93 Z1492 93),(R Z5615 u100 100),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2357 109),(R Z6791 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3382,Z7492,Z3382,Z3382⟩⟩,⟨⟨Z802,(R (R Z5066 u14 14) u78 78),Z802,Z802⟩,⟨Z1733,Z5809,Z1733,Z1733⟩,⟨(R u113 Z2556 113),(R (R (R Z6934 u24 24) u80 80) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3690,(R (R Z7637 u24 24) u88 88),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3764,(R (R Z7669 u24 24) u88 88),(R u65 Z22 65)⟩,⟨(R u20 Z941 20),(R (R (R Z5105 u14 14) u78 78) u100 100),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R (R Z1817 u103 103) u107 107),Z5994,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2626,Z6994,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4182 u14 14) u78 78),Z7782,(R u65 Z221 65)⟩,⟨Z1200,Z5211,Z1200,Z1200⟩,⟨(R u40 Z2044 40),(R (R Z6354 u24 24) u88 88),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u40 Z2843 40),Z7241,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4776 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1413,(R Z5483 u103 103),Z1413,Z1413⟩,⟨(R u60 Z2254 60),Z6630,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7401 u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z590,Z4968,Z590,Z590⟩,⟨(R u93 Z1535 93),(R (R Z5666 u100 100) u107 107),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u40 Z2450 40),(R (R Z6826 u24 24) u88 88),(R u40 Z2450 40),(R u40 Z2450 40)⟩,⟨Z3506,(R Z7521 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3873,Z7688,(R u1 Z42 1)⟩,⟨(R u20 Z1003 20),(R (R Z5123 u14 14) u78 78),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1834,(R (R Z6122 u24 24) u88 88),Z1834,Z1834⟩,⟨(R u113 Z2719 113),(R (R Z7083 u24 24) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z292,Z4370,(R Z7839 u64 64),Z292⟩,⟨Z1329,Z5235,Z1329,Z1329⟩,⟨(R Z2133 u107 107),Z6440,(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨(R u113 Z2933 113),(R Z7300 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z500,Z4836,Z500,Z500⟩,⟨(R u20 Z1430 20),Z5538,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 Z2301 45),Z6725,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R Z7432 u24 24) u80 80) u88 88),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5003,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1590 93),Z5720,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2508 113),(R Z6847 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3578,Z7564,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4050 u14 14) u78 78),Z7720,(R u1 Z91 1)⟩,⟨(R Z1116 u24 24),(R (R Z5143 u14 14) u78 78),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1943,Z6210,Z1943,Z1943⟩,⟨Z2770,(R (R Z7114 u24 24) u88 88),Z2770,Z2770⟩⟩,⟨⟨Z329,Z4534,Z329,Z329⟩,⟨Z1356,Z5261,Z1356,Z1356⟩,⟨Z2175,(R (R Z6480 u24 24) u88 88),Z2175,Z2175⟩,⟨(R Z2994 u124 124),(R (R Z7320 u24 24) u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z536,(R Z4879 u103 103),Z536,Z536⟩,⟨(R u29 Z1473 29),Z5587,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2324 109),Z6770,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3331,(R Z7458 u80 80),Z3331,Z3331⟩⟩,⟨⟨Z782,Z5037,Z782,Z782⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5766 u100 100) u103 103),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2527 49),Z6875,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3633,Z7586,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4150 u14 14) u78 78) u100 100),Z7751,(R u65 Z129 65)⟩,⟨(R Z1169 u24 24),(R (R (R Z5165 u14 14) u78 78) u103 103),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u40 Z1987 40),(R (R (R Z6302 u24 24) u80 80) u88 88),(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨Z2786,Z7177,Z2786,Z2786⟩⟩,⟨⟨(R u40 Z360 40),(R (R Z4753 u14 14) u78 78),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1385,Z5305,Z1385,Z1385⟩,⟨Z2210,Z6544,Z2210,Z2210⟩,⟨(R u60 Z3056 60),Z7363,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z567,(R (R Z4916 u14 14) u78 78),Z567,Z567⟩,⟨(R u93 Z1496 93),Z5620,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2363 109),Z6795,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3413,(R (R Z7501 u24 24) u88 88),Z3413,Z3413⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5071 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1755,(R (R Z5824 u103 103) u107 107),Z1755,Z1755⟩,⟨(R u49 Z2579 49),Z6949,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3708,(R (R Z7641 u24 24) u88 88),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R (R Z7673 u24 24) u88 88),(R u65 Z26 65)⟩,⟨Z981,(R (R (R Z5109 u14 14) u78 78) u107 107),Z981,Z981⟩,⟨Z1822,Z6008,Z1822,Z1822⟩,⟨(R u20 Z2647 20),Z7017,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z244,Z4206,(R Z7786 u64 64),Z244⟩,⟨(R u93 Z1286 93),(R Z5216 u107 107),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u40 Z2049 40),Z6368,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2867,Z7252,Z2867,Z2867⟩⟩,⟨⟨(R u65 Z447 65),Z4809,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u60 Z1417 60),Z5499,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2261 60),Z6648,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7408 u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z600,Z4972,Z600,Z600⟩,⟨(R u29 Z1555 29),(R Z5674 u107 107),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2473,Z6830,Z2473,Z2473⟩,⟨Z3531,Z7526,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3877,Z7695,(R u65 Z62 65)⟩,⟨(R (R u20 Z1014 20) u24 24),(R (R Z5129 u14 14) u78 78),(R (R u20 Z1014 20) u24 24),(R (R u20 Z1014 20) u24 24)⟩,⟨Z1838,Z6142,Z1838,Z1838⟩,⟨Z2748,Z7088,Z2748,Z2748⟩⟩,⟨⟨(R Z298 u78 78),Z4414,(R Z7851 u64 64),(R Z298 u78 78)⟩,⟨Z1337,(R Z5241 u107 107),Z1337,Z1337⟩,⟨Z2150,(R (R Z6454 u24 24) u88 88),Z2150,Z2150⟩,⟨Z2946,(R Z7305 u80 80),Z2946,Z2946⟩⟩,⟨⟨(R Z507 u78 78),(R Z4851 u103 103),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1440,(R Z5551 u103 103),Z1440,Z1440⟩,⟨(R (R u45 Z2312 45) u61 61),Z6743,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3304,(R (R Z7443 u64 64) u80 80),Z3304,Z3304⟩⟩,⟨⟨Z724,Z5007,Z724,Z724⟩,⟨Z1606,(R Z5728 u103 103),Z1606,Z1606⟩,⟨(R u113 Z2512 113),Z6853,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3593,(R (R Z7571 u24 24) u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4122 u14 14) u78 78),Z7728,(R u1 Z101 1)⟩,⟨Z1128,(R (R (R (R Z5149 u14 14) u78 78) u100 100) u103 103),Z1128,Z1128⟩,⟨Z1967,(R Z6236 u80 80),Z1967,Z1967⟩,⟨Z2774,Z7124,Z2774,Z2774⟩⟩,⟨⟨Z340,(R Z4556 u100 100),Z340,Z340⟩,⟨Z1360,(R (R Z5271 u100 100) u107 107),Z1360,Z1360⟩,⟨Z2182,(R (R Z6488 u24 24) u88 88),Z2182,Z2182⟩,⟨Z2999,(R (R Z7334 u24 24) u88 88),Z2999,Z2999⟩⟩,⟨⟨Z544,Z4899,Z544,Z544⟩,⟨(R u93 Z1484 93),Z5599,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2329,(R (R (R Z6781 u24 24) u80 80) u88 88),Z2329,Z2329⟩,⟨Z3341,(R Z7470 u80 80),Z3341,Z3341⟩⟩,⟨⟨Z786,(R (R Z5058 u14 14) u78 78),Z786,Z786⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5779 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2532 49),(R (R Z6889 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3641,Z7603,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R (R Z4158 u14 14) u78 78) u103 103),Z7756,(R u20 Z158 20)⟩,⟨(R Z1173 u24 24),(R (R (R Z5170 u14 14) u78 78) u103 103),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u40 Z2032 40),(R Z6312 u80 80),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2797,(R Z7191 u80 80),Z2797,Z2797⟩⟩,⟨⟨(R u40 Z368 40),(R (R Z4757 u14 14) u78 78),(R u40 Z368 40),(R u40 Z368 40)⟩,⟨Z1393,Z5434,Z1393,Z1393⟩,⟨Z2214,Z6556,Z2214,Z2214⟩,⟨(R u60 Z3066 60),Z7377,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z574,Z4925,Z574,Z574⟩,⟨Z1500,Z5633,Z1500,Z1500⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z6806 u24 24) u88 88),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3427,(R (R Z7506 u24 24) u88 88),Z3427,Z3427⟩⟩,⟨⟨Z883,(R (R Z5091 u14 14) u78 78),Z883,Z883⟩,⟨(R Z1761 u100 100),Z5845,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2590 49),(R (R Z6959 u24 24) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3722,(R (R Z7647 u24 24) u88 88),Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3741,(R (R Z7654 u24 24) u88 88),(R u1 Z5 1)⟩,⟨Z929,(R (R (R Z5096 u14 14) u78 78) u107 107),Z929,Z929⟩,⟨Z1783,(R Z5970 u80 80),Z1783,Z1783⟩,⟨(R u113 Z2605 113),(R (R Z6976 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z178,(R (R (R Z4166 u14 14) u78 78) u107 107),(R Z7768 u64 64),Z178⟩,⟨Z1192,(R (R (R Z5178 u14 14) u78 78) u107 107),Z1192,Z1192⟩,⟨(R u40 Z2037 40),(R Z6328 u80 80),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R Z2835 u127 127),(R Z7199 u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R (R Z4762 u14 14) u78 78) u107 107),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1406,Z5449,Z1406,Z1406⟩,⟨(R u60 Z2245 60),Z6578,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7386,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z580,Z4932,Z580,Z580⟩,⟨(R u29 Z1507 29),(R Z5653 u100 100),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R (R Z6818 u24 24) u88 88),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3467,(R (R (R Z7511 u24 24) u64 64) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3859,(R (R Z7678 u24 24) u88 88),(R u65 Z31 65)⟩,⟨Z988,(R (R Z5116 u14 14) u78 78),Z988,Z988⟩,⟨Z1827,(R (R Z6054 u24 24) u88 88),Z1827,Z1827⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R Z7041 u24 24) u88 88),(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R Z273 u14 14),Z4318,Z7819,(R Z273 u14 14)⟩,⟨Z1304,Z5226,Z1304,Z1304⟩,⟨(R u40 Z2055 40),Z6410,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R (R Z2890 u88 88) u104 104),Z7278,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z475,(R Z4818 u103 103),Z475,Z475⟩,⟨(R u60 Z1423 60),(R Z5526 u107 107),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R (R Z2291 u107 107) u124 124),Z6694,(R (R Z2291 u107 107) u124 124),(R (R Z2291 u107 107) u124 124)⟩,⟨Z3199,(R (R (R Z7424 u24 24) u80 80) u88 88),Z3199,Z3199⟩⟩,⟨⟨Z611,Z4980,Z611,Z611⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5688,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6838 u64 64),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3543,Z7537,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3883,Z7703,(R u65 Z67 65)⟩,⟨(R u93 Z1077 93),(R (R Z5134 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1920 u103 103),Z6170,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2758,Z7093,Z2758,Z2758⟩⟩,⟨⟨Z310,(R Z4474 u100 100),Z310,Z310⟩,⟨Z1347,(R Z5250 u103 103),Z1347,Z1347⟩,⟨Z2158,(R (R Z6468 u24 24) u88 88),Z2158,Z2158⟩,⟨Z2979,Z7310,Z2979,Z2979⟩⟩,⟨⟨Z512,(R Z4863 u100 100),Z512,Z512⟩,⟨(R Z1462 u124 124),(R Z5562 u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2317 109),Z6755,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3312 u124 124) u127 127),(R Z7449 u80 80),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨Z767,(R Z5019 u100 100),Z767,Z767⟩,⟨(R (R Z1631 u24 24) u64 64),(R (R Z5753 u100 100) u103 103),(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u113 Z2517 113),Z6865,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3615,(R (R Z7576 u24 24) u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4135 u14 14) u78 78),Z7735,(R u65 Z116 65)⟩,⟨(R Z1143 u88 88),(R (R (R Z5155 u14 14) u78 78) u100 100),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1973 u104 104),Z6266,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2779,Z7142,Z2779,Z2779⟩⟩,⟨⟨(R Z350 u103 103),Z4740,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1375,(R Z5288 u103 103),Z1375,Z1375⟩,⟨Z2187,Z6516,Z2187,Z2187⟩,⟨(R (R (R Z3046 u107 107) u124 124) u127 127),Z7347,(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R (R Z3046 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R Z560 u107 107),(R (R Z4909 u14 14) u78 78),(R Z560 u107 107),(R Z560 u107 107)⟩,⟨(R u93 Z1489 93),(R (R Z5609 u100 100) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2335 45),(R Z6787 u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3373,(R (R Z7485 u64 64) u80 80),Z3373,Z3373⟩⟩,⟨⟨Z797,(R (R (R Z5063 u14 14) u78 78) u100 100),Z797,Z797⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5800,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2553 113),Z6922,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3651,(R (R Z7633 u24 24) u88 88),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3760,(R (R (R Z7659 u24 24) u64 64) u88 88),(R u65 Z19 65)⟩,⟨(R Z933 u84 84),(R (R Z5102 u14 14) u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R (R Z1812 u100 100) u103 103) u107 107),(R (R Z5984 u24 24) u88 88),(R (R (R Z1812 u100 100) u103 103) u107 107),(R (R (R Z1812 u100 100) u103 103) u107 107)⟩,⟨(R u113 Z2615 113),Z6986,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R (R Z4171 u14 14) u78 78),Z7779,(R (R Z192 u84 84) u100 100)⟩,⟨(R Z1197 u88 88),(R (R Z5185 u14 14) u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u40 Z2041 40),(R Z6342 u80 80),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7209,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z406,Z4770,Z406,Z406⟩,⟨Z1410,Z5460,Z1410,Z1410⟩,⟨(R u60 Z2250 60),Z6588,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7398 u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z584,Z4957,Z584,Z584⟩,⟨(R u93 Z1530 93),Z5658,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R (R Z2433 u103 103) u107 107) u127 127),(R (R Z6823 u24 24) u88 88),(R (R (R Z2433 u103 103) u107 107) u127 127),(R (R (R Z2433 u103 103) u107 107) u127 127)⟩,⟨Z3491,Z7516,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3864,(R (R (R Z7684 u24 24) u64 64) u88 88),(R u1 Z36 1)⟩,⟨(R u20 Z997 20),(R (R Z5120 u14 14) u78 78),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u40 Z1831 40),Z6106,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2708 113),(R (R (R Z7070 u24 24) u80 80) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z285,Z4336,Z7830,Z285⟩,⟨Z1322,Z5230,Z1322,Z1322⟩,⟨(R u109 Z2115 109),Z6424,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2921 113),(R Z7296 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z489,(R Z4830 u103 103),Z489,Z489⟩,⟨(R u20 Z1427 20),Z5535,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2297 45),(R (R Z6719 u24 24) u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3208,(R (R (R Z7429 u24 24) u80 80) u88 88),Z3208,Z3208⟩⟩,⟨⟨Z615,(R Z4994 u103 103),Z615,Z615⟩,⟨(R u93 Z1580 93),Z5700,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2505 49),Z6843,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3572,Z7554,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3978 u14 14) u78 78),Z7715,(R u65 Z71 65)⟩,⟨Z1095,(R (R (R Z5140 u14 14) u78 78) u103 103),Z1095,Z1095⟩,⟨(R u40 Z1936 40),(R (R Z6186 u24 24) u88 88),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2764,(R (R Z7109 u24 24) u88 88),Z2764,Z2764⟩⟩,⟨⟨Z321,Z4498,Z321,Z321⟩,⟨Z1353,Z5254,Z1353,Z1353⟩,⟨Z2166,(R (R Z6476 u24 24) u88 88),Z2166,Z2166⟩,⟨Z2991,Z7316,Z2991,Z2991⟩⟩,⟨⟨Z530,(R Z4876 u103 103),Z530,Z530⟩,⟨(R u29 Z1468 29),(R Z5572 u107 107),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2321 109),(R Z6764 u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3316 u124 124),(R Z7455 u80 80),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R Z773 u80 80),(R Z5031 u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R (R Z5762 u100 100) u103 103) u107 107),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2522,Z6872,Z2522,Z2522⟩,⟨Z3619,Z7582,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4146 u14 14) u78 78),(R Z7740 u64 64),(R u65 Z126 65)⟩,⟨Z1148,(R (R Z5160 u14 14) u78 78),Z1148,Z1148⟩,⟨(R u40 Z1978 40),(R Z6294 u80 80),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2783,(R Z7162 u64 64),Z2783,Z2783⟩⟩,⟨⟨Z355,Z4747,Z355,Z355⟩,⟨Z1382,Z5296,Z1382,Z1382⟩,⟨Z2199,Z6534,Z2199,Z2199⟩,⟨(R (R (R Z3050 u107 107) u124 124) u127 127),Z7356,(R (R (R Z3050 u107 107) u124 124) u127 127),(R (R (R Z3050 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R Z564 u107 107),(R (R (R Z4913 u14 14) u78 78) u103 103),(R Z564 u107 107),(R Z564 u107 107)⟩,⟨(R u93 Z1493 93),(R Z5617 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2358 109),(R (R Z6792 u64 64) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3384,Z7494,Z3384,Z3384⟩⟩,⟨⟨(R Z803 u14 14),(R (R (R Z5067 u14 14) u78 78) u107 107),(R Z803 u14 14),(R Z803 u14 14)⟩,⟨Z1735,(R (R Z5817 u103 103) u107 107),Z1735,Z1735⟩,⟨(R u113 Z2557 113),(R Z6941 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3691,(R (R Z7638 u24 24) u88 88),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3773,(R (R Z7670 u24 24) u88 88),(R u65 Z23 65)⟩,⟨Z962,(R (R Z5106 u14 14) u78 78),Z962,Z962⟩,⟨(R u40 Z1819 40),Z5996,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2628,Z6999,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4184 u14 14) u78 78),Z7783,(R u65 Z227 65)⟩,⟨Z1254,Z5213,Z1254,Z1254⟩,⟨(R u40 Z2045 40),(R (R Z6356 u24 24) u88 88),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u40 Z2846 40),Z7246,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R u65 Z440 65),Z4779,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1414,(R Z5486 u103 103),Z1414,Z1414⟩,⟨(R u60 Z2256 60),Z6632,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3158,(R Z7402 u80 80),Z3158,Z3158⟩⟩,⟨⟨Z593,(R Z4969 u100 100),Z593,Z593⟩,⟨(R Z1552 u78 78),(R Z5667 u100 100),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u40 Z2453 40),(R (R Z6827 u24 24) u88 88),(R u40 Z2453 40),(R u40 Z2453 40)⟩,⟨Z3508,Z7522,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3874,Z7691,(R u1 Z43 1)⟩,⟨(R u20 Z1004 20),(R (R Z5125 u14 14) u78 78),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u40 Z1835 40),(R (R Z6124 u24 24) u88 88),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2726 113),Z7084,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z294 u78 78),Z4374,Z7840,(R Z294 u78 78)⟩,⟨Z1330,Z5238,Z1330,Z1330⟩,⟨Z2136,Z6442,Z2136,Z2136⟩,⟨(R u113 Z2934 113),(R Z7301 u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z501,(R Z4841 u103 103),Z501,Z501⟩,⟨(R u60 (R u20 Z1431 20) 60),(R (R Z5543 u100 100) u103 103),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u45 Z2302 45),(R Z6733 u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R (R (R Z7433 u24 24) u64 64) u80 80) u88 88),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5004 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1591 93),(R Z5725 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2509 113),Z6849,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3579,(R Z7565 u64 64),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4052 u14 14) u78 78),Z7721,(R u1 Z92 1)⟩,⟨(R Z1117 u24 24),(R (R Z5144 u14 14) u78 78),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1956,Z6212,Z1956,Z1956⟩,⟨Z2771,(R (R Z7115 u24 24) u88 88),Z2771,Z2771⟩⟩,⟨⟨Z331,Z4536,Z331,Z331⟩,⟨Z1357,(R Z5262 u107 107),Z1357,Z1357⟩,⟨Z2176,(R (R Z6482 u24 24) u88 88),Z2176,Z2176⟩,⟨(R Z2995 u124 124),Z7321,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z539,(R Z4881 u103 103),Z539,Z539⟩,⟨(R u29 Z1474 29),Z5589,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2325 109),Z6774,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3333,(R Z7459 u80 80),Z3333,Z3333⟩⟩,⟨⟨Z783,(R Z5042 u107 107),Z783,Z783⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5772 u100 100),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2528 49),(R Z6877 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3635,Z7592,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4151 u14 14) u78 78) u100 100),Z7752,(R u65 Z130 65)⟩,⟨(R Z1170 u24 24),(R (R (R (R Z5166 u14 14) u78 78) u103 103) u107 107),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1996,(R (R (R Z6304 u24 24) u80 80) u88 88),Z1996,Z1996⟩,⟨Z2787,Z7183,Z2787,Z2787⟩⟩,⟨⟨(R u40 Z362 40),(R (R Z4754 u14 14) u78 78),(R u40 Z362 40),(R u40 Z362 40)⟩,⟨Z1388,(R Z5425 u107 107),Z1388,Z1388⟩,⟨Z2211,Z6546,Z2211,Z2211⟩,⟨(R u60 Z3060 60),Z7364,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z570,(R (R Z4917 u14 14) u78 78),Z570,Z570⟩,⟨(R u93 Z1497 93),Z5621,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2382,Z6797,Z2382,Z2382⟩,⟨Z3417,(R (R Z7502 u24 24) u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5088 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1756,(R (R Z5826 u103 103) u107 107),Z1756,Z1756⟩,⟨(R u49 Z2587 49),Z6950,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3710,(R (R Z7643 u24 24) u88 88),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3829,(R (R Z7674 u24 24) u88 88),(R u65 Z27 65)⟩,⟨(R Z983 u84 84),(R (R Z5110 u14 14) u78 78),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u40 Z1823 40),Z6016,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u60 (R u20 Z2648 20) 60),Z7025,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨Z263,(R Z4222 u103 103),(R Z7790 u64 64),Z263⟩,⟨(R u93 Z1287 93),Z5217,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u40 Z2050 40),Z6378,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2868,Z7255,Z2868,Z2868⟩⟩,⟨⟨(R u65 Z452 65),Z4811,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u20 Z1418 20),Z5501,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u60 Z2262 60),Z6656,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7410 u64 64) u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z601,(R Z4973 u107 107),Z601,Z601⟩,⟨(R u29 Z1556 29),Z5675,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2482 u104 104),Z6832,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3536,Z7532,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3879,(R Z7696 u64 64),(R u65 Z63 65)⟩,⟨Z1042,(R (R (R Z5130 u14 14) u78 78) u103 103),Z1042,Z1042⟩,⟨Z1871,Z6146,Z1871,Z1871⟩,⟨Z2749,Z7089,Z2749,Z2749⟩⟩,⟨⟨(R Z299 u78 78),Z4422,(R Z7852 u64 64),(R Z299 u78 78)⟩,⟨Z1341,Z5242,Z1341,Z1341⟩,⟨Z2151,(R (R Z6456 u24 24) u88 88),Z2151,Z2151⟩,⟨(R u60 Z2958 60),(R (R Z7306 u64 64) u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z508 u78 78),Z4852,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1442,Z5554,Z1442,Z1442⟩,⟨(R u109 Z2313 109),(R Z6749 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3305,(R Z7444 u80 80),Z3305,Z3305⟩⟩,⟨⟨Z729,Z5008,Z729,Z729⟩,⟨Z1612,Z5733,Z1612,Z1612⟩,⟨(R u113 Z2513 113),Z6854,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3594,(R (R Z7572 u24 24) u88 88),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4123 u14 14) u78 78),Z7730,(R u1 Z102 1)⟩,⟨Z1131,(R (R (R Z5150 u14 14) u78 78) u100 100),Z1131,Z1131⟩,⟨Z1968,Z6242,Z1968,Z1968⟩,⟨Z2775,Z7132,Z2775,Z2775⟩⟩,⟨⟨Z343,(R (R Z4558 u100 100) u103 103),Z343,Z343⟩,⟨Z1368,(R Z5279 u107 107),Z1368,Z1368⟩,⟨Z2183,(R (R (R Z6490 u24 24) u64 64) u88 88),Z2183,Z2183⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z7336 u24 24) u88 88),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z546,(R (R Z4904 u14 14) u78 78),Z546,Z546⟩,⟨(R u93 Z1485 93),Z5601,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2330 45),(R Z6782 u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3351,(R Z7471 u80 80),Z3351,Z3351⟩⟩,⟨⟨Z787,(R (R Z5059 u14 14) u78 78),Z787,Z787⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5781 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2549 113),Z6907,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3642,Z7616,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R (R Z4159 u14 14) u78 78) u103 103),Z7757,(R u20 Z160 20)⟩,⟨Z1174,(R (R (R Z5172 u14 14) u78 78) u107 107),Z1174,Z1174⟩,⟨(R u40 Z2033 40),(R Z6314 u80 80),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u63 Z2807 63),(R Z7192 u80 80),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u40 Z371 40),(R (R (R Z4758 u14 14) u78 78) u100 100),(R u40 Z371 40),(R u40 Z371 40)⟩,⟨Z1394,(R Z5437 u107 107),Z1394,Z1394⟩,⟨Z2215,Z6560,Z2215,Z2215⟩,⟨(R u60 Z3067 60),Z7379,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z576,Z4926,Z576,Z576⟩,⟨(R u29 Z1501 29),(R Z5638 u107 107),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2386 45),Z6807,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3434,(R (R Z7507 u24 24) u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u20 Z894 20),(R (R (R Z5092 u14 14) u78 78) u100 100),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1762 u100 100),Z5848,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2591 49),(R (R Z6971 u24 24) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3729,(R (R Z7648 u24 24) u88 88),Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3756,(R (R Z7655 u24 24) u88 88),(R u1 Z8 1)⟩,⟨(R Z930 u84 84),(R (R Z5097 u14 14) u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1788,Z5974,Z1788,Z1788⟩,⟨(R u113 Z2612 113),(R (R Z6978 u24 24) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z188 u84 84),(R (R (R Z4167 u14 14) u78 78) u107 107),Z7776,(R Z188 u84 84)⟩,⟨Z1193,(R (R (R Z5179 u14 14) u78 78) u107 107),Z1193,Z1193⟩,⟨(R u40 Z2038 40),(R Z6332 u80 80),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R Z2836 u103 103),(R (R Z7203 u24 24) u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4763 u14 14) u78 78),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1407,(R Z5456 u103 103),Z1407,Z1407⟩,⟨Z2246,Z6580,Z2246,Z2246⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7387 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z581,Z4935,Z581,Z581⟩,⟨(R u29 Z1509 29),Z5654,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2397 45),(R (R Z6819 u24 24) u88 88),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3469,Z7512,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3860,(R (R Z7680 u24 24) u88 88),(R u65 Z32 65)⟩,⟨(R u20 Z991 20),(R (R (R Z5117 u14 14) u78 78) u100 100),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1828,(R (R Z6056 u24 24) u88 88),Z1828,Z1828⟩,⟨(R (R (R Z2679 u84 84) u100 100) u124 124),Z7054,(R (R (R Z2679 u84 84) u100 100) u124 124),(R (R (R Z2679 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z276,Z4322,Z7820,Z276⟩,⟨Z1307,(R Z5227 u103 103),Z1307,Z1307⟩,⟨(R u40 Z2056 40),Z6414,(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z7291 u64 64),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z479,Z4821,Z479,Z479⟩,⟨(R u20 Z1424 20),Z5527,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R (R (R Z2292 u100 100) u107 107) u124 124),Z6704,(R (R (R Z2292 u100 100) u107 107) u124 124),(R (R (R Z2292 u100 100) u107 107) u124 124)⟩,⟨Z3205,(R (R (R Z7425 u24 24) u80 80) u88 88),Z3205,Z3205⟩⟩,⟨⟨(R Z612 u80 80),Z4986,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1567 29),(R Z5693 u107 107),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6839,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3563,(R Z7538 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3884,(R Z7704 u64 64),(R u65 Z68 65)⟩,⟨(R u93 Z1082 93),(R (R Z5136 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1924,(R Z6174 u80 80),Z1924,Z1924⟩,⟨Z2760,(R (R Z7095 u24 24) u88 88),Z2760,Z2760⟩⟩,⟨⟨Z314,(R Z4490 u107 107),Z314,Z314⟩,⟨Z1348,Z5251,Z1348,Z1348⟩,⟨Z2159,(R (R Z6470 u24 24) u88 88),Z2159,Z2159⟩,⟨Z2982,Z7311,Z2982,Z2982⟩⟩,⟨⟨Z518,Z4869,Z518,Z518⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5564 u103 103),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2318 109),Z6757,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7450 u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z768,(R Z5021 u103 103),Z768,Z768⟩,⟨(R (R Z1632 u24 24) u64 64),(R Z5754 u100 100),(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u113 Z2518 113),(R Z6868 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3616,(R (R (R Z7577 u24 24) u64 64) u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4138 u14 14) u78 78),Z7736,(R u65 Z117 65)⟩,⟨(R Z1144 u88 88),(R (R (R Z5157 u14 14) u78 78) u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1974 u104 104),Z6270,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2780,Z7152,Z2780,Z2780⟩⟩,⟨⟨(R Z351 u103 103),Z4742,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1376,(R Z5290 u103 103),Z1376,Z1376⟩,⟨Z2188,Z6524,Z2188,Z2188⟩,⟨(R (R Z3047 u124 124) u127 127),Z7349,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z561 u107 107),(R (R Z4910 u14 14) u78 78),(R Z561 u107 107),(R Z561 u107 107)⟩,⟨(R u93 Z1490 93),(R Z5610 u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2337 45),(R Z6788 u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3375,(R (R Z7489 u24 24) u88 88),Z3375,Z3375⟩⟩,⟨⟨(R Z798 u14 14),(R (R Z5064 u14 14) u78 78),(R Z798 u14 14),(R Z798 u14 14)⟩,⟨Z1712,(R Z5802 u107 107),Z1712,Z1712⟩,⟨(R u113 Z2554 113),Z6923,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3684,(R (R Z7634 u24 24) u88 88),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3762,(R (R Z7667 u24 24) u88 88),(R u65 Z20 65)⟩,⟨Z934,(R (R Z5103 u14 14) u78 78),Z934,Z934⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z5990,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u113 Z2616 113),Z6988,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),(R (R Z4172 u14 14) u78 78),Z7780,(R (R Z193 u84 84) u100 100)⟩,⟨(R Z1198 u88 88),(R (R Z5188 u14 14) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u40 Z2042 40),(R Z6344 u80 80),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z2840,(R (R Z7227 u24 24) u88 88),Z2840,Z2840⟩⟩,⟨⟨(R u1 Z408 1),Z4772,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1411,(R Z5469 u100 100),Z1411,Z1411⟩,⟨Z2251,Z6594,Z2251,Z2251⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7399 u24 24) u80 80) u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z585,Z4961,Z585,Z585⟩,⟨(R u93 Z1531 93),(R Z5663 u100 100),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2435,(R (R Z6824 u24 24) u88 88),Z2435,Z2435⟩,⟨Z3495,Z7519,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3866,(R (R (R Z7686 u24 24) u64 64) u88 88),(R u1 Z37 1)⟩,⟨(R u20 Z998 20),(R (R (R Z5121 u14 14) u78 78) u107 107),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1832,Z6114,Z1832,Z1832⟩,⟨(R u113 Z2713 113),(R Z7073 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z286,Z4350,(R Z7832 u64 64),Z286⟩,⟨Z1323,Z5231,Z1323,Z1323⟩,⟨(R u109 Z2116 109),Z6426,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2927 113),(R Z7297 u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z495,Z4831,Z495,Z495⟩,⟨(R u60 (R u20 Z1428 20) 60),(R Z5536 u107 107),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u45 Z2298 45),Z6720,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3209,(R (R (R Z7430 u24 24) u80 80) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R Z616 u80 80),Z4997,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1581 93),(R (R Z5709 u100 100) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2506 113),Z6845,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3575,Z7555,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z87,(R (R Z3979 u14 14) u78 78),Z7716,Z87⟩,⟨Z1102,(R (R Z5141 u14 14) u78 78),Z1102,Z1102⟩,⟨(R u40 Z1937 40),(R (R Z6188 u24 24) u88 88),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2768,(R (R Z7111 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨Z322,Z4506,Z322,Z322⟩,⟨Z1354,Z5256,Z1354,Z1354⟩,⟨Z2170,(R (R Z6477 u24 24) u88 88),Z2170,Z2170⟩,⟨Z2992,Z7317,Z2992,Z2992⟩⟩,⟨⟨Z531,(R (R Z4877 u103 103) u107 107),Z531,Z531⟩,⟨(R u29 Z1469 29),(R Z5573 u107 107),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2322 109),Z6768,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3317,(R Z7456 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R Z774 u80 80),(R Z5032 u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1654 u88 88),(R (R Z5763 u100 100) u103 103),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2524 49),(R Z6873 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3620,Z7583,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4147 u14 14) u78 78),Z7748,(R u65 Z127 65)⟩,⟨Z1161,(R (R Z5161 u14 14) u78 78),Z1161,Z1161⟩,⟨(R u40 Z1983 40),(R Z6298 u80 80),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2784,Z7167,Z2784,Z2784⟩⟩,⟨⟨(R u40 Z357 40),Z4749,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1383,(R Z5298 u107 107),Z1383,Z1383⟩,⟨Z2204,Z6536,Z2204,Z2204⟩,⟨(R u60 Z3054 60),Z7357,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z565,(R (R Z4914 u14 14) u78 78),Z565,Z565⟩,⟨(R u93 Z1494 93),Z5618,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2360 109),Z6793,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3385,Z7495,Z3385,Z3385⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5068 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1736,(R Z5821 u103 103),Z1736,Z1736⟩,⟨(R u113 Z2558 113),(R (R Z6945 u64 64) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3692,(R (R Z7639 u24 24) u88 88),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3774,(R (R Z7671 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z979,(R (R (R Z5107 u14 14) u78 78) u103 103),Z979,Z979⟩,⟨Z1820,Z6004,Z1820,Z1820⟩,⟨(R u60 Z2645 60),Z7002,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u65 Z232 65),Z4198,Z7784,(R u65 Z232 65)⟩,⟨(R u29 Z1255 29),(R Z5214 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u40 Z2047 40),Z6360,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u40 Z2852 40),Z7248,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R u65 Z441 65),Z4782,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u20 Z1415 20),Z5489,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u60 Z2258 60),Z6636,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7404 u80 80),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z595,Z4970,Z595,Z595⟩,⟨Z1553,(R Z5670 u100 100),Z1553,Z1553⟩,⟨(R Z2458 u64 64),(R (R (R Z6828 u24 24) u64 64) u88 88),(R Z2458 u64 64),(R Z2458 u64 64)⟩,⟨Z3512,Z7524,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,Z7692,(R u1 Z44 1)⟩,⟨(R u20 Z1005 20),(R (R Z5127 u14 14) u78 78),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u40 Z1836 40),Z6134,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2731,Z7085,Z2731,Z2731⟩⟩,⟨⟨(R Z295 u78 78),Z4402,(R Z7842 u64 64),(R Z295 u78 78)⟩,⟨Z1335,(R Z5239 u103 103),Z1335,Z1335⟩,⟨Z2145,(R (R Z6450 u24 24) u88 88),Z2145,Z2145⟩,⟨(R u113 Z2939 113),(R Z7302 u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z505,Z4844,Z505,Z505⟩,⟨(R u60 Z1432 60),(R Z5546 u100 100),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2305 45),(R (R Z6736 u24 24) u88 88),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7435 u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5005,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1593 93),(R (R Z5726 u103 103) u107 107),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2510 113),Z6850,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3589,(R (R Z7567 u24 24) u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4066,(R Z7722 u64 64),(R u1 Z99 1)⟩,⟨(R Z1119 u24 24),(R (R Z5146 u14 14) u78 78),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1957,Z6224,Z1957,Z1957⟩,⟨Z2772,(R (R Z7116 u24 24) u88 88),Z2772,Z2772⟩⟩,⟨⟨Z332,Z4538,Z332,Z332⟩,⟨Z1358,Z5263,Z1358,Z1358⟩,⟨Z2177,(R (R Z6484 u24 24) u88 88),Z2177,Z2177⟩,⟨(R Z2996 u124 124),Z7325,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z541,Z4887,Z541,Z541⟩,⟨(R u29 Z1477 29),(R Z5590 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2326 109),Z6775,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3335,(R (R Z7460 u64 64) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z784,(R Z5043 u107 107),Z784,Z784⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5774 u100 100) u107 107),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2529 49),(R Z6886 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3637,Z7598,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z139,(R (R (R Z4152 u14 14) u78 78) u100 100),Z7754,Z139⟩,⟨(R Z1171 u24 24),(R (R (R Z5167 u14 14) u78 78) u103 103),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2003,(R Z6308 u80 80),Z2003,Z2003⟩,⟨(R u63 Z2795 63),(R Z7188 u80 80),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z364,(R (R Z4755 u14 14) u78 78),Z364,Z364⟩,⟨Z1389,Z5426,Z1389,Z1389⟩,⟨Z2212,Z6548,Z2212,Z2212⟩,⟨(R u60 Z3061 60),Z7365,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z571,(R (R Z4919 u14 14) u78 78),Z571,Z571⟩,⟨(R u93 Z1498 93),Z5623,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2383 45),Z6800,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3422,(R (R Z7503 u24 24) u88 88),Z3422,Z3422⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5089 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1759 u100 100),(R Z5828 u103 103),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u49 Z2588 49),Z6952,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3716,(R (R Z7645 u24 24) u88 88),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3830,(R (R Z7675 u24 24) u88 88),(R u65 Z28 65)⟩,⟨(R Z984 u84 84),(R (R Z5111 u14 14) u78 78),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u40 Z1824 40),Z6020,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R (R Z2675 u100 100) u124 124),(R Z7033 u64 64),(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩⟩,⟨⟨Z266,Z4234,(R Z7793 u64 64),Z266⟩,⟨(R u93 Z1292 93),Z5223,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u40 Z2052 40),Z6392,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z2871,Z7259,Z2871,Z2871⟩⟩,⟨⟨Z455,Z4814,Z455,Z455⟩,⟨(R u60 Z1420 60),Z5516,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2264,Z6660,Z2264,Z2264⟩,⟨(R Z3183 u61 61),(R (R (R Z7411 u24 24) u80 80) u88 88),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z605,Z4974,Z605,Z605⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5678,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6833,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3538,Z7533,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3880,Z7698,(R u65 Z64 65)⟩,⟨(R u29 Z1044 29),(R (R Z5131 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z1873 45),Z6154,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2750,Z7090,Z2750,Z2750⟩⟩,⟨⟨Z300,Z4450,Z300,Z300⟩,⟨Z1342,Z5245,Z1342,Z1342⟩,⟨Z2152,(R (R Z6458 u24 24) u88 88),Z2152,Z2152⟩,⟨(R u60 Z2959 60),Z7307,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z509,Z4854,Z509,Z509⟩,⟨Z1445,(R Z5559 u103 103),Z1445,Z1445⟩,⟨(R u109 Z2314 109),(R (R Z6752 u24 24) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3306,(R Z7446 u80 80),Z3306,Z3306⟩⟩,⟨⟨Z747,Z5010,Z747,Z747⟩,⟨(R (R Z1628 u24 24) u64 64),Z5736,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2514 113),(R Z6855 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3596,(R (R Z7573 u24 24) u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4124 u14 14) u78 78),(R Z7731 u64 64),(R u1 Z103 1)⟩,⟨Z1139,(R (R (R (R Z5151 u14 14) u78 78) u100 100) u107 107),Z1139,Z1139⟩,⟨Z1969,(R (R Z6246 u24 24) u88 88),Z1969,Z1969⟩,⟨Z2776,Z7138,Z2776,Z2776⟩⟩,⟨⟨Z347,(R Z4630 u103 103),Z347,Z347⟩,⟨Z1369,Z5280,Z1369,Z1369⟩,⟨Z2184,(R (R (R Z6492 u24 24) u64 64) u88 88),Z2184,Z2184⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z7337 u24 24) u88 88),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z550,(R (R Z4906 u14 14) u78 78),Z550,Z550⟩,⟨(R u93 Z1486 93),(R Z5602 u107 107),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2331 45),(R Z6783 u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3352,(R (R Z7473 u64 64) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z794,(R (R Z5060 u14 14) u78 78),Z794,Z794⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5791 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2550 113),Z6908,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3644,Z7618,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R (R Z4160 u14 14) u78 78) u103 103),(R Z7758 u64 64),(R u20 Z161 20)⟩,⟨Z1186,(R (R Z5173 u14 14) u78 78),Z1186,Z1186⟩,⟨(R u40 Z2034 40),(R Z6316 u80 80),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z2817,(R Z7193 u80 80),Z2817,Z2817⟩⟩,⟨⟨Z380,(R (R Z4759 u14 14) u78 78),Z380,Z380⟩,⟨Z1395,Z5438,Z1395,Z1395⟩,⟨Z2242,Z6564,Z2242,Z2242⟩,⟨(R u60 Z3068 60),Z7381,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z577,(R Z4927 u100 100),Z577,Z577⟩,⟨(R u29 Z1502 29),Z5643,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2393 45),Z6812,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3460,(R (R Z7508 u24 24) u88 88),Z3460,Z3460⟩⟩,⟨⟨Z908,(R (R Z5093 u14 14) u78 78),Z908,Z908⟩,⟨Z1763,Z5864,Z1763,Z1763⟩,⟨(R u113 Z2602 113),(R (R Z6972 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3733,(R (R Z7649 u24 24) u88 88),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3758,(R (R Z7656 u24 24) u88 88),(R u1 Z12 1)⟩,⟨(R Z931 u84 84),(R (R Z5098 u14 14) u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1789,Z5978,Z1789,Z1789⟩,⟨(R u113 Z2613 113),(R (R Z6979 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R (R (R Z4168 u14 14) u78 78) u107 107),Z7777,(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1195 u88 88),(R (R (R Z5181 u14 14) u78 78) u107 107),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u40 Z2039 40),(R Z6334 u80 80),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R (R Z2837 u103 103) u127 127),Z7205,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4764 u14 14) u78 78),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1408,(R Z5458 u107 107),Z1408,Z1408⟩,⟨(R u60 Z2248 60),Z6584,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3076 60),Z7395,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨Z582,Z4952,Z582,Z582⟩,⟨(R u93 Z1527 93),Z5656,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z6820 u24 24) u88 88),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3470,Z7513,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,(R (R Z7682 u24 24) u88 88),(R u65 Z34 65)⟩,⟨(R u20 Z992 20),(R (R Z5118 u14 14) u78 78),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u40 Z1829 40),Z6080,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R (R (R Z2680 u84 84) u100 100) u124 124),(R (R Z7056 u24 24) u88 88),(R (R (R Z2680 u84 84) u100 100) u124 124),(R (R (R Z2680 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z277,Z4326,Z7821,Z277⟩,⟨Z1316,Z5228,Z1316,Z1316⟩,⟨Z2083,Z6416,Z2083,Z2083⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z7293 u80 80),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z483,Z4822,Z483,Z483⟩,⟨Z1425,Z5533,Z1425,Z1425⟩,⟨(R (R (R Z2293 u100 100) u107 107) u124 124),Z6714,(R (R (R Z2293 u100 100) u107 107) u124 124),(R (R (R Z2293 u100 100) u107 107) u124 124)⟩,⟨Z3206,(R (R (R Z7427 u24 24) u80 80) u88 88),Z3206,Z3206⟩⟩,⟨⟨(R Z613 u80 80),Z4991,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5694 u107 107),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2490 49),Z6841,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3564,Z7546,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3885,Z7712,(R u65 Z69 65)⟩,⟨(R u93 Z1083 93),(R (R (R Z5138 u14 14) u78 78) u100 100),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u40 Z1925 40),Z6180,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2762,(R (R Z7107 u24 24) u88 88),Z2762,Z2762⟩⟩,⟨⟨Z317,Z4494,Z317,Z317⟩,⟨Z1349,(R Z5252 u107 107),Z1349,Z1349⟩,⟨Z2164,(R (R Z6472 u24 24) u88 88),Z2164,Z2164⟩,⟨Z2989,Z7313,Z2989,Z2989⟩⟩,⟨⟨Z519,Z4872,Z519,Z519⟩,⟨(R (R Z1464 u84 84) u124 124),Z5567,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2319 109),Z6758,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3314 u127 127),(R (R Z7452 u64 64) u80 80),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R Z771 u80 80),Z5025,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1639,(R Z5756 u100 100),Z1639,Z1639⟩,⟨(R u113 Z2519 113),Z6869,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3617,Z7579,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4140 u14 14) u78 78),Z7738,(R u65 Z118 65)⟩,⟨(R Z1145 u88 88),(R (R Z5158 u14 14) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1975,Z6278,Z1975,Z1975⟩,⟨Z2781,Z7154,Z2781,Z2781⟩⟩,⟨⟨(R Z352 u103 103),(R Z4743 u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1380,(R Z5292 u107 107),Z1380,Z1380⟩,⟨Z2197,Z6528,Z2197,Z2197⟩,⟨(R (R (R Z3048 u107 107) u124 124) u127 127),Z7353,(R (R (R Z3048 u107 107) u124 124) u127 127),(R (R (R Z3048 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R Z562 u107 107),(R (R (R Z4911 u14 14) u78 78) u100 100),(R Z562 u107 107),(R Z562 u107 107)⟩,⟨(R u93 Z1491 93),(R Z5612 u100 100),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2356 109),(R Z6789 u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3376,Z7490,Z3376,Z3376⟩⟩,⟨⟨(R Z799 u14 14),(R (R (R Z5065 u14 14) u78 78) u103 103),(R Z799 u14 14),(R Z799 u14 14)⟩,⟨Z1723,Z5807,Z1723,Z1723⟩,⟨(R u113 Z2555 113),(R Z6932 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3689,(R (R Z7636 u24 24) u88 88),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R (R Z7668 u24 24) u88 88),(R u65 Z21 65)⟩,⟨Z936,(R (R Z5104 u14 14) u78 78),Z936,Z936⟩,⟨(R (R Z1815 u100 100) u107 107),Z5992,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u113 Z2617 113),Z6990,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4174 u14 14) u78 78),(R Z7781 u64 64),(R u1 Z195 1)⟩,⟨(R Z1199 u88 88),Z5210,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u40 Z2043 40),Z6350,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨Z2841,(R (R Z7232 u24 24) u88 88),Z2841,Z2841⟩⟩,⟨⟨(R u1 Z420 1),Z4773,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1412,Z5476,Z1412,Z1412⟩,⟨(R u60 Z2252 60),Z6596,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7400 u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z588,Z4964,Z588,Z588⟩,⟨(R u93 Z1533 93),(R (R Z5664 u100 100) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u40 Z2446 40),(R (R Z6825 u24 24) u88 88),(R u40 Z2446 40),(R u40 Z2446 40)⟩,⟨Z3498,Z7520,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,(R (R (R Z7687 u24 24) u64 64) u88 88),(R u1 Z40 1)⟩,⟨(R u20 Z999 20),(R (R Z5122 u14 14) u78 78),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1833,Z6118,Z1833,Z1833⟩,⟨(R u113 Z2714 113),Z7082,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z289,Z4362,Z7838,Z289⟩,⟨Z1327,Z5233,Z1327,Z1327⟩,⟨(R u109 Z2128 109),Z6434,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2928 113),(R Z7298 u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z499,Z4833,Z499,Z499⟩,⟨(R u60 Z1429 60),Z5537,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2299 45),Z6722,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R Z7431 u24 24) u80 80) u88 88),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z617 u80 80),Z5000,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1582 93),(R Z5717 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2507 113),Z6846,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3577,Z7562,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3980 u14 14) u78 78),Z7718,(R u1 Z90 1)⟩,⟨Z1114,(R (R (R Z5142 u14 14) u78 78) u107 107),Z1114,Z1114⟩,⟨(R u40 Z1940 40),Z6192,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2769,(R (R Z7113 u24 24) u88 88),Z2769,Z2769⟩⟩,⟨⟨Z328,(R Z4522 u103 103),Z328,Z328⟩,⟨Z1355,(R Z5260 u103 103),Z1355,Z1355⟩,⟨Z2174,(R (R Z6478 u24 24) u88 88),Z2174,Z2174⟩,⟨(R Z2993 u124 124),Z7318,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z533,(R Z4878 u103 103),Z533,Z533⟩,⟨(R u29 Z1470 29),Z5577,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2323 109),Z6769,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3323,(R Z7457 u80 80),Z3323,Z3323⟩⟩,⟨⟨Z776,(R Z5034 u103 103),Z776,Z776⟩,⟨(R Z1655 u80 80),(R (R Z5764 u100 100) u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2525 49),Z6874,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3632,Z7585,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4148 u14 14) u78 78),Z7749,(R u65 Z128 65)⟩,⟨Z1167,(R (R Z5163 u14 14) u78 78),Z1167,Z1167⟩,⟨(R u40 Z1984 40),(R Z6300 u80 80),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2785,Z7174,Z2785,Z2785⟩⟩,⟨⟨Z358,(R (R Z4751 u14 14) u78 78),Z358,Z358⟩,⟨Z1384,Z5303,Z1384,Z1384⟩,⟨Z2209,Z6542,Z2209,Z2209⟩,⟨(R u60 Z3055 60),Z7360,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z566,(R (R (R Z4915 u14 14) u78 78) u107 107),Z566,Z566⟩,⟨(R u93 Z1495 93),(R Z5619 u107 107),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2361 109),(R (R Z6794 u24 24) u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3386,Z7498,Z3386,Z3386⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5069 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1737,(R (R Z5823 u103 103) u107 107),Z1737,Z1737⟩,⟨(R u49 Z2578 49),(R (R Z6947 u24 24) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3707,(R (R Z7640 u24 24) u88 88),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3813,(R (R (R Z7672 u24 24) u64 64) u88 88),(R u65 Z25 65)⟩,⟨Z980,(R (R Z5108 u14 14) u78 78),Z980,Z980⟩,⟨Z1821,Z6006,Z1821,Z1821⟩,⟨(R u60 (R u20 Z2646 20) 60),Z7004,(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩⟩,⟨⟨(R u65 Z233 65),Z4202,Z7785,(R u65 Z233 65)⟩,⟨(R u93 Z1281 93),Z5215,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u40 Z2048 40),Z6366,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R (R Z2862 u24 24) u64 64),Z7251,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z446 65),Z4804,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1416,(R Z5494 u107 107),Z1416,Z1416⟩,⟨(R u60 Z2259 60),Z6644,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7405 u80 80),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z599,(R Z4971 u103 103),Z599,Z599⟩,⟨(R u29 Z1554 29),Z5673,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2467,Z6829,Z2467,Z2467⟩,⟨Z3528,Z7525,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3876,Z7693,(R u1 Z45 1)⟩,⟨(R u20 Z1009 20),(R (R (R Z5128 u14 14) u78 78) u100 100),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u40 Z1837 40),Z6136,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2734,Z7086,Z2734,Z2734⟩⟩,⟨⟨(R Z297 u78 78),Z4404,Z7849,(R Z297 u78 78)⟩,⟨Z1336,Z5240,Z1336,Z1336⟩,⟨Z2146,(R (R Z6452 u24 24) u88 88),Z2146,Z2146⟩,⟨Z2942,(R Z7303 u80 80),Z2942,Z2942⟩⟩,⟨⟨(R Z506 u78 78),Z4850,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u60 (R u20 Z1433 20) 60),(R Z5549 u100 100),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u45 Z2306 45),Z6741,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7437 u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5006 u107 107),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1604 u127 127),(R Z5727 u103 103),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2511 113),Z6851,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3591,(R (R Z7568 u24 24) u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4077,Z7723,(R u1 Z100 1)⟩,⟨Z1127,(R (R (R Z5148 u14 14) u78 78) u100 100),Z1127,Z1127⟩,⟨Z1960,(R Z6234 u80 80),Z1960,Z1960⟩,⟨Z2773,(R (R (R Z7117 u24 24) u64 64) u88 88),Z2773,Z2773⟩⟩,⟨⟨Z334,Z4546,Z334,Z334⟩,⟨Z1359,(R (R Z5269 u100 100) u103 103),Z1359,Z1359⟩,⟨Z2178,(R (R Z6486 u24 24) u88 88),Z2178,Z2178⟩,⟨(R Z2998 u124 124),(R (R Z7333 u24 24) u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z543,Z4896,Z543,Z543⟩,⟨(R (R u29 Z1483 29) u61 61),Z5593,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2328 109),Z6777,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3339,(R Z7468 u80 80),Z3339,Z3339⟩⟩,⟨⟨Z785,Z5047,Z785,Z785⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5777 u100 100) u107 107),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),Z6887,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3639,Z7599,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4156 u14 14) u78 78),Z7755,Z141⟩,⟨(R Z1172 u24 24),(R (R (R Z5168 u14 14) u78 78) u103 103),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u40 Z2031 40),(R Z6310 u80 80),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u63 Z2796 63),(R (R (R Z7190 u24 24) u80 80) u88 88),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u40 Z366 40),(R (R Z4756 u14 14) u78 78),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1391,Z5432,Z1391,Z1391⟩,⟨Z2213,Z6552,Z2213,Z2213⟩,⟨(R u60 Z3062 60),Z7368,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z572,Z4923,Z572,Z572⟩,⟨(R u93 Z1499 93),(R Z5627 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2384 45),Z6803,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3424,(R (R Z7505 u24 24) u88 88),Z3424,Z3424⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5090 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1760 u100 100),(R Z5838 u107 107),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u49 Z2589 49),Z6953,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3719,(R (R Z7646 u24 24) u88 88),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3854,(R (R Z7676 u24 24) u88 88),(R u65 Z29 65)⟩,⟨(R Z985 u84 84),(R (R Z5113 u14 14) u78 78),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u40 Z1825 40),Z6024,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z7036 u64 64),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R Z269 u14 14),Z4246,Z7794,(R Z269 u14 14)⟩,⟨(R u93 Z1293 93),Z5224,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u40 Z2053 40),(R (R Z6402 u24 24) u88 88),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z2877,Z7260,Z2877,Z2877⟩⟩,⟨⟨Z459,Z4815,Z459,Z459⟩,⟨(R u20 Z1421 20),Z5521,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2281,Z6680,Z2281,Z2281⟩,⟨Z3195,(R Z7413 u80 80),Z3195,Z3195⟩⟩,⟨⟨Z606,Z4977,Z606,Z606⟩,⟨(R u29 Z1564 29),(R (R Z5681 u103 103) u107 107),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2484 u80 80),Z6834,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3540,Z7535,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,Z7699,(R u65 Z65 65)⟩,⟨(R u93 Z1070 93),(R (R (R Z5132 u14 14) u78 78) u107 107),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1905 109),Z6156,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2754,Z7091,Z2754,Z2754⟩⟩,⟨⟨Z308,Z4454,Z308,Z308⟩,⟨Z1344,(R Z5248 u100 100),Z1344,Z1344⟩,⟨Z2156,(R (R Z6460 u24 24) u88 88),Z2156,Z2156⟩,⟨(R u60 Z2962 60),(R (R Z7308 u24 24) u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4860 u100 100) u103 103),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1451,(R (R Z5560 u103 103) u107 107),Z1451,Z1451⟩,⟨(R u109 Z2315 109),Z6753,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3310,(R Z7447 u80 80),Z3310,Z3310⟩⟩,⟨⟨Z748,(R (R Z5013 u100 100) u103 103),Z748,Z748⟩,⟨(R Z1629 u64 64),(R Z5738 u107 107),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2515 113),Z6863,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3613,(R (R Z7574 u24 24) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4130 u14 14) u78 78),(R Z7732 u64 64),(R u1 Z104 1)⟩,⟨Z1140,(R (R (R Z5152 u14 14) u78 78) u100 100),Z1140,Z1140⟩,⟨(R Z1971 u104 104),(R (R Z6248 u24 24) u88 88),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2777,Z7139,Z2777,Z2777⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4733 u14 14) u78 78),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1370,(R (R Z5286 u103 103) u107 107),Z1370,Z1370⟩,⟨Z2185,Z6496,Z2185,Z2185⟩,⟨(R u60 Z3009 60),(R (R Z7339 u24 24) u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z555,(R (R Z4907 u14 14) u78 78),Z555,Z555⟩,⟨(R u93 Z1487 93),Z5603,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2332 45),(R Z6784 u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3359,(R Z7474 u80 80),Z3359,Z3359⟩⟩,⟨⟨Z795,(R (R Z5061 u14 14) u78 78),Z795,Z795⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5792 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2551 113),Z6918,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3645,Z7620,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4162 u14 14) u78 78),Z7766,Z163⟩,⟨Z1187,(R (R Z5174 u14 14) u78 78),Z1187,Z1187⟩,⟨(R u40 Z2035 40),(R Z6322 u80 80),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2820,(R Z7195 u80 80),Z2820,Z2820⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R (R Z4760 u14 14) u78 78) u103 103),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1396,Z5439,Z1396,Z1396⟩,⟨Z2243,Z6574,Z2243,Z2243⟩,⟨(R u60 Z3072 60),Z7383,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z578,(R Z4929 u103 103),Z578,Z578⟩,⟨(R u29 Z1504 29),Z5645,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6813,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3463,(R (R Z7509 u24 24) u88 88),Z3463,Z3463⟩⟩,⟨⟨Z926,(R (R (R Z5094 u14 14) u78 78) u103 103),Z926,Z926⟩,⟨Z1770,Z5962,Z1770,Z1770⟩,⟨(R u113 Z2603 113),(R (R Z6973 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3735,(R (R Z7650 u24 24) u88 88),Z3735,Z3735⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33628 ok33628)
