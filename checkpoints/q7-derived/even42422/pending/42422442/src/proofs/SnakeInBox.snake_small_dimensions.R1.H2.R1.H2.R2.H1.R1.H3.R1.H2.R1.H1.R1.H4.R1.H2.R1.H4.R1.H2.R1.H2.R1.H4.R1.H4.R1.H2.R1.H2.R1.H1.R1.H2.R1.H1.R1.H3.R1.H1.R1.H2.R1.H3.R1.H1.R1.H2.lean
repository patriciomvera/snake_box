import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s22638 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954846693550620696) (lf 57349) (lf 57349)) (node (lf 12148170899) (lf 105558888267840) (lf 12148170899) (lf 12148170899)) (node (lf 5973401685) (lf 891794094777827348) (lf 5973401685) (lf 5973401685)) (lf 7986913337)) (node (node (lf 95117487743109) (lf 783709903817916440) (lf 95117487743109) (lf 95117487743109)) (node (lf 12953526455) (lf 137999849668640) (lf 12953526455) (lf 12953526455)) (node (lf 12986944728738600517664) (lf 135247849619488) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3211553)) (node (node (lf 18143619768341) (lf 105565330604086) (lf 18143619768341) (lf 18143619768341)) (node (lf 140750441922744) (lf 1130533264412213352) (lf 140750441922744) (lf 140750441922744)) (node (lf 1908841) (lf 140753326932036) (lf 1908841) (lf 1908841)) (lf 3514795)) (node (node (lf 12282290311) (lf 1080958476085739564) (lf 12282290311) (lf 12282290311)) (node (lf 7315497029) (lf 1062950674377408520) (lf 7315497029) (lf 7315497029)) (lf 1974385) (lf 14228676692))) (node (node (node (lf 7158066364012550996100) (lf 94567664304172) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 134702859493557) (lf 131948912230478) (lf 134702859493557) (lf 134702859493557)) (node (lf 123159866671304) (lf 8781695095570539806740) (lf 123159866671304) (lf 123159866671304)) (lf 2056427)) (node (node (lf 9731956871) (lf 8855301930079440338968) (lf 9731956871) (lf 9731956871)) (node (lf 1548467) (lf 1130504672680280102) (lf 1548467) (lf 1548467)) (node (lf 1925351) (lf 140753998102560) (lf 1925351) (lf 1925351)) (lf 3178801)) (node (node (lf 48932092846089) (lf 138551351017536) (lf 48932092846089) (lf 48932092846089)) (node (lf 97926681115943859833552900) (lf 140754334695542) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906726059) (lf 9076870068527682142312) (lf 15906726059) (lf 15906726059)) (lf 3342703)) (node (node (lf 11745468587) (lf 7822320302841473335342) (lf 11745468587) (lf 11745468587)) (node (lf 7583948877) (lf 1107994367903711240) (lf 7583948877) (lf 7583948877)) (lf 132507124990184) (lf 864785697394393132))) (node (node (node (lf 2617319431) (lf 1080973871396290632) (lf 2617319431) (lf 2617319431)) (node (lf 65424633258023) (lf 138001997414408) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827027) (lf 1062931982679670806) (lf 1827027) (lf 1827027)) (lf 210014103650366)) (node (node (lf 14161191059) (lf 98967589650476) (lf 14161191059) (lf 14161191059)) (node (lf 8389107757) (lf 138004682096688) (lf 8389107757) (lf 8389107757)) (node (lf 7315693605) (lf 891803990382641190) (lf 7315693605) (lf 7315693605)) (lf 3522881)) (node (node (lf 122058542596238) (lf 15033172046) (lf 122058542596238) (lf 122058542596238)) (node (lf 5973286983) (lf 82467935666184) (lf 5973286983) (lf 5973286983)) (lf 132507057873101) (lf 3359103)) (node (node (lf 846771849111306380) (lf 8265006135112823734324) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1089987672217763986) (lf 1107962482066194444) (lf 1089987672217763986) (lf 1089987672217763986)) (lf 8389566517) (lf 1080971124630487086))) (node (node (node (lf 9740205143286557491204) (lf 105563317338136) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 9076653869361651826838) (lf 1130485979774369812) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980386013) (lf 140748628738080) (lf 16980386013) (lf 16980386013)) (lf 3482023)) (node (node (lf 954846693886673028) (lf 11677581358) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1581247) (lf 138004682096708) (lf 1581247) (lf 1581247)) (node (lf 7449927751) (lf 891813885987291192) (lf 7449927751) (lf 7449927751)) (lf 3293521)) (node (node (lf 11611185285) (lf 8855220876281263800364) (lf 11611185285) (lf 11611185285)) (node (lf 128107668906183) (lf 891802890870751240) (lf 128107668906183) (lf 128107668906183)) (lf 9298226494919463764140) (lf 11677491246)) (node (node (lf 131403384938639) (lf 864791189785149494) (lf 131403384938639) (lf 131403384938639)) (node (lf 990910679573217428) (lf 747678904554356756) (lf 990910679573217428) (lf 990910679573217428)) (lf 2023543) (lf 1080976073842098252)))) (node (node (node (node (lf 1106053) (lf 12080775220) (lf 1106053) (lf 1106053)) (node (lf 16308920467) (lf 8265096213702441074752) (lf 16308920467) (lf 16308920467)) (node (lf 5973401673) (lf 1098959680723877908) (lf 5973401673) (lf 5973401673)) (lf 7852597337)) (node (node (lf 774698310208405636) (lf 7379508360984463310872) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 106115288703129) (lf 1130494776941264932) (lf 106115288703129) (lf 106115288703129)) (node (lf 1153045214564942040) (lf 140750776483872) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3195173)) (node (node (lf 18143619768329) (lf 116560447045686) (lf 18143619768329) (lf 18143619768329)) (node (lf 614467) (lf 140754334580840) (lf 614467) (lf 614467)) (node (lf 16175145191) (lf 1153040265150922822) (lf 16175145191) (lf 16175145191)) (lf 3309923)) (node (node (lf 8486322024707295297670) (lf 7379508373079091216430) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129757137707210) (lf 118753161936904) (lf 129757137707210) (lf 129757137707210)) (lf 62129856913457) (lf 15033720928))) (node (node (node (lf 4630585349) (lf 95667175931950) (lf 4630585349) (lf 4630585349)) (node (lf 134702322458773) (lf 9298239993616737894484) (lf 134702322458773) (lf 134702322458773)) (node (lf 1008925627771322520) (lf 1153051256911921172) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 1711436585126035516)) (node (node (lf 11745222791) (lf 8855355973274968883224) (lf 11745222791) (lf 11745222791)) (node (lf 1564843) (lf 1130531060959739942) (lf 1564843) (lf 1564843)) (node (lf 1990891) (lf 891802890870849572) (lf 1990891) (lf 1990891)) (lf 3391797)) (node (node (lf 119309428007061) (lf 13422477384) (lf 119309428007061) (lf 119309428007061)) (node (lf 98531217785703672605851654) (lf 828743699054886920) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9224444023324234301610) (lf 1153055660864077932) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3375481)) (node (node (lf 15772016811) (lf 1008901980485697582) (lf 15772016811) (lf 15772016811)) (node (lf 6510190665) (lf 1062977062656868360) (lf 6510190665) (lf 6510190665)) (lf 1990771) (lf 918841537910636588))) (node (node (node (lf 2617434119) (lf 1080976070419546188) (lf 2617434119) (lf 2617434119)) (node (lf 93696104730989123407855638) (lf 138004682096648) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056403) (lf 140747555242006) (lf 2056403) (lf 2056403)) (lf 141304224555201)) (node (node (lf 1220629) (lf 112161729380396) (lf 1220629) (lf 1220629)) (node (lf 12685058221) (lf 138001057873976) (lf 12685058221) (lf 12685058221)) (node (lf 15906709733) (lf 1071957873766367280) (lf 15906709733) (lf 15906709733)) (lf 3227973)) (node (node (lf 1297089473536073752) (lf 123159530176596) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 48933166964745) (lf 140747554865160) (lf 48933166964745) (lf 48933166964745)) (lf 139104396091621) (lf 3473791)) (node (node (lf 1062952877763625100) (lf 8855337974269622157364) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 64327403610181) (lf 1153052355886694412) (lf 64327403610181) (lf 64327403610181)) (lf 139104664576213) (lf 98966985949236))) (node (node (node (lf 80396297311661228071944203) (lf 116558433779736) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 31339772813337) (lf 1130512368053829652) (lf 31339772813337) (lf 31339772813337)) (node (lf 1826911) (lf 127550328537120) (lf 1826911) (lf 1826911)) (lf 3227913)) (node (node (lf 954862087250813060) (lf 131953073193006) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1581121) (lf 1130522267014070342) (lf 1581121) (lf 1581121)) (node (lf 6912794663) (lf 1153056756886061112) (lf 6912794663) (lf 6912794663)) (lf 3408215)) (node (node (lf 15369281669) (lf 8264952087519248678956) (lf 15369281669) (lf 15369281669)) (node (lf 127557845983430) (lf 891803990382395400) (lf 127557845983430) (lf 127557845983430)) (lf 7584210991) (lf 12885450816)) (node (node (lf 1071961176664260750) (lf 918834385313693750) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48934106488855) (lf 891794094777696276) (lf 48934106488855) (lf 48934106488855)) (lf 974935) (lf 138551552344142)))) (node (node (node (node (lf 1597573) (lf 13691387980) (lf 1597573) (lf 1597573)) (node (lf 64325255864341) (lf 8855446067257749012544) (lf 64325255864341) (lf 64325255864341)) (node (lf 5973385289) (lf 8707691946493453205524) (lf 5973385289) (lf 5973385289)) (lf 1693418338862825560)) (node (node (lf 918828891447050372) (lf 7084369463003828371480) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 516157) (lf 1130522264732368932) (lf 516157) (lf 516157)) (node (lf 843877) (lf 1108013059601661984) (lf 843877) (lf 843877)) (lf 3162407)) (node (node (lf 31338296188949) (lf 138550679928886) (lf 31338296188949) (lf 31338296188949)) (node (lf 1728707) (lf 140754334613612) (lf 1728707) (lf 1728707)) (node (lf 15638241481) (lf 9076870049835984470086) (lf 15638241481) (lf 15638241481)) (lf 3309929)) (node (node (lf 15637880997) (lf 9297969756748374245422) (lf 15637880997) (lf 15637880997)) (node (lf 129757137707148) (lf 134148203773960) (lf 129757137707148) (lf 129757137707148)) (lf 7584194609) (lf 16107044931))) (node (node (node (lf 4630683653) (lf 1135006071808557108) (lf 4630683653) (lf 4630683653)) (node (lf 9002839869819446395028) (lf 137998775795720) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 778323) (lf 1153056754470141972) (lf 778323) (lf 778323)) (lf 141304224653533)) (node (node (lf 9731948684) (lf 1080947480969461784) (lf 9731948684) (lf 9731948684)) (node (lf 2056363) (lf 1130538757541249062) (lf 2056363) (lf 2056363)) (node (lf 1990819) (lf 1071946878650023972) (lf 1990819) (lf 1990819)) (lf 3391803)) (node (node (lf 118759605084308) (lf 13690847308) (lf 118759605084308) (lf 118759605084308)) (node (lf 1035937878814244998) (lf 1044916484389896200) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 68727060930637) (lf 1153056760912593012) (lf 68727060930637) (lf 68727060930637)) (lf 3187075)) (node (node (lf 33538393350181) (lf 7084369478396991160372) (lf 33538393350181) (lf 33538393350181)) (node (lf 1513271053890732104) (lf 1071986461069115400) (lf 1513271053890732104) (lf 1513271053890732104)) (lf 16443662547) (lf 1135001675037114412))) (node (node (node (lf 11208351879) (lf 138548129792078) (lf 11208351879) (lf 11208351879)) (node (lf 101717107859607) (lf 17181925384) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321749) (lf 9076861016248450646038) (lf 6510321749) (lf 6510321749)) (lf 141304157438144)) (node (node (lf 99516071190675) (lf 123156845821996) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362592311) (lf 1130534360702631992) (lf 4362592311) (lf 4362592311)) (node (lf 15906676901) (lf 1071984262045827120) (lf 15906676901) (lf 15906676901)) (lf 3162439)) (node (node (lf 1368227) (lf 16107044950) (lf 1368227) (lf 1368227)) (node (lf 4899512329) (lf 108856349032456) (lf 4899512329) (lf 4899512329)) (lf 139104396091565) (lf 1179715)) (node (node (lf 61026184060967) (lf 8265060178308352278580) (lf 61026184060967) (lf 61026184060967)) (node (lf 64327135043605) (lf 9076861011850404134926) (lf 64327135043605) (lf 64327135043605)) (lf 139104664461493) (lf 1008906383028650038))) (node (node (node (lf 11476787339) (lf 138548666662936) (lf 11476787339) (lf 11476787339)) (node (lf 3825655833) (lf 140754333892628) (lf 3825655833) (lf 3825655833)) (node (lf 6376054863) (lf 17180262432) (lf 6376054863) (lf 6376054863)) (lf 3440907)) (node (node (lf 10256632912558071889926) (lf 109963242962996) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11806208975238779568160) (lf 1130537660177088582) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15638257831) (lf 1071965570347876420) (lf 15638257831) (lf 15638257831)) (lf 3391835)) (node (node (lf 1368103) (lf 864785691690139692) (lf 1368103) (lf 1368103)) (node (lf 5302231115) (lf 127550328537096) (lf 5302231115) (lf 5302231115)) (lf 132507192090799) (lf 13691543628)) (node (node (lf 62126769446959) (lf 1080963973643943990) (lf 62126769446959) (lf 62126769446959)) (node (lf 103367511432038939215151174) (lf 1107966880112705556) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16577872102) (lf 1135030262339436640)))) (node (node (node (node (lf 1204363) (lf 15033565280) (lf 1204363) (lf 1204363)) (node (lf 101716973740197) (lf 1008918473160114252) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709622493385) (lf 891794094777991188) (lf 123709622493385) (lf 123709622493385)) (lf 1693418338057388088)) (node (node (lf 1216014783430647818) (lf 864774696573861912) (lf 1216014783430647818) (lf 1216014783430647818)) (node (lf 516123) (lf 1130537657895387172) (lf 516123) (lf 516123)) (node (lf 1925349) (lf 1108016358136594464) (lf 1925349) (lf 1925349)) (lf 3391789)) (node (node (lf 48932092846101) (lf 116561118134336) (lf 48932092846101) (lf 48932092846101)) (node (lf 97926681115943860034904130) (lf 140754334629998) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7449976939) (lf 1153055659521900632) (lf 7449976939) (lf 7449976939)) (lf 3244397)) (node (node (lf 15570763942) (lf 864786791201767470) (lf 15570763942) (lf 15570763942)) (node (lf 7449731087) (lf 1044943972181000200) (lf 7449731087) (lf 7449731087)) (lf 141303419363561) (lf 16913031292))) (node (node (node (lf 11074183301) (lf 918839886764146752) (lf 11074183301) (lf 11074183301)) (node (lf 31339772796967) (lf 16844718088) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827037) (lf 1107967979624333334) (lf 1827037) (lf 1827037)) (lf 9335178535360133824700)) (node (node (lf 1204243) (lf 1008889885857857560) (lf 1204243) (lf 1204243)) (node (lf 4362575917) (lf 138001997414448) (lf 4362575917) (lf 4362575917)) (node (lf 7852597349) (lf 891802890871013412) (lf 7852597349) (lf 7852597349)) (lf 3350935)) (node (node (lf 12751913102) (lf 131955086458956) (lf 12751913102) (lf 12751913102)) (node (lf 4899528773) (lf 1107966880112607240) (lf 4899528773) (lf 4899528773)) (lf 110016824881924623630630988) (lf 3416479)) (node (node (lf 95119232770189) (lf 8264961099116549947444) (lf 95119232770189) (lf 95119232770189)) (node (lf 5704933395) (lf 1108016358136594440) (lf 5704933395) (lf 5704933395)) (lf 2007157) (lf 864786796906020910))) (node (node (node (lf 13356032135) (lf 94568200896536) (lf 13356032135) (lf 13356032135)) (node (lf 7010591510958326464662) (lf 137998239137806) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389369941) (lf 90163174998048) (lf 8389369941) (lf 8389369941)) (lf 3219847)) (node (node (lf 117108257235077) (lf 100067235512366) (lf 117108257235077) (lf 117108257235077)) (node (lf 516151) (lf 138001997414468) (lf 516151) (lf 516151)) (node (lf 7449944167) (lf 1108016358136594480) (lf 7449944167) (lf 7449944167)) (lf 3457359)) (node (node (lf 10773348923200854310916) (lf 138554572243056) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7047159881) (lf 135247849324552) (lf 7047159881) (lf 7047159881)) (lf 9298240007368016167116) (lf 810737553325326360)) (node (node (lf 91277957943850287122169894) (lf 9298167918430513791028) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119311307530389) (lf 8707538824106122330132) (lf 119311307530389) (lf 119311307530389)) (lf 1135041812513849524) (lf 918844288233209928))) (node (node (node (lf 1207006484530044938) (lf 8264916047727113371672) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 4362543129) (lf 1130512368188047382) (lf 4362543129) (lf 4362543129)) (node (lf 1843297) (lf 1107986671322202144) (lf 1843297) (lf 1843297)) (lf 3522835)) (node (node (lf 12282159251) (lf 12080300084) (lf 12282159251) (lf 12282159251)) (node (lf 106115624304824) (lf 1130533263338471512) (lf 106115624304824) (lf 106115624304824)) (node (lf 16577781959) (lf 1044953867785797700) (lf 16577781959) (lf 16577781959)) (lf 3318163)) (node (node (lf 10847144912192639614982) (lf 8855337969871575646252) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13758980235) (lf 17180262408) (lf 13758980235) (lf 13758980235)) (lf 1080995317913796782) (lf 639043)) (node (node (lf 1369155863667154988) (lf 918839882334961728) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 103367511432038389123694614) (lf 1153011674492731412) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 16577773750) (lf 774702708455473176))))) (node (node (node (node (node (lf 90117) (lf 83572548091928) (lf 90117) (lf 90117)) (node (lf 16308936883) (lf 1008911876090347584) (lf 16308936883) (lf 16308936883)) (node (lf 48934106603545) (lf 1044916484390125588) (lf 48934106603545) (lf 48934106603545)) (lf 7986815065)) (node (node (lf 112709673787525) (lf 8264925054926368129048) (lf 112709673787525) (lf 112709673787525)) (node (lf 106115288719513) (lf 138001997414432) (lf 106115288719513) (lf 106115288719513)) (node (lf 141302345490649) (lf 17180426272) (lf 141302345490649) (lf 141302345490649)) (lf 3244321)) (node (node (lf 13745439023113) (lf 109963377180726) (lf 13745439023113) (lf 13745439023113)) (node (lf 140750441906360) (lf 1130534363923857512) (lf 140750441906360) (lf 140750441906360)) (node (lf 7584161865) (lf 140753461166148) (lf 7584161865) (lf 7584161865)) (lf 3539297)) (node (node (lf 15503646887) (lf 8855392013067104190508) (lf 15503646887) (lf 15503646887)) (node (lf 5167947789) (lf 1098979471933243400) (lf 5167947789) (lf 5167947789)) (lf 7584211053) (lf 1335382))) (node (node (node (lf 1089541) (lf 1008900884195442732) (lf 1089541) (lf 1089541)) (node (lf 101716973625493) (lf 1135030259721961550) (lf 101716973625493) (lf 101716973625493)) (node (lf 123159866671256) (lf 8781713109969049321492) (lf 123159866671256) (lf 123159866671256)) (lf 2072701)) (node (node (lf 96216999387271) (lf 900803494129762328) (lf 96216999387271) (lf 96216999387271)) (node (lf 1548459) (lf 137999849914406) (lf 1548459) (lf 1548459)) (node (lf 1990887) (lf 747687701318516772) (lf 1990887) (lf 1990887)) (lf 3211569)) (node (node (lf 101715094462613) (lf 112163608428616) (lf 101715094462613) (lf 101715094462613)) (node (lf 1630279) (lf 81366008102920) (lf 1630279) (lf 1630279)) (node (lf 16040943819) (lf 9076870070726705397868) (lf 16040943819) (lf 16040943819)) (lf 3482023)) (node (node (lf 11611234443) (lf 900815588757667886) (lf 11611234443) (lf 11611234443)) (node (lf 6510207049) (lf 140750776483848) (lf 6510207049) (lf 6510207049)) (lf 140753663541484) (lf 900814494413422636))) (node (node (node (lf 4764803079) (lf 112159850348620) (lf 4764803079) (lf 4764803079)) (node (lf 34638307581975) (lf 138003205521416) (lf 34638307581975) (lf 34638307581975)) (node (lf 1827019) (lf 140747555078166) (lf 1827019) (lf 1827019)) (lf 1720439936224313406)) (node (node (lf 12013723795) (lf 100067101294636) (lf 12013723795) (lf 12013723795)) (node (lf 12953559221) (lf 138005084799024) (lf 12953559221) (lf 12953559221)) (node (lf 7852564549) (lf 9076861025044543668262) (lf 7852564549) (lf 7852564549)) (lf 3547567)) (node (node (lf 53330676293657) (lf 16107044942) (lf 53330676293657) (lf 53330676293657)) (node (lf 7047028807) (lf 891795194289242120) (lf 7047028807) (lf 7047028807)) (lf 139104127639757) (lf 3383707)) (node (node (lf 1062952877763674276) (lf 9298023803242437673012) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1744981) (lf 140746883858444) (lf 1744981) (lf 1744981)) (lf 7852564533) (lf 819754099167117364))) (node (node (node (lf 1188989885655097350) (lf 109961363914776) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 9076653868811560468630) (lf 1130493676355878932) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832804045) (lf 101158828245024) (lf 14832804045) (lf 14832804045)) (lf 3547567)) (node (node (lf 954862087250813074) (lf 116559910174766) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12819292335) (lf 138005084799044) (lf 12819292335) (lf 12819292335)) (node (lf 7449927719) (lf 8781713129760258621496) (lf 7449927719) (lf 7449927719)) (lf 3375445)) (node (node (lf 15369347237) (lf 7084360466799689891884) (lf 15369347237) (lf 15369347237)) (node (lf 127557845983430) (lf 140748494503944) (lf 127557845983430) (lf 127557845983430)) (lf 9298240007367613317292) (lf 12080930868)) (node (node (lf 855780147877691534) (lf 8265006136212335362102) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9003002018649834406036) (lf 81367081943060) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 974963) (lf 1135019267223158860)))) (node (node (node (node (lf 1138821) (lf 12214992950) (lf 1138821) (lf 1138821)) (node (lf 1482805) (lf 9298113881832055013440) (lf 1482805) (lf 1482805)) (node (lf 5973401625) (lf 1107966880112836628) (lf 5973401625) (lf 5973401625)) (lf 7852597305)) (node (node (lf 918813498284261508) (lf 810731501045317656) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12416622745) (lf 137999715532836) (lf 12416622745) (lf 12416622745)) (node (lf 140752589668572) (lf 1108004263508508704) (lf 140752589668572) (lf 140752589668572)) (lf 3227941)) (node (node (lf 31338296188951) (lf 12214517814) (lf 31338296188951) (lf 31338296188951)) (node (lf 680003) (lf 1130534364192292972) (lf 680003) (lf 680003)) (node (lf 15638257865) (lf 9076843028238220197958) (lf 15638257865) (lf 15638257865)) (lf 3342691)) (node (node (lf 12416508069) (lf 7822230230848925761582) (lf 12416508069) (lf 12416508069)) (node (lf 120960038027404) (lf 127550328700936) (lf 120960038027404) (lf 120960038027404)) (lf 7584210993) (lf 15033172035))) (node (node (node (lf 2483134469) (lf 864790094165835828) (lf 2483134469) (lf 2483134469)) (node (lf 6936804533563976614036) (lf 1135039055815114838) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 778333) (lf 9076870022348193775636) (lf 778333) (lf 778333)) (lf 14020088509751603462204)) (node (node (lf 783705509597364358) (lf 9298077831044803428376) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 2056383) (lf 1130533259983028262) (lf 2056383) (lf 2056383)) (node (lf 1925315) (lf 972867685371478052) (lf 1925315) (lf 1925315)) (lf 3359031)) (node (node (lf 101165338640532) (lf 123158724870216) (lf 101165338640532) (lf 101165338640532)) (node (lf 98531217821732469624815622) (lf 81368424022024) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941613) (lf 1153056760375722092) (lf 1941613) (lf 1941613)) (lf 3408249)) (node (node (lf 8633859947400709554314) (lf 1080959575597367342) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7583932489) (lf 1071984262045827080) (lf 7583932489) (lf 7583932489)) (lf 7986913395) (lf 1008900885470511148))) (node (node (node (lf 4764917767) (lf 1135019265948090444) (lf 4764917767) (lf 4764917767)) (node (lf 93696104703966975552176150) (lf 138005084798984) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2056395) (lf 1153030366324899862) (lf 2056395) (lf 2056395)) (lf 141303419248833)) (node (node (lf 46732801122323) (lf 11543363628) (lf 46732801122323) (lf 46732801122323)) (node (lf 16980091061) (lf 1130512370469748792) (lf 16980091061) (lf 16980091061)) (node (lf 16443580645) (lf 108856349327408) (lf 16443580645) (lf 16443580645)) (lf 3260741)) (node (node (lf 303139) (lf 131955623329876) (lf 303139) (lf 303139)) (node (lf 57729259986953) (lf 3221487624) (lf 57729259986953) (lf 57729259986953)) (lf 132507057823949) (lf 3506559)) (node (node (lf 1433647) (lf 9298059832039456702516) (lf 1433647) (lf 1433647)) (node (lf 48933972254741) (lf 1107963581577822222) (lf 48933972254741) (lf 48933972254741)) (lf 139104664576181) (lf 1008905283517022260))) (node (node (node (lf 9597722763) (lf 10201251864) (lf 9597722763) (lf 9597722763)) (node (lf 3825655861) (lf 1130531059751780372) (lf 3825655861) (lf 3825655861)) (node (lf 6510338135) (lf 129749620228128) (lf 6510338135) (lf 6510338135)) (lf 3293449)) (node (node (lf 1237015) (lf 138550143057966) (lf 1237015) (lf 1237015)) (node (lf 35738356228129) (lf 1130531063107223622) (lf 35738356228129) (lf 35738356228129)) (node (lf 16040927463) (lf 972886377069330500) (lf 16040927463) (lf 16040927463)) (lf 3424599)) (node (node (lf 99517413499013) (lf 9297969755648862617644) (lf 99517413499013) (lf 99517413499013)) (node (lf 127557845983430) (lf 101158828245000) (lf 127557845983430) (lf 127557845983430)) (lf 62129856700463) (lf 13087801408)) (node (node (lf 1071961176664227982) (lf 100061330128950) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426915254295) (lf 972858889278324756) (lf 65426915254295) (lf 65426915254295)) (lf 974903) (lf 116554004594755)))) (node (node (node (node (lf 1138823) (lf 1179726) (lf 1138823) (lf 1138823)) (node (lf 64324987297813) (lf 8855355999663247949896) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973385241) (lf 9002839851673342902292) (lf 5973385241) (lf 5973385241)) (lf 1693418338862825528)) (node (node (lf 918828891648401540) (lf 819738700300075032) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 499763) (lf 1130531060825522212) (lf 499763) (lf 499763)) (node (lf 827427) (lf 1071986461069115424) (lf 827427) (lf 827427)) (lf 3211559)) (node (node (lf 48930482233365) (lf 109964048269376) (lf 48930482233365) (lf 48930482233365)) (node (lf 46734412161093) (lf 1130537662861443182) (lf 46734412161093) (lf 46734412161093)) (node (lf 16175145161) (lf 1153056757825585222) (lf 16175145161) (lf 16175145161)) (lf 3342697)) (node (node (lf 12349391012) (lf 819750795464851502) (lf 12349391012) (lf 12349391012)) (node (lf 5302214727) (lf 135247849619464) (lf 5302214727) (lf 5302214727)) (lf 7584161841) (lf 16107724912))) (node (node (node (lf 4630814725) (lf 864791193677463606) (lf 4630814725) (lf 4630814725)) (node (lf 9002857884217955877012) (lf 137999715434504) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778267) (lf 82466593570838) (lf 778267) (lf 778267)) (lf 9445872513900345131196)) (node (node (lf 9731948684) (lf 1134990677303214104) (lf 9731948684) (lf 9731948684)) (node (lf 1126004373065187498) (lf 140754334040102) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 8929278100447367282850) (lf 1098968476816900132) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473723)) (node (node (lf 221203) (lf 116561923440716) (lf 221203) (lf 221203)) (node (lf 1035937878814244998) (lf 1062930883167813640) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 68727060930605) (lf 3219847)) (node (node (lf 26941055082509) (lf 7379517383576880857140) (lf 26941055082509) (lf 26941055082509)) (node (lf 1513271053890715720) (lf 1099008059235991560) (lf 1513271053890715720) (lf 1513271053890715720)) (lf 16443662515) (lf 1135014320024813612))) (node (node (node (lf 13355835527) (lf 1135023663994601556) (lf 13355835527) (lf 13355835527)) (node (lf 135802102669479) (lf 1130494775330652172) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321741) (lf 1153051257046138902) (lf 6510321741) (lf 6510321741)) (lf 1157563658807279808)) (node (node (lf 117108257235091) (lf 131952938975276) (lf 117108257235091) (lf 117108257235091)) (node (lf 4362592303) (lf 1107986671322202139) (lf 4362592303) (lf 4362592303)) (node (lf 16443547813) (lf 1071986461069115440) (lf 16443547813) (lf 16443547813)) (lf 3211591)) (node (node (lf 1400995) (lf 16912449622) (lf 1400995) (lf 1400995)) (node (lf 57730333745221) (lf 118753161641992) (lf 57730333745221) (lf 57730333745221)) (lf 132507057627309) (lf 1597584)) (node (node (lf 61026184060943) (lf 1080962874132250676) (lf 61026184060943) (lf 61026184060943)) (node (lf 102762974726248130400632900) (lf 1153056754067488782) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 139104664330421) (lf 1135007172595253302))) (node (node (node (lf 13624270987) (lf 6420241640352802766872) (lf 13624270987) (lf 13624270987)) (node (lf 35737953542169) (lf 1130493676490096662) (lf 35737953542169) (lf 35737953542169)) (node (lf 778327) (lf 972878680487821344) (lf 778327) (lf 778327)) (lf 3457291)) (node (node (lf 10268893331) (lf 112162266251316) (lf 10268893331) (lf 10268893331)) (node (lf 11806208975238779502624) (lf 1130538759688732742) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 16577847527) (lf 1098987168514752580) (lf 16577847527) (lf 16577847527)) (lf 3440987)) (node (node (lf 56628540203047) (lf 864785692227010604) (lf 56628540203047) (lf 56628540203047)) (node (lf 7181279307) (lf 129749620228104) (lf 7181279307) (lf 7181279307)) (lf 132507192058031) (lf 13690830915)) (node (node (lf 62126769446957) (lf 1135007169977696310) (lf 62126769446957) (lf 62126769446957)) (node (lf 103367511432038939215151126) (lf 140747420729364) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 135805928259766) (lf 1135039058432458864)))) (node (node (node (node (lf 1335435) (lf 16107307120) (lf 1335435) (lf 1335435)) (node (lf 134702591025331) (lf 9298113888429124780108) (lf 134702591025331) (lf 134702591025331)) (node (lf 123709622493337) (lf 1098959680724041748) (lf 123709622493337) (lf 123709622493337)) (lf 1693417238545760312)) (node (node (lf 1216014783430647814) (lf 7822284261949826400280) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 417835) (lf 1130538757407031332) (lf 417835) (lf 417835)) (node (lf 1990885) (lf 140753461166112) (lf 1990885) (lf 1990885)) (lf 3457325)) (node (node (lf 31338296188937) (lf 12885606464) (lf 31338296188937) (lf 31338296188937)) (node (lf 97926090784102505085681668) (lf 1130538762775740532) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13355938164705535279146) (lf 1153056759033544792) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3309933)) (node (node (lf 15570763940) (lf 864786791738638382) (lf 15570763940) (lf 15570763940)) (node (lf 100949364644899552838074382) (lf 1062958370958917640) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 141303419347177) (lf 783720904101576748))) (node (node (node (lf 1105927) (lf 105562780581952) (lf 1105927) (lf 1105927)) (node (lf 31339772698647) (lf 138001057775624) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810643) (lf 738672805482364950) (lf 1810643) (lf 1810643)) (lf 210014640652382)) (node (node (lf 1543675923) (lf 1080947480969527320) (lf 1543675923) (lf 1543675923)) (node (lf 8389140541) (lf 138003205521456) (lf 8389140541) (lf 8389140541)) (node (lf 7047258181) (lf 8781695104366632828964) (lf 7047258181) (lf 7047258181)) (lf 3375425)) (node (node (lf 14899396750) (lf 138552156323916) (lf 14899396750) (lf 14899396750)) (node (lf 48933166964805) (lf 140747420631048) (lf 48933166964805) (lf 48933166964805)) (lf 110016824881924623630630956) (lf 3441021)) (node (node (lf 130303739125901) (lf 8855256909476329340980) (lf 130303739125901) (lf 130303739125901)) (node (lf 16309199059) (lf 140753461166088) (lf 16309199059) (lf 16309199059)) (lf 7852679253) (lf 900815593925050414))) (node (node (node (lf 1188963496369373188) (lf 95667712540696) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 9076653869361651925158) (lf 137998239301646) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369933) (lf 1107975676205760544) (lf 8389369933) (lf 8389369933)) (lf 3350935)) (node (node (lf 117110136316053) (lf 105564793733166) (lf 117110136316053) (lf 117110136316053)) (node (lf 516143) (lf 138003205521476) (lf 516143) (lf 516143)) (node (lf 7986815079) (lf 140753461166128) (lf 7986815079) (lf 7986815079)) (lf 3178833)) (node (node (lf 10773348927598900822020) (lf 7379481350381815316524) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5973286921) (lf 17180131336) (lf 5973286921) (lf 5973286921)) (lf 9298240007368016167084) (lf 1134996726496591896)) (node (node (lf 91277957943850287122169870) (lf 7379562420672666271798) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510599237781) (lf 9076473705580984451092) (lf 121510599237781) (lf 121510599237781)) (lf 1103514964915290292) (lf 109962102161480))) (node (node (node (lf 1207006484530044932) (lf 8855211858086892765208) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 106115288719541) (lf 1130533258909286422) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332555800609) (lf 108856349327392) (lf 53332555800609) (lf 53332555800609)) (lf 3277077)) (node (node (lf 12282159239) (lf 123157382692916) (lf 12282159239) (lf 12282159239)) (node (lf 1153027620231151800) (lf 1130534362850115672) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577781927) (lf 1062977062656868420) (lf 16577781927) (lf 16577781927)) (lf 3375457)) (node (node (lf 12282355879) (lf 9298059827641410191404) (lf 12282355879) (lf 12282355879)) (node (lf 1053954476615417994) (lf 101159633616904) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 131957436268718) (lf 1597518)) (node (node (lf 1466419) (lf 7822338327135587500096) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 8707610881700160389140) (lf 1777753) (lf 1777753)) (lf 135805928259766) (lf 864774701003046936))))) (node (node (node (node (node (lf 90119) (lf 11543904300) (lf 90119) (lf 90119)) (node (lf 12282388627) (lf 1080969471202017344) (lf 12282388627) (lf 12282388627)) (node (lf 6510288983) (lf 1062930883168043028) (lf 6510288983) (lf 6510288983)) (lf 7986815033)) (node (node (lf 112711552868493) (lf 6715425574329711493144) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416639129) (lf 135247849324571) (lf 12416639129) (lf 12416639129)) (node (lf 141302345474265) (lf 972886377069330464) (lf 141302345474265) (lf 141302345474265)) (lf 3293473)) (node (node (lf 31337759301653) (lf 112162400469046) (lf 31337759301653) (lf 31337759301653)) (node (lf 565315) (lf 1130537662458789992) (lf 565315) (lf 565315)) (node (lf 13282160193960349040712) (lf 8560262136579375169606) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3195235)) (node (node (lf 15503515783) (lf 1008900880974135340) (lf 15503515783) (lf 15503515783)) (node (lf 130305886871693) (lf 140749836845064) (lf 130305886871693) (lf 130305886871693)) (lf 62129856946225) (lf 704579))) (node (node (node (lf 1409359877) (lf 1080958478233501740) (lf 1409359877) (lf 1409359877)) (node (lf 134702591025317) (lf 1008922871206690900) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311240331416) (lf 9003074038853966594068) (lf 119311240331416) (lf 119311240331416)) (lf 1711436585663037500)) (node (node (lf 11745239183) (lf 9298059816646293913624) (lf 11745239183) (lf 11745239183)) (node (lf 2056381) (lf 1130512369261789222) (lf 2056381) (lf 2056381)) (node (lf 1892547) (lf 828752495148138532) (lf 1892547) (lf 1892547)) (lf 3244337)) (node (node (lf 119307280507029) (lf 13422411848) (lf 119307280507029) (lf 119307280507029)) (node (lf 47834058006599) (lf 738671705165299720) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040943787) (lf 1153052362329145452) (lf 16040943787) (lf 16040943787)) (lf 3424627)) (node (node (lf 15772000427) (lf 8855337970971087274030) (lf 15772000427) (lf 15772000427)) (node (lf 7583948873) (lf 1044953867785797640) (lf 7583948873) (lf 7583948873)) (lf 140753663541480) (lf 900814488306475052))) (node (node (node (lf 2617368583) (lf 954875280852942924) (lf 2617368583) (lf 2617368583)) (node (lf 65424633159703) (lf 138004279394312) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056415) (lf 1153022669743390742) (lf 2056415) (lf 2056415)) (lf 141304224686305)) (node (node (lf 14161207443) (lf 105564659515436) (lf 14161207443) (lf 14161207443)) (node (lf 12953559213) (lf 138005219033136) (lf 12953559213) (lf 12953559213)) (node (lf 7852564517) (lf 1153055656166457382) (lf 7852564517) (lf 7852564517)) (lf 3178821)) (node (node (lf 158333969637400) (lf 16912449614) (lf 158333969637400) (lf 158333969637400)) (node (lf 4899528713) (lf 1062931982679457800) (lf 4899528713) (lf 4899528713)) (lf 139104127639725) (lf 3408255)) (node (node (lf 1062944631225090188) (lf 900818886755680308) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 64327135158341) (lf 9076861010750892507148) (lf 64327135158341) (lf 64327135158341)) (lf 7852433461) (lf 918833290969448500))) (node (node (node (lf 1188989885655097348) (lf 112160387203096) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 1515577) (lf 1130494775867523092) (lf 1515577) (lf 1515577)) (node (lf 16980353237) (lf 4563796000) (lf 16980353237) (lf 16980353237)) (lf 3178761)) (node (node (lf 7822230218758660702340) (lf 11677646894) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564855) (lf 138005219033156) (lf 1564855) (lf 1564855)) (node (lf 7986798663) (lf 9076861034940148318264) (lf 7986798663) (lf 7986798663)) (lf 3424597)) (node (node (lf 12148056197) (lf 7379508371979579588652) (lf 12148056197) (lf 12148056197)) (node (lf 14497161414) (lf 91262686642184) (lf 14497161414) (lf 14497161414)) (lf 1957999) (lf 12215148598)) (node (node (lf 1071961176664260774) (lf 900819986804178998) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1098999269653364884) (lf 828743699054985236) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 7986896951) (lf 1135019269370642508)))) (node (node (node (node (lf 1204357) (lf 12886081600) (lf 1204357) (lf 1204357)) (node (lf 31339638464533) (lf 1008911876090413120) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510288981) (lf 140747420860436) (lf 6510288981) (lf 6510288981)) (lf 7852466233)) (node (node (lf 7527046280383705464964) (lf 7822230218754297856024) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12953526425) (lf 137999715696676) (lf 12953526425) (lf 12953526425)) (node (lf 140752589668568) (lf 140751984590880) (lf 140752589668568) (lf 140752589668568)) (lf 3309861)) (node (node (lf 31337759301641) (lf 123157516910646) (lf 31337759301641) (lf 31337759301641)) (node (lf 1630403) (lf 1130537662727225452) (lf 1630403) (lf 1630403)) (node (lf 132506789388489) (lf 9076861042636729712710) (lf 132506789388489) (lf 132506789388489)) (lf 3178857)) (node (node (lf 15637733541) (lf 8264952088618760306734) (lf 15637733541) (lf 15637733541)) (node (lf 129756131049612) (lf 129749620391944) (lf 129756131049612) (lf 129756131049612)) (lf 7584194665) (lf 15033983072))) (node (node (node (lf 4630618117) (lf 98965710815284) (lf 4630618117) (lf 4630618117)) (node (lf 9002857885867424759972) (lf 9298240000213807661152) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 761939) (lf 9076897043945958047764) (lf 761939) (lf 761939)) (lf 141304224719085)) (node (node (lf 9731948684) (lf 83568655712280) (lf 9731948684) (lf 9731948684)) (node (lf 1466539) (lf 1130534359494672422) (lf 1466539) (lf 1466539)) (node (lf 1925283) (lf 1044925280483147812) (lf 1925283) (lf 1925283)) (lf 3424567)) (node (node (lf 118757524684948) (lf 131954818023496) (lf 118757524684948) (lf 118757524684948)) (node (lf 126457260597442) (lf 891794094777597960) (lf 126457260597442) (lf 126457260597442)) (node (lf 68726792478797) (lf 1153055660998295662) (lf 68726792478797) (lf 68726792478797)) (lf 3424633)) (node (node (lf 1417261) (lf 1008901980485763118) (lf 1417261) (lf 1417261)) (node (lf 7584096333) (lf 1108013059601661960) (lf 7584096333) (lf 7584096333)) (lf 13651122103080490516530) (lf 1080958479508570156))) (node (node (node (lf 4765048839) (lf 116557896908878) (lf 4765048839) (lf 4765048839)) (node (lf 93696104730989123407757334) (lf 135247849283592) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1126021967398977738) (lf 1153049058022850582) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 141304157569248)) (node (node (lf 46732801155093) (lf 116559775957036) (lf 46732801155093) (lf 46732801155093)) (node (lf 16980091053) (lf 1130531062167699512) (lf 16980091053) (lf 16980091053)) (node (lf 15638241445) (lf 130849266237488) (lf 15638241445) (lf 15638241445)) (lf 3293509)) (node (node (lf 319523) (lf 138552693194836) (lf 319523) (lf 319523)) (node (lf 5973286981) (lf 101158828113928) (lf 5973286981) (lf 5973286981)) (lf 132507057823917) (lf 3539327)) (node (node (lf 26941189349415) (lf 7822338320538517733428) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327403610133) (lf 140747018076174) (lf 64327403610133) (lf 64327403610133)) (lf 134706483601589) (lf 1135006073083625524))) (node (node (node (lf 11476770955) (lf 123155503644696) (lf 11476770955) (lf 11476770955)) (node (lf 35737953558553) (lf 1130533258775068692) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510338127) (lf 130849266073632) (lf 6510338127) (lf 6510338127)) (lf 3326217)) (node (node (lf 47832447000599) (lf 100067638165556) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737953509409) (lf 1130533262130511942) (lf 35737953509409) (lf 35737953509409)) (node (lf 16577798375) (lf 1044943972181000260) (lf 16577798375) (lf 16577798375)) (lf 3490135)) (node (node (lf 125906229502117) (lf 819749695953223724) (lf 125906229502117) (lf 125906229502117)) (node (lf 15571026121) (lf 4563795976) (lf 15571026121) (lf 15571026121)) (lf 7449731119) (lf 13422362691)) (node (node (lf 35737416622125) (lf 1008906378532208694) (lf 35737416622125) (lf 35737416622125)) (node (lf 47834326425623) (lf 1062930883167911956) (lf 47834326425623) (lf 47834326425623)) (lf 7986667575) (lf 1135023665269669972)))) (node (node (node (node (lf 1204359) (lf 14228258900) (lf 1204359) (lf 1204359)) (node (lf 93091568025198314593337380) (lf 1080973869248528456) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510288969) (lf 9076626827968315326484) (lf 6510288969) (lf 6510288969)) (lf 1693418338862694456)) (node (node (lf 1171471) (lf 819738700836945944) (lf 1171471) (lf 1171471)) (node (lf 499755) (lf 1130533259848810532) (lf 499755) (lf 499755)) (node (lf 106994141370981130044981282) (lf 1108015258624950304) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309863)) (node (node (lf 31337759285257) (lf 112163071557696) (lf 31337759285257) (lf 31337759285257)) (node (lf 46734143692805) (lf 1108016358136594459) (lf 46734143692805) (lf 46734143692805)) (node (lf 1080992019110461640) (lf 9076861052532334362712) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3391851)) (node (node (lf 127555698213028) (lf 8264961095818015064110) (lf 127555698213028) (lf 127555698213028)) (node (lf 7449731143) (lf 17180426248) (lf 7449731143) (lf 7449731143)) (lf 132507192107241) (lf 16912769148))) (node (node (node (lf 10000375941) (lf 100065222443062) (lf 10000375941) (lf 10000375941)) (node (lf 9002857885867424645268) (lf 137999849668616) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 614427) (lf 828744798566613014) (lf 614427) (lf 614427)) (lf 9445872513900345000124)) (node (node (lf 1187982) (lf 954846689658306584) (lf 1187982) (lf 1187982)) (node (lf 1548349) (lf 138001057775664) (lf 1548349) (lf 1548349)) (node (lf 1876069) (lf 1107975676205858852) (lf 1876069) (lf 1876069)) (lf 3506491)) (node (node (lf 12819030159) (lf 13690912844) (lf 12819030159) (lf 12819030159)) (node (lf 126457193447558) (lf 1071938082556772360) (lf 126457193447558) (lf 126457193447558)) (lf 62129722466349) (lf 3375485)) (node (node (lf 59926672416805) (lf 819754093462863924) (lf 59926672416805) (lf 59926672416805)) (node (lf 1728595) (lf 1108015258624950280) (lf 1728595) (lf 1728595)) (lf 16577880243) (lf 810743601377476654))) (node (node (node (lf 11208417415) (lf 1080987065535823968) (lf 11208417415) (lf 11208417415)) (node (lf 135802102669463) (lf 1130512367516958732) (lf 135802102669463) (lf 135802102669463)) (node (lf 8389402717) (lf 9076870023447705403414) (lf 8389402717) (lf 8389402717)) (lf 141303352131776)) (node (node (lf 117110136283283) (lf 138550008840236) (lf 117110136283283) (lf 117110136283283)) (node (lf 532543) (lf 1130538758749208632) (lf 532543) (lf 532543)) (node (lf 1099008067021611172) (lf 1108015258624950320) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3293511)) (node (node (lf 1466531) (lf 131956428636256) (lf 1466531) (lf 1466531)) (node (lf 48933166948361) (lf 129749620097032) (lf 48933166948361) (lf 48933166948361)) (lf 139104127590573) (lf 10939990040)) (node (node (lf 61026049810471) (lf 8265096207105371308084) (lf 61026049810471) (lf 61026049810471)) (node (lf 102762974726248130400632852) (lf 675621311187435540) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1135041812513980628) (lf 1080969474624847936))) (node (node (node (lf 909820592747806859) (lf 7084324427007554584600) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 4362543157) (lf 1130494776001740822) (lf 4362543157) (lf 4362543157)) (node (lf 778319) (lf 1062950674377408544) (lf 778319) (lf 778319)) (lf 3195149)) (node (node (lf 10268893319) (lf 12080234548) (lf 10268893319) (lf 10268893319)) (node (lf 141300197744825) (lf 140754334302278) (lf 141300197744825) (lf 141300197744825)) (node (lf 16040911047) (lf 1107994367903711300) (lf 16040911047) (lf 16040911047)) (lf 3490139)) (node (node (lf 10846928735012479320070) (lf 8855301941074556616748) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5302214667) (lf 130849266073608) (lf 5302214667) (lf 5302214667)) (lf 131957436268774) (lf 13691805772)) (node (node (lf 1369155862660497452) (lf 7527172407557188288576) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 103367511405016791359471638) (lf 738671705970737172) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 16577872054) (lf 1135039060579942512)))) (node (node (node (node (lf 1597579) (lf 16912613500) (lf 1597579) (lf 1597579)) (node (lf 134702322573477) (lf 1135023662652096590) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311307448473) (lf 8781623037976501747732) (lf 119311307448473) (lf 119311307448473)) (lf 2072827)) (node (node (lf 9731956875) (lf 864774697110732824) (lf 9731956875) (lf 9731956875)) (node (lf 11584834534455200006170) (lf 140754334023716) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1876163) (lf 1108019656671526944) (lf 1876163) (lf 1876163)) (lf 3359023)) (node (node (lf 48930482233353) (lf 123158187999296) (lf 48930482233353) (lf 48930482233353)) (node (lf 97926681079912863791333380) (lf 140754334679156) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040960235) (lf 8781713156148537688168) (lf 16040960235) (lf 16040960235)) (lf 3342701)) (node (node (lf 1400875) (lf 8855301942174068244526) (lf 1400875) (lf 1400875)) (node (lf 5302231113) (lf 1071965570347876360) (lf 5302231113) (lf 5302231113)) (lf 1153054011731837160) (lf 810742501865848876))) (node (node (node (lf 1006706695) (lf 954868683783176256) (lf 1006706695) (lf 1006706695)) (node (lf 65424767508519) (lf 16844881928) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810635) (lf 1153011674626949142) (lf 1810635) (lf 1810635)) (lf 210014640652350)) (node (node (lf 82814444134824463330082835) (lf 8855446045267516456984) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4094074925) (lf 138004279394352) (lf 4094074925) (lf 4094074925)) (node (lf 7047258149) (lf 9076861023945032040484) (lf 7047258149) (lf 7047258149)) (lf 3408193)) (node (node (lf 14899724438) (lf 14227767374) (lf 14899724438) (lf 14899724438)) (node (lf 57729259987013) (lf 82466593488904) (lf 57729259987013) (lf 57729259987013)) (lf 110016382146554406048989228) (lf 3473789)) (node (node (lf 130303739076749) (lf 9297978767246163886132) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916691) (lf 140753863868424) (lf 14295916691) (lf 14295916691)) (lf 64329148440629) (lf 900827139535339566))) (node (node (node (lf 9740205143286557491204) (lf 98966247473176) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 9076653869361651925142) (lf 1130512367651176462) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305045) (lf 140748494503968) (lf 15101305045) (lf 15101305045)) (lf 3416479)) (node (node (lf 117110136283269) (lf 109962840309806) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953575607) (lf 138004279394372) (lf 12953575607) (lf 12953575607)) (node (lf 7047274567) (lf 140753863868464) (lf 7047274567) (lf 7047274567)) (lf 3211601)) (node (node (lf 88255274414894044026257412) (lf 7822203208151649861676) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7047028745) (lf 90163174998024) (lf 7047028745) (lf 7047028745)) (lf 8855504637150434525356) (lf 11544059948)) (node (node (lf 91277957943849737030778894) (lf 7527136373262611120182) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 134704738771093) (lf 1153003977911222292) (lf 134704738771093) (lf 134704738771093)) (lf 9298262528114529304756) (lf 954875284275494988))) (node (node (node (lf 95117487743115) (lf 7084333434206809341976) (lf 95117487743115) (lf 95117487743115)) (node (lf 12416639157) (lf 1130538756467507222) (lf 12416639157) (lf 12416639157)) (node (lf 6510321697) (lf 118753161936928) (lf 6510321697) (lf 6510321697)) (lf 3162391)) (node (node (lf 819738705199775878) (lf 131953475846196) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1153027620231151800) (lf 1108004263508508699) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15503777959) (lf 1108013059601662020) (lf 15503777959) (lf 15503777959)) (lf 3408225)) (node (node (lf 11745419399) (lf 8855355984270085161004) (lf 11745419399) (lf 11745419399)) (node (lf 1679437) (lf 891813885987192840) (lf 1679437) (lf 1679437)) (lf 131957436235950) (lf 14228414548)) (node (node (lf 3691421747) (lf 918839882871832640) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348821) (lf 828743699055116308) (lf 53332287348821) (lf 53332287348821)) (lf 7986913385) (lf 918817896531591192))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 11678122030) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16308953267) (lf 954868679890862144) (lf 16308953267) (lf 16308953267)) (node (lf 53332287348761) (lf 1071938082557001748) (lf 53332287348761) (lf 53332287348761)) (lf 7986683961)) (node (node (lf 112711552835717) (lf 7084360455804573614104) (lf 112711552835717) (lf 112711552835717)) (node (lf 12953526453) (lf 17181925408) (lf 12953526453) (lf 12953526453)) (node (lf 123709958095064) (lf 1107994367903711264) (lf 123709958095064) (lf 123709958095064)) (lf 3178789)) (node (node (lf 48929945346069) (lf 12214452278) (lf 48929945346069) (lf 48929945346069)) (node (lf 581699) (lf 1130538761970434152) (lf 581699) (lf 581699)) (node (lf 132506789404873) (lf 9076770970644182138950) (lf 132506789404873) (lf 132506789404873)) (lf 3228003)) (node (node (lf 100617059360903) (lf 1080958476085805100) (lf 100617059360903) (lf 100617059360903)) (node (lf 130306960629901) (lf 108856349327368) (lf 130306960629901) (lf 130306960629901)) (lf 7584211049) (lf 1597526))) (node (node (node (lf 2483101701) (lf 1135001673762045996) (lf 2483101701) (lf 2483101701)) (node (lf 134702591025301) (lf 8855446078252865290324) (lf 134702591025301) (lf 134702591025301)) (node (lf 123159866572952) (lf 9076861015148939018260) (lf 123159866572952) (lf 123159866572952)) (lf 1711436585662906428)) (node (node (lf 11745222795) (lf 918817892102406168) (lf 11745222795) (lf 11745222795)) (node (lf 1564851) (lf 1130522264866586662) (lf 1564851) (lf 1564851)) (node (lf 1892515) (lf 90164517273636) (lf 1892515) (lf 1892515)) (lf 3375413)) (node (node (lf 119309428007063) (lf 116561655005256) (lf 119309428007063) (lf 119309428007063)) (node (lf 47834057990151) (lf 81367081844744) (lf 47834057990151) (lf 47834057990151)) (node (lf 15772246187) (lf 9076897092324469669996) (lf 15772246187) (lf 15772246187)) (lf 3252619)) (node (node (lf 11745452171) (lf 95663283617838) (lf 11745452171) (lf 11745452171)) (node (lf 7584096335) (lf 140751984590856) (lf 7584096335) (lf 7584096335)) (lf 140753663525096) (lf 918828892922937388))) (node (node (node (lf 4764852231) (lf 1008918476381487180) (lf 4764852231) (lf 4764852231)) (node (lf 93696104730989123407855654) (lf 138004547862536) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728715) (lf 891795194289618966) (lf 1728715) (lf 1728715)) (lf 141304224686273)) (node (node (lf 945853788350218387) (lf 109962706092076) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 16980123837) (lf 17181925424) (lf 16980123837) (lf 16980123837)) (node (lf 6778560549) (lf 1153056755678101542) (lf 6778560549) (lf 6778560549)) (lf 3195205)) (node (node (lf 158336117121048) (lf 14227783764) (lf 158336117121048) (lf 158336117121048)) (node (lf 57730333745223) (lf 1107967979624251400) (lf 57730333745223) (lf 57730333745223)) (lf 130307900154029) (lf 3441023)) (node (node (lf 1062952877763674252) (lf 7822320306140008218676) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 46734814781461) (lf 1153051256375050252) (lf 46734814781461) (lf 46734814781461)) (lf 68727329169461) (lf 954862087988478004))) (node (node (node (lf 1138699) (lf 10201186328) (lf 1138699) (lf 1138699)) (node (lf 35737953558581) (lf 137998641954836) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980353229) (lf 108856349163552) (lf 16980353229) (lf 16980353229)) (lf 3211529)) (node (node (lf 954862087049461892) (lf 123156980039726) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564847) (lf 17181925444) (lf 1564847) (lf 1564847)) (node (lf 7986798631) (lf 9076897063737167347768) (lf 7986798631) (lf 7986798631)) (lf 3359063)) (node (node (lf 15369412773) (lf 810742496698466348) (lf 15369412773) (lf 15369412773)) (node (lf 15570903238) (lf 91264028819464) (lf 15570903238) (lf 15570903238)) (lf 7584211023) (lf 12886237248)) (node (node (lf 1071952929991475342) (lf 9298059833138968330294) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 65426915254343) (lf 81368424120340) (lf 65426915254343) (lf 65426915254343)) (lf 974951) (lf 131954482479182)))) (node (node (node (node (lf 1335429) (lf 13422952520) (lf 1335429) (lf 1335429)) (node (lf 64325255864357) (lf 1080969471202082880) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332287332377) (lf 7969822183543728963604) (lf 53332287332377) (lf 53332287332377)) (lf 7047159865)) (node (node (lf 918828891648401546) (lf 8264952076524132401176) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 864792845495992472) (lf 1130512369127571492) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 140752589652184) (lf 1071984262045827104) (lf 140752589652184) (lf 140752589652184)) (lf 3326245)) (node (node (lf 18143619751945) (lf 131953610063926) (lf 18143619751945) (lf 18143619751945)) (node (lf 1663171) (lf 1108015258624950299) (lf 1663171) (lf 1663171)) (node (lf 16175145189) (lf 1153051260267364422) (lf 16175145189) (lf 16175145189)) (lf 3211625)) (node (node (lf 15637880999) (lf 8855247898978539700270) (lf 15637880999) (lf 15637880999)) (node (lf 1062970472097464460) (lf 130849266237448) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 62129722695729) (lf 16107462768))) (node (node (node (lf 2483200005) (lf 954862086713409588) (lf 2483200005) (lf 2483200005)) (node (lf 9002857885867424759956) (lf 137998641561608) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 761883) (lf 1153055654958497812) (lf 761883) (lf 761883)) (lf 141304224719037)) (node (node (lf 9731948684) (lf 1008889885857792024) (lf 9731948684) (lf 9731948684)) (node (lf 2056371) (lf 1130537658029604902) (lf 2056371) (lf 2056371)) (node (lf 1990851) (lf 1062939679261065252) (lf 1990851) (lf 1990851)) (lf 3359035)) (node (node (lf 118759605084310) (lf 138551887888456) (lf 118759605084310) (lf 118759605084310)) (node (lf 109964519030918) (lf 972858889278226440) (lf 109964519030918) (lf 109964519030918)) (node (lf 68726792478765) (lf 1153056760509939822) (lf 68726792478765) (lf 68726792478765)) (lf 3449251)) (node (node (lf 26941055131685) (lf 1080959575597432878) (lf 26941055131685) (lf 26941055131685)) (node (lf 1513262256589733960) (lf 140753058463752) (lf 1513262256589733960) (lf 1513262256589733960)) (lf 16577896691) (lf 1080971124496269356))) (node (node (node (lf 10134610055) (lf 131951059927118) (lf 10134610055) (lf 10134610055)) (node (lf 101717107957911) (lf 138005219033096) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810525) (lf 8781713111068560949270) (lf 1810525) (lf 1810525)) (lf 141304157569216)) (node (node (lf 83418980840614172431630340) (lf 11543429164) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1564735) (lf 1130533261190987832) (lf 1564735) (lf 1564735)) (node (lf 16443613413) (lf 1062977062656868400) (lf 16443613413) (lf 16443613413)) (lf 3342661)) (node (node (lf 1351843) (lf 15033172054) (lf 1351843) (lf 1351843)) (node (lf 7047028805) (lf 4563664904) (lf 7047028805) (lf 7047028805)) (lf 139104396091597) (lf 1335440)) (node (node (lf 26941189316623) (lf 918833285802065972) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132995510293) (lf 738668407435853838) (lf 51132995510293) (lf 51132995510293)) (lf 139104664461525) (lf 900827140072210486))) (node (node (node (lf 13624254603) (lf 131951596797976) (lf 13624254603) (lf 13624254603)) (node (lf 4362543159) (lf 1130538756333289492) (lf 4362543159) (lf 4362543159)) (node (lf 794719) (lf 135247849455648) (lf 794719) (lf 794719)) (lf 3358987)) (node (node (lf 47832446984211) (lf 105565196386356) (lf 47832446984211) (lf 47832446984211)) (node (lf 11806208975238779568176) (lf 1130534361642156102) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638257863) (lf 1062958370958917700) (lf 15638257863) (lf 15638257863)) (lf 3359067)) (node (node (lf 8412526040113556504708) (lf 8264961094718503436332) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663051) (lf 108856349163528) (lf 1663051) (lf 1663051)) (lf 110620845065368920025317422) (lf 13423370312)) (node (node (lf 62125695688749) (lf 1008906378532274230) (lf 62125695688749) (lf 62125695688749)) (node (lf 65426780905495) (lf 1098959680723746836) (lf 65426780905495) (lf 65426780905495)) (lf 7986667575) (lf 138549404860502)))) (node (node (node (node (lf 1335431) (lf 1179734) (lf 1335431) (lf 1335431)) (node (lf 93091568025198314593337364) (lf 9298113886230101524552) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510288921) (lf 1153022669609173012) (lf 6510288921) (lf 6510288921)) (lf 13872483031964266987576)) (node (node (lf 43433863536651) (lf 8264961083723387158552) (lf 43433863536651) (lf 43433863536651)) (node (lf 516147) (lf 1130534359360454692) (lf 516147) (lf 516147)) (node (lf 1892581) (lf 140753326932000) (lf 1892581) (lf 1892581)) (lf 3326247)) (node (node (lf 48929945329673) (lf 12885540928) (lf 48929945329673) (lf 48929945329673)) (node (lf 55531042086981) (lf 1130538762373087342) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925227) (lf 9076870059731589120088) (lf 1925227) (lf 1925227)) (lf 3195245)) (node (node (lf 15570616484) (lf 7527136368864564609070) (lf 15570616484) (lf 15570616484)) (node (lf 5302181903) (lf 972886377069330440) (lf 5302181903) (lf 5302181903)) (lf 141303419363565) (lf 16912449603))) (node (node (node (lf 11074117765) (lf 900825488254632000) (lf 11074117765) (lf 11074117765)) (node (lf 1499191) (lf 3221446664) (lf 1499191) (lf 1499191)) (node (lf 12765570287955020955674) (lf 1062931982679539734) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 9445872513899808129212)) (node (node (lf 1187980) (lf 8265096191712208519192) (lf 1187980) (lf 1187980)) (node (lf 4362575925) (lf 16844881968) (lf 4362575925) (lf 4362575925)) (node (lf 7315726437) (lf 140748494602276) (lf 7315726437) (lf 7315726437)) (lf 3522875)) (node (node (lf 14966513807) (lf 123158993305676) (lf 14966513807) (lf 14966513807)) (node (lf 1646665) (lf 1098959680723648520) (lf 1646665) (lf 1646665)) (lf 68726792233005) (lf 3391869)) (node (node (lf 90673421238059478307651596) (lf 7822239241346715402292) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5839167571) (lf 140753326931976) (lf 5839167571) (lf 5839167571)) (lf 9224480056519836713138) (lf 878301994572759086))) (node (node (node (lf 13355901063) (lf 1135039057157390448) (lf 13355901063) (lf 13355901063)) (node (lf 135801968320663) (lf 1130534357749841932) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241820749) (lf 1153052356557783062) (lf 6241820749) (lf 6241820749)) (lf 3195139)) (node (node (lf 99516071190661) (lf 98967723868206) (lf 99516071190661) (lf 99516071190661)) (node (lf 4228309039) (lf 140754334187576) (lf 4228309039) (lf 4228309039)) (node (lf 1892455) (lf 1099009158747635760) (lf 1892455) (lf 1892455)) (lf 3342663)) (node (node (lf 1351717) (lf 138553498501216) (lf 1351717) (lf 1351717)) (node (lf 57729259970569) (lf 134148203479048) (lf 57729259970569) (lf 57729259970569)) (lf 139104127393965) (lf 13087473688)) (node (node (lf 61026049777679) (lf 8855392017465150701620) (lf 61026049777679) (lf 61026049777679)) (node (lf 134704738771155) (lf 6789077440436839301140) (lf 134704738771155) (lf 134704738771155)) (lf 1135041812513980596) (lf 918844286085726280))) (node (node (node (lf 1155085) (lf 774702704563159064) (lf 1155085) (lf 1155085)) (node (lf 3825639449) (lf 137998776172566) (lf 3825639449) (lf 3825639449)) (node (lf 1843423) (lf 1098979471933243424) (lf 1843423) (lf 1843423)) (lf 3162383)) (node (node (lf 12282175639) (lf 116560312827956) (lf 12282175639) (lf 12282175639)) (node (lf 141300197728441) (lf 1130531064315183192) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040911015) (lf 140750776483908) (lf 16040911015) (lf 16040911015)) (lf 3539291)) (node (node (lf 10847144907794593103878) (lf 7527172396562072010796) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15772262603) (lf 135247849455624) (lf 15772262603) (lf 15772262603)) (lf 1080995317913796782) (lf 1335374)) (node (node (lf 1369155863667154990) (lf 900825483825446976) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 103367511432038939215052822) (lf 9002749779680795328532) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 135805928259766) (lf 10201727000)))) (node (node (node (node (lf 1335443) (lf 918828891647868972) (lf 1335443) (lf 1335443)) (node (lf 103916265447589) (lf 123151745466446) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709622395033) (lf 9002983966861419020308) (lf 123709622395033) (lf 123709622395033)) (lf 2056435)) (node (node (lf 96216999387275) (lf 8265006119719660945432) (lf 96216999387275) (lf 96216999387275)) (node (lf 1564861) (lf 137999849750566) (lf 1564861) (lf 1564861)) (node (lf 1876131) (lf 140753863868448) (lf 1876131) (lf 1876131)) (lf 3457327)) (node (node (lf 48932092911641) (lf 131954281152576) (lf 48932092911641) (lf 48932092911641)) (node (lf 97926681115941660810297348) (lf 140753998102555) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906726091) (lf 9076861061328427384936) (lf 15906726091) (lf 15906726091)) (lf 3285391)) (node (node (lf 3154485291) (lf 900815588220796974) (lf 3154485291) (lf 3154485291)) (node (lf 6510207053) (lf 1098987168514752520) (lf 6510207053) (lf 6510207053)) (lf 1153054011731837160) (lf 819749701120606252))) (node (node (node (lf 1543577607) (lf 1135012668878323776) (lf 1543577607) (lf 1543577607)) (node (lf 30239992635415) (lf 108856348991496) (lf 30239992635415) (lf 30239992635415)) (node (lf 2056413) (lf 1153012774138593302) (lf 2056413) (lf 2056413)) (lf 210014640521278)) (node (node (lf 10134659219) (lf 95669054717996) (lf 10134659219) (lf 10134659219)) (node (lf 8389107765) (lf 138004547862576) (lf 8389107765) (lf 8389107765)) (node (lf 7315693637) (lf 1153055656032239652) (lf 7315693637) (lf 7315693637)) (lf 3506497)) (node (node (lf 14899724430) (lf 704590) (lf 14899724430) (lf 14899724430)) (node (lf 40136939708425) (lf 828744798566531080) (lf 40136939708425) (lf 40136939708425)) (lf 139104396091627) (lf 3506557)) (node (node (lf 130304812884109) (lf 7822284277342989189172) (lf 130304812884109) (lf 130304812884109)) (node (lf 16309182611) (lf 140753998102536) (lf 16309182611) (lf 16309182611)) (lf 8389566549) (lf 1080959579020197934))) (node (node (node (lf 1188989884648439812) (lf 100065759117336) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 9076626847213796245654) (lf 1130531059349127182) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305037) (lf 1107976775717404704) (lf 15101305037) (lf 15101305037)) (lf 3449251)) (node (node (lf 810731505810817156) (lf 112161863598126) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12953575599) (lf 138004547862596) (lf 12953575599) (lf 12953575599)) (node (lf 7047274535) (lf 140753998102576) (lf 7047274535) (lf 7047274535)) (lf 3244369)) (node (node (lf 12148121765) (lf 783720898934194220) (lf 12148121765) (lf 12148121765)) (node (lf 57730333745161) (lf 90164517175304) (lf 57730333745161) (lf 57730333745161)) (lf 9298240007368015970476) (lf 11678277678)) (node (node (lf 131404458746023) (lf 7822284278442500816950) (lf 131404458746023) (lf 131404458746023)) (node (lf 1098999269854716114) (lf 738671705165398036) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 1135041811574325428) (lf 1080976071694614604))) (node (node (node (lf 112709673787531) (lf 783709903281045528) (lf 112709673787531) (lf 112709673787531)) (node (lf 101717107974297) (lf 140754333909014) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510288929) (lf 134148203773984) (lf 6510288929) (lf 6510288929)) (lf 3178785)) (node (node (lf 1253401) (lf 138550545711156) (lf 1253401) (lf 1253401)) (node (lf 140750441922748) (lf 140754334449752) (lf 140750441922748) (lf 140750441922748)) (node (lf 9076870068535266164902) (lf 1108015258624950340) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490145)) (node (node (lf 15503581351) (lf 94563771990060) (lf 15503581351) (lf 15503581351)) (node (lf 5167996997) (lf 972878680487821320) (lf 5167996997) (lf 5167996997)) (lf 131407344877742) (lf 14227767363)) (node (node (lf 12282405043) (lf 8265060184905422045248) (lf 12282405043) (lf 12282405043)) (node (lf 48934106603593) (lf 81368424251412) (lf 48934106603593) (lf 48934106603593)) (lf 7986913369) (lf 83572548026392))))))
set_option maxRecDepth 524288 in
private def p22638 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc1418f4179829a05e2722c14d09be3912712c14d1c49398621b86eb8dd61cbc3794e5f89be38ca72ec0530669396e25d84d90b12141272cc4fb0be11c4e33687130a09395e389866c9cab163c28247319bca016a198c05706610f661ec844c86670c3402b83328e2f1ccc38b46778e6219da390c69103e91a860a686a08adf15bc34b86b90e41394e0d381e28d5f1d0c357829c9ca305340e780631bca05d2727c2c9046538ce0a68e329c9b132428e85950ab9084610883d1019d392e17681449c9308ec71b442987ba10a2723c2c503811a860bb81f70d231a84348467d8e6219f2249c4930922391611d81788a7b146429e4e43806a3512716ce2d0da937d60218e308e0b1ccc382849489cf00640484065829a01042738df480c7018c00080649c830c14014831e9b7f048c6df4e3f8b2a13ac2bc4e3d9c4215626f0cde10d8d38ee0148e1e866313bc1868361066138e62d785f09c6f053427481789c6b13ac2bf4de7829a043411d8de700c538ce0e781769c630c1c27283e7065538be37386d29c5b1be434a4e2b88860e22714c4a90afd389e6a3870c9c4b07440bb4e238ab6388625485d49c3f0c1426183c9063d36be02c8dae8cd7091470d43ef89ca0fbc19542618df219aa12fc25f054e098270dc14d1c3538760a681771bca018270dc4df009205e2196c30d065908d60298330846308d4150823092c725ac4e182c112c525ae15d82b7057225aa639ce1917ca045c6394e19822a04845f54c9f993e31741098bf29c2f02fc06f45df88ba176620c84868ac7177c24d85d88abf158c24c855e9c2b1184322848a8d371c8c34d4a0b8b8217145054e138c9e1232708c19f03b5383e03580889c1b16bc2eb4e0b88c2193a0c4c2e505ce0622704c2e304b1381e24b84990aed359e20688688e271ae438946999ace1a622fcc0bf01c917d62fa84a30bf138162ab864c9acf1ce43a2448f9ace1132246c48f0872123235bc74d053a1b0c35b4e0384921d1c356c72f0d59380624b85769bff11dc2434dfd877616da6fdc153034600826efc0431bbd37e669f828d01bd37de27585749beb08f40bc4df385be0be26f8c4e91bd937be27b85789bdb0c1c1944deb860e01341954de982a213dc2594de782f237962be86649baf03141e04dd5809a0d146ea485389ee375a418c853106216fc41748538b8217144294de380be1a263448de18e66199a352c7270d49377628281770afa1c32370c6f90dc11a8639886a09bab37546ee805e8db7351c36d4ddf860e0ca4368c05f0da2377639886648e831d043a186e29bb70d741a18a409bb30f4c39d86e58e5e1b926ebc5970ae93756183814d0d221b440bc85ed0655374e0a5868d02b91cde16982ee8cbb1cdc32e86fd0901374639d872d8c2a197e32f872c9b830c1418e46878d0e351e39886d082b3052c0ac4bd7821e042408d8bd68cb3078c2bc43d789d6145210dc6590b2e133c316855b0ab218b42cb864d090a120c32782c5099e0f5c1c5844b0af6361c6a38d7d0342086a1ebc4cf070a16c42ea85d707ae11341558d3e8b63187c2d846598b2e133c316855b0ab2193c32682c508be196424381bb088a15ec6c38d471afa086e2eb821b0565354e18284bb069e0c7232cc64f058a15ec6c38d471afa06842eb8225038116c62d8844c8127174c31a408f817e0382005c08f0016024a32bc2e51aa5173e1698dc08b93173c2e484b28c6f0b0429b862886071bfc38086be81d3119c31b40e381c60034074430186060a7c1804007800e196432b4da780ae369a6e7c6411b9b350437d4dcb897a05626e4c2571b71371e2d782550bed081e10382b29b8b118c1c74dc383fe096a6e0c2bb05e536fe05f80fc9b7b06840e046cd8df21b326ddc7330d1136e62d785f69b6f13bc6d94db5817e1a3e01c822901c9196e32d868e865f0c341974db3861a0cc26d7c30d1b5d36c628e85749b5f13f41984dad82a2062206cc0d301b200826d5c4a90bad36a60d081e887c3118c1f04da789f20cd618683349b4b0c3427e83349b47054427e81889b430b1c17f471f8d9619ee38f867a8e331c9c38c4d9f88c20b2c6cec61d0c6d1b9e39986c68db31d0c37346618cc21b626cdcd430df9366637387430e691bb638086ec9b2f197c375468d8d9a1be43464d958d8e1ccc38746118c3608f43084d938b820afc3134d918a3a156a6c7c1a103c9363627685149b17132c2eb84a30a29362624b85f29b0f128c25485749b0b125c24c85749a9311d46a44d8389e617ca6c0cd410e6935fe23a85670c7535f616282f89af70a3417c4d79851234f26bbc27505dd35d60a98155056535ce6b782f09ae306840e34d6f9a6a190269cc5671a7135b615181e49ad7187416685570c7135661688d589ad3057c16481c09acf031409e46a98e721aa26b2c30f062211326b1c3b707e535860ff8d5c9abf0aec4974d5d83420b241594d5b9a861af26acc1fd0491355e142812e9aab036c0984d5381ee04f26a8c4cb0a2915f639886908af715ec250857c8d831d3417786638cc61b026a7c5690bd618f26a6c6411a97076c3a4869f8e461a7a6a4c5670c81351e16f864e8d3b1d0c34e4d45817e00826a1c7390e6d35063a187409a7f0a1c69ec2c305f134ee16481c29a730b5423a86411a6f0bcc69ac7410e861aea699c3770711) (q (ReplayFast.packedGroup 6 0x389e01480609a4712a424c85da831300f402f40019c4e06245e28d230002347c26c8587005a33fa750cea100c11c4e389805e9c4f2ed4000835d1a3d06260008d1f176a0d740008d1f1d4632f425e8d2309b2062475b82610e22389a0c4c1891a1a2ed401f804118a2399c6614eb79c5a3aae02f8bb49d4f3aac5da4ea39d4e309c69180011a3e13645da8c950b0e043c75180629d4f00dc0a78e2d031234341868d230002347c26c8bb51d4e2f440358053004202fc628803f00be098438885871c853a9e7168cd5176a00f469180011a3e13642c4805f1d4709843888e439ab233fa716c6ff1769389e282858919a906265da80431a46000468f8005097633fa002c4d90b0e0e547134001800234347518d230002343466a80051c5a330a002cd23000234342708bb5031a32f40138eb6800300145da8189000200fc0208c5119860cc47538d1506b6018c33386e71b7633fc33b8bb5066234541ad815100a60c347248eb9178a309c0358e428313348c66a8bb50312309c0128ea900b619942be8db71986199c6dd8cff0cee3ae62638e991d4b063c6724189976a389437f81889c4b2ed41a88cfe83133354691800500a60c345da805f0cce199433486e70afa1a9436f8db7198605447128bc500d600d40c48021017e3142712ccff1c9219de0c68cbc831303ac6918cd51b6e330c0a8800500a613bc186806b006a19dc6d68021040a063c0c4825c9b6f138c7124677806a335469180050b16072c0fa81ad00d6014c048837d076632546db847f06c23452002ccd51a462ed45e8800519ca3a942be8677031e330a752c00519ca3ae45da803d0cca017c02d8cff1d4634345da83551a2a0cc47524eb9976a009c0c88cbc800b2ed400286ff805233fa33bc4e30dfd074e1078eb8800b335469181d3176a00f475f86651d8219dc0024ec18732348a75fcbb500be016c090810d1a2a31441988d0d067e33fa75ec0571b6d3aee2638dc09d7313140ad4e49898e392275bc3951bbd14a61bb85289d6b07fc12e4eb389de08d2758c11b1929075e271804103ae017c757cde502ed3ab61aa8d149d57043c64a4ea9976a040c08b8c5106623452753cbb5031e0cc467281211a293a967508c509d470d145da4ea18212325274fc5930686141274ec2dd1a7d389e7138dec9b2b37046ca8504805700ac0d981589d370f3c6954e99806208340ad4049809208ec0bc4e97859235c274ac08507193a4e16f8d3e9d2336ec38785049d1f1b3c32d815a82930bb408f81489d1b0f2c7314e8b841a3392738cce5041a309a3ffc39f0ffd0fa61f4834106550f3e2758e70872300cc731815b07860f3a1c6c38d087a0e42716c4e9009a07441ca83c687b7078427b8dac805b38b401643d987b60f62744c0bb020a03c2743c4fb1b913a1614182f8837706ec290806c85f70b7417d4e838b26161c658409b83fe08aa04cc1a90965001604d800501313a06250855880db01b40d54e7f8702354a127c24f01f91cbe27a8334808b01143974803882e10144014e7d88be0e22399c0d5018d00b601687329cf7130c7314e7981da0caa73bccab07d632d273ac443091539ce17081389ce3166428a4e3989da38e2737ce2f065539b622184869cd71b7c3644d3983e634e272fc47702753956547844c9c930e0c6e04e2d9b2a356270ecd59097600c438786e71cc5386620284171145375e26e8dec9bab011472f4dcb89be05da370c6e10e21356625d850499771b6c1d847438b26162c65d47399c5a38da399c3831aa50f1e1e38df08e5f39ac27481cf078d0f5e6c283d68e4f361c19447258c960c02391c477027d0f1e36b83c702ed1c5623c84268e1735946eb44e589ca3752384c0411c390c7e26f831e8e0f12dc72a421b8a3a086a380c03d1cbd1bfe0208e328927012424943ef860e0fba37cc04d1c911bde0a58dca8de7046c70c40938c3a024a0aec14b02b9056e0a5815a86330c1418c431b860a0c6a190c30506411b0e1338d5882eb05340ba432b860e0caa0bbc14d02ed02f636180bc8d731c0437f466d8d7219b236ac6f90da91a1637c86848ce71c8c33945ad8e5e16b228dc7390a3519e639c86788ce31ce433846b18e861ac2337c7430cdd1aae3a186aa8dbf1c9c36f46838e4e1a0a33ac7330ce916b639285ac8a371c5428d44958e161252378c70909291bbe3838494886f1bdc21b46b38de610da358c6ef086d19e63788436853b1acc14e46718d620a7205ec679017901a633880688cdf19bc03446738ce601a2711c62d099e388a735c4e9009a0e5c6f64e37809a38da6fac3491be908d61868234831305440c44dfd8c3e37f26f8c04d1be103a630e80e89cd30b7c6be45b78c3e16da0d5c15303550dee187837a82df053c0b745298c4214a231ac61d0c6918ce30e863287830c441e046398c3a18e26eec4f90665368e02c8da29ad7119c6b54d61855a0aa412d46f583c215ea0e4c0f3004107160e282a303911a5e21b829d0d2e1bd20dfc1bf05651bae27a8db28d8f14742ac46b585c6358234bc7010d690f3e10580e4878f1ae434b432989e617c218fc14d03a216246ee431d80620c1c34986970e661ae436386d7063a0c7c1958329079e0f1c2388371086e1bac1f94e279c4e14126dcc4fb04a636e2733c0571b49375e2d88dd70899399602c8da49cc7) (ReplayFast.packedGroup 6 0x34ac000800b00d2139c686805b0c2e33940c78cc309d2389434784eb176a2c3c34b81170206145425a849919fe15e418e83ec8d2f0004005806909ce343402d8e251c5a1a3c2758bb500c219942be83ed0af2126428a46179c4a16b4716800100d21a3c02d84eb176a045403086671b76074c6938d510b7b016c69580008b5b32f4000806900b6133474d4517809e35121f6c68f001600040e581e119860dfe274817680d333545da8cff00520c1402d8513066e1a3c00084eb0016025458786eb1a1a0dfc028804f198631440a684e9117a199c33286e71b7615f46a386f91c6e05dc6f8832b19ca03bc11f81cb039a0fb40c880070af232f41ba8517098e1c147248e6302b616f42d6806886ff33fc3758d0d176a00a402d8513066e1a3c0058001161e1bfc65e84c70c2e314445e86670cca1b9c6dd857d1a8e3704731815902b6115c15e81af06fe1bd466184e91c6e37c4195824303fa11c41db8696917b0cdc3fcc68f1d55185e5da868f066e33fc01486ff197a131c3378617178919be6f1802a8c2f1bfc65e8cff0dd60d9403b84c70dd634345da8029066e1a3c02d805f0cce19946dd857d02b2056c0d786170cde03f411b87f91c6e00d46618c27031e3a2a3fccbb50052131c19b868f00be199c6dd8159035a1b9c6e0837d001601ac048466f824a049c738461780b62ed401484c7066e1b9c6e0837f1b76056c1fd814b060a1a3c280800b012a2c3c05c80bf000e309c337820d01621ca430b46ff99fe2ed4014805b066e1a3c0c88eab19ca19a43418c950236392a347c00100b613ac5da803b00860cd4686405b80022ed402d803b0082010c6618eb91a19016e02d86eb1a19016e5da86ff00b50f6e02883da811b0f74347405b992a347c26e8bb506963aac3328d47065615f40468cc31b9619a434182610e22016c66a8bb51a3e0d2c26e814503e2390a046c7f9197a2ed468f834b1d5619942be84dd1a8e0cac02d86690d06062c66a8ce51c96325202dc7f9197a2ed445e8bd118a2016c0c5808c80b7330c0cc8e37046e36fc02d4bd1976a04340768ce51c6e062c66148bd801601440278cc318a203b471b47f9976a1bac68680431a3e33542c987128e0313d472e46eb8016014c39780008d4f0b5c0ed869f0539139e02986ea829300dc05b40b187a239ea046ceb119c9016e7538c26801705247128bb517a200f467f802900be19942be800b1986016c65e81910161016e5da8cff005238945e8803d00be199c373814900b602340948d151c3e139c0918c5101fe09946dd80c90016330c587815902b60af466a81af1ca208fc12186af0d4e085a046ce25176a2f4401e8cff0052017c332857d0016330c3fc81491c4a2ed45e8803d19fe00a402f86671b761b9c02d800b1986124426f8dc11a3e0df40c88cbd02b206b466a802b178a00d41c88019016a02320a4cce51c4a2ed45e8803d0016330c64a811b0292314411d8700829338945da8bd1007a33fc014805f0cca15f40058cc30292343427487f88293052445e805b017e015c07e48bd976a339464a811b1c4a2f4401e800b198608dc380ce5119a905266728e25176a2f4401e8cff0052017c332857d0016330c0a48c510df2379c7228d0d09ae347c0978361065905266728e25176a2f4401e8cff0052017c334868300b6049464a8d1508fe052466a44e79c4a2ed45e8803d19fe00a402f86650afa002c66184910ff102c668f870119a9016e0058cc3176a2f4401e8c27004a02c4672811500b6199c71986e718a222f424884e909be343468f833109cd22f65e88bb5007a002c6618c27004a02c46728115117938ce332867d04763a2245ec05b0cca15f43fcce3319a902c661380b11a3e33540058cc3176a00945e8803d1baa1a54130867786ba017a058cbb5004a002c6618bd1007a02c47548d0d09d23354719869504c20d1402f40b1976a00945e8803d00b6002c6618bb5032232f40128bd1007a199c33286e70afa335471980b1092213a46938d0d099619dc273cd1506b6139a33bc00106c23a6a273cbb5004a3a3467f41b38d2a0cdc130805e80173a8c68f800b1d4902c6262821300b61a240ad400b80163a8c68f8bb517a200f42738cbd004e3afc33386e71b76074c69380b118a204347608cff041608342638c271d5a038a058cbb51d623a8c68f8bb519aa139c65e802717a200f475f86671b76074c69384cb0dce002c75b800109ee3b041068c27017e145419b8677178a07140d980b10ff119de01a8cff0723131c1c844e79d46063468f400b99fe3a8c68f8bb517a200f40058d271d4a2ed40148ebf0cce36ec0e9867680172ed40148bd1007a335407f800109ee3adc7518d1f1d8601743338dbb031a32f4263802b178a3a8c68f88bd176a00a45e8803d01fe000427b8eb71d46347c761805d0cce36ec3738dc106fa002a073c4e701cd002e7518d1f031a32f40ac81ad016a002a761c4cb066e1452756cbb500520f0c1ee8ead1cc53b065da803d004e016c3338dbb02b6131c67f48bd898e19da458c8b1073e22f2751cec119fe13745da834b17a200a47514eb7976a2f4401e8eb70b022ed467f83570052017c13087111ab21374760cec11a19016602c83349d83000402c8eb989ee0cd275bc0011a3e34ae2cc8d2a8e2713741a58027097a1c4a751c3971bbd))) (q (ReplayFast.packedGroup 6 0xf8204ccd7501320aca707c0371c1d3d8e1698f629ecb057c0cb4f6385a226527b0c20305653d7e24d8d889ebb1c643454f5b856635d40d284b29eab0b247aa40ab827a04fc02780aa9eb3006407e407180e206aa7abc16b03893d560e1821984320aca7a9c1a50a513d4633182f08d370b9415941b78d3606da7a7c15f197a08aa7a6c27905e11bfe164815f0dfd3d2e22383889d6314c4758416d859205b47a4c1a103853cde2b885730965351616c8d449e53009c272424d867a0932782c4df1e093bde0208ef69df30d2477c438f88c20e3a002c34300093a7e26e8e9e9c870b6c7214f0f88d63cda262c4c51e513a360218f0e9c33028c05a4ce5859233921f4c04b07d110560188e8c849f030c1274133882a386205ec133017916b616c85ac9d7700cc75d437f809a0dfa71dc3551c7502c601880b087df012c1f74f4785c21c8a737c4d11cdd3ade1638eb69e8b11dc20d84889e870b2c06d85d3045d38260bd8e088b5b11cc2d64f4188de120279fc17f0ae6363a120cd410c8218f421982410d5d3cf6154829f03853cee0f887369b43191c6d04f3988ee192c2454dcd8902373431f4f3787fa358a21bc37108ae10da79ac42d08560b542f48e6d0c7d3cce07b82e504b132f615682a119793cc615d86f49e5f155c0744f2d82be066a737c037037a05ba14bc4cf1df9093601484bb09ba093403086670cca1b9c6a38e6308023bfa126c4dd005212ec209840b1cde398a125c24d052e092a073c03501cd372e0208dca9e5700cc2638e629c7b133c71e4f298426056a793c20b0ac53c9614681929e3b131c78e4f23810a15621e3c04d078d3c760198f1c9e4300cc26381589e3f154c045432d89de0cb278ecdc10d1a0562781c3951e050f1e27483c69c47166c711400b898e002a78dc809019a1fda78cc66d00c53c5e26e84bb1d3d3c560de80909e2712ec6e04f11890e1932787c33f1bd93c3601a80889e17131c0198de39bc60562784c10d00c500b61a7802c9e0f39ac6e04f05896e14120facef103e916162c2872183a21c846db402b8066131c015868d1b8138fe28e8e3e8e6301043988db69b5736ac2ad4f0389c2377a389c0430e250c7e026831e9e03010402f4eff80860caa77ec51d1bd10da6186836884a7094c2f94efb829e05440cb4ef980863bde09080609deb12842b044958cb61252779cde100bd3bc66dd86a29ddf395c02f4eed808236da348c1d109c601040fa869102ed3bae28983669bcb379402f4e919d221bda049c4650596024a2a0c5410a9612ca774c4cf07bd3b9e310852308993b960a187f69dc70c3c1c4453f8a9214fc2594ee18b9617442594edf88de39246e684809dbb128c24b85da9db70db41b284ef06693b6617280f702713b5e16d856d1a993b5617280fb02713b4e170865493ef0ce41a88b7c836f0ae40f681b683d70e7c4fb41e783d60aa40f341b7833e06da057c077015d3b462a783889d9f159c6974ecd82f6097a6b0c2e302f635840f24ecb899a05ba764c63f0d12330e13a8cc29d8f17a47504ec58b82171450b4eb788c23ada761c56d1a96190a760c4551b253afe1638d9c85fb0b1c32482fe85130b0c14482fc9aab106c6aa4e9b9d361cea75cc2df1af13ade3248d9c9d63116c31446b78bd607f435b863e9d5b0b0c17e466f858619ba755c6150d1218fa754c17b03c93a9e32383009d4b067c0f781b68c6f116c31b4ea3852e085a750c3b708020fca74dc6e507a93a6616a82ee9d170b5468fc4731a3d3a262f48e8585aa18fa73dc4cf0ab139c616e8e849cdb045c1f94e5185020be2725cd411c9311bc1ba4741876e10042f483d50e8218fa628c2cd18a1391622f84869c6702047194e438ad21902719c07d004138b60af8192871f02142ab838e8363116430a81b10c4d38966ad86289bcf021405b4c5188c231426a2c5eb0c7e1a243094d2b877a031a628c64518a1349e322848c9a3f17a431f4d158e6a364a686c73b0c4d341e0af8ce519ff18b40e14ce582be08b266ac2c50cdd330e2e28614997b057c0e14c95851a1c921c7ce6d071d271e2df85c1138d31462a88d9c984f154c04281c697a311646c94bc588ee195a339c5ef03fa19ca5dac2c70cdd0c76173831c961f15b432048bd8e8a1fe66a18d928dd71bac4a146ff84660ab40e146f588b216fc31346ed8bd634ba375c56d11d11a5e6c086268d1f1854344c65f0e8d19ce35b86428cdf0b7c17f46178812341a2dec32507ed0ffe23a83250bde0ffc1db83f08b5b17bc31f43ed8bd603b4124439188ea0dd616c85eb0c7d0c760528722853b11742444243851a0c0211fc0a503d106c632f873a835f14dc4ac41178dda1d2a077c37b089901a61ee856280b7015c197402b898e00aa005c1151d321a2403140018002002c02d806909ce343407784e91986063c1c840ef863a38942d68e2d0002002c03484e71a1a1a3c02d8095176a2c3c08b8c5119aa19bc1c8818f19863a840a583070cce19946dd857d1a8e056471b8ded065606c40d78243047e03bc14e800706ea19ca1c8c00b0b5a055c02d8001032634ac37a411799aa000400583ed0cce36ec3738117184e02fc18e8e250b5a055c716868f176a19bc5e2803519fe0e4409180f707b6064a1f6ce251c5a1fe218ec5bd00d2000402d84eb096a145208bc00100b6) (q (ReplayFast.packedGroup 6 0x37ae2748dea8d1b00cc3464dd39ba60c8200ac0151fa9417e04281c48d1b1a34190505d83fa3ff282dc2bb1e82373437e87031a86198c7c9860105e1410e6e88f92a0770b147384f8783e60bba2e4c2c70c8e3e1a2cec451102a1d3c3a990432076113c2ce8813074e206c2a79031071a34cc22383790b920f946b58f0ca0b3206c1d388128b3b167440983a70746206c407850706cd16762ce88128c5f09d4752459d88a220543a78753208640ec22783a71036153c1c68d330b3a13d42e483351ad6413a2cec54f2062111c1c6806f1a664164166904f01120cd401a84ef07ca18bc2ce50598a9e1d3c3a986af0b9213bc2d045298a8614a282bc47920ab19547974e9b88d6101424045c797a2171c74d4f6d8bd20fda77cc2db1b990936021824c8d57009c77c463d88de18f214dc28b0d55034e069829a9e8b11547b64b0f85b62c3a262c45d1e890efe01784c4841308241df474188e61d02339c2d90ce51ade16c86b69d930b547644dcf88de373c2405051a0a202425d2cb89069e2e9243bc41710ed414e1608626a0a3006407047998d12403a3c0c7810b7e1e62827c01300120222826c4fd096540f66828b89207a2e92825c2cb0c7141262378e84845b0a9c14f822ca08f0304070503f829e40fa822c41d06d5410e22a881ca083368c0cc4733877a1cca81dc453102140a610190289ebb15447e946a183a21a8229dcf5d0a75341681d8cf9067e341281fc153038540f619e8b96a0770d2c1ab8cea9c43133c7108560a073132c266822c8d43138c350503788a6114449950358bd6242a10ec2c904393b7e76f880aa0670b2c77086389b9b11bc6e6503188ce0e22809c28b01b6404a812c14f204940be04180208e670804399502d893e12b42b04ef5892e3bd2815c45508a624ea814c5cd1bf93d6e1648f5aa04f1154228894c9ee300d47b8502582a2064a6b3c2b90576235210fc4171acd086610f8218a0473b944065021855a0a8c1194a07880a10345034f6b9aea3dac15944a38946125c2ea501f9a8618da44dc417081a226a43bc40510ed3d660098f589d4b0b543608d1e8d333a9434c8e429f9b3f346c94eb19c863604758467183fa19c280ac4d30bad3fd60b784d1071127067fa90151381407614581650325345604a8ed8886710cc68a501b8d8216b26adc2bb04ce2f446ad8736a0331a2430c4ead850e3ab2321c2d90c8518962998624a02b0ba480a5017857618a2753c381142510ce15f81d59a82075421983749c530a347534671833e0af433846258b821892700c4a31c5136466c8851d1c013cbe1668f2ea02b3fd413c888ea02710740985011859a0aca7d0c50f1f41403e2f684010c2940361348248a0170eec2fb4fef88c60f926c7cd8f1fde27026c7c27504d6278a6b9c17b05c6363a2dbc2d51ae50efe1df85b6a0130b6432185ef01da380a803c61f04120aca802c5650c75400e15b8fe89ca30b74728464388e6190a0eac1fd03a940060668948832b053c0a881949fff159c4d44d7b85c235ea7fec0ed1fc93fee17082c505fd07562f581d49fd30b547f44ff98d763fde6a08d1e9feb09d413b889e9fe70b7c7284ff189de12ca661c40119853fbe13789b88b5f16bc76e85f29fdb0b846d04feb83ca0a141568e089fd309d41784fe785020c02396c73b04ee1cb27f2c2d90bde380c2d64dab899e36aa7f1c2050565085e6c08d1e820f07f43a287470d521ab432f82170492041c30a4fe18996175a045c01b001e022a7efc6af0ca93f7616f8da09fb70b546a44fd987223f5e2f5868e9e670a2c7994fd5801203827c4c1651f113f4e16585d31fa3119431c4fcf866e3aea7bccf7912393f3621683f29f97133426582309f93133c2ad4fc782a605440f24fc589a2156a7e1c17f03cd190e2f7864281f703ec07c80209e6707fc7994f618c3e3d827e0c5eb121928962098a249b1316bc6c485d49f7f045c1f84fbd85720bca24cc4990ba93eee23985ef0b5a100c1db80ed1cd93ee639a86f48d3707fc34d4ec388ea3b0a7c5c2c10de91abe233854f0c71076616d869d03b11aae06b8f8a85af1d146a741d585ae350435581d50d5d3ede2788dac9f6b15a416d8d4b1c853ece1c08eba83b70b6c2b481da9a7b0b8469e4fb185c235e26cec6551b390876156821d0385353e16b8d4e9f5f129425585749f5b0b242e885550c65167e32385510b3d3eae2f58ce89f5307fc12c4f1f9e3e07027d3c13d009e04fa7d2c7351a8216b27d1c1d119313e8628484b29f3f0ab40e04f9d8ada32627cdc4ed0be53e6616d8d1e9dcf0f04773424b8d5a092a7cbc2e11a7d35762398e428a9b0b9c6ae416d8a9a05b26b1c4031ac53e5607685ef04953e4e15d86269f230ae4468463d88ea25020eac1d50c793e3e0af81c49f1b154c0e24d078596341a7c5c16504613cce0bd8f329f13035c1154f878a9e03a2587c475161d3e16093813c9ea33d443a64f8381b6080414d4f8182aa3daa120c621034a0aca0ecc24103b1072607a81c8853703cc69541d5853607541234f7f840235727b9c0a91ee506c62df841303613df6137890c9ef7144c7964f7984f209bc44b4f7788c60e2204cc2ad054602627bac2ad054608b27b9c0a700413dc606880209edf04f424780fc9edb116c49b4f6b840200827b4c4631e960f7a7b3c0db083a) (ReplayFast.packedGroup 6 0x1394032816715da06345758ab90b2603940c58acb0c4218741b3812106fa0e0c2b081bd14a9048625d80291b821b2436786df0cda0ecc031847901fe048408a8ae9085229a20b3c045031a01940a780b109a613945758ab90b261884225861f087e14ac1c4836715b20e043ec8a131bd21682058c0451cca02c4295837301ca0194022818b031a2b2c5758ab90e0e1c44130806302362a0a058c4b906e60394022818b0a3613440b48167159e2b7c55f8b0d0e0e1c3c38886e704c20b5c0588f0900c60f0c536823d14f5146e25c8065008a062c0a78af109cb188430f830d209912e60328045031a188430f814f15d62c0418684fd09a212ca1b9c045031a062c03284d70972136c1b984e48973016457543738bce0734583860b15a90396032804503160634310861f029e291451d8a41061a13f41b984b280cb019451e80e5008a063452284dd031628ec30f861d0972182c5258a51202a17541149079078628bc2c08e1c897301140c68065148a062c51d837389a62ad2072c045031a019452283231bb501961a28045031a062c0328acd01ca134c1b940e5808a06340c58065159a010c56e80e506e72c1430081cd160d03960148045031a062c56686210c3e187480a85d502be08a41e18a6b022a018433386e720c20c6c580837d0ac101961a584dd008601140c5806515920dcc0728d5886e700a4777406580ca01141b984b90c0a13960e68b1a8973010c022861f0c3a134c25c822909ca389c33386e70baa0f0c16b44e5822a04345308e870c0a29ba25cc61f0c3a40521b9c06515c60dcc07f8121022a043456d8a6714ee0f746da437386960dcc78c86d687df08a47374373808a0d2c1b98a7720d6187c27d82570bf50dce30f83ef1cb22b92032c045031601920e6c61f1cb103962c08aa080cb187c2fe860b1cb22b52022c065008a073454f8aa306e62a9478b870f0dce07340228a3515460d5c0328373154a093455387bd155e02c4532803905ae0f0c094822301ca02fc53a80430e220984713810915010dce3de8aaf067a17f4558433d8c3e12e2195ce6f016d0736195870d0afa01940e680450f7a292c2fe8a4f0bea08dc12a8e1b14610cae0e68a3d00ca073451c804509be0cac525861f0bfa293c5288373067a290425cc4f90be10dce30f861d1ab2396c2c08a490c9e0a046c1432b8f7a019216bc4bb06ae39020e6c0650f7a07342be870d0d2a098402284b906ba137c28282d70b262ada0e6c04506ba019430f861d09ca019402287cf039a1c4413082d70082019402287cf0e2209846db8dd509be05e411b8dcb0396296c195866b14ee013c6df805f004a299a195cae10c4241b457242d780523c020e6c4b9008236dc26f8179046e372c0e5832b0a0a16041b985fd0a3600a41828dcb039a01046db84df02f20534780866704c21b9c78982d71c81146e30f8ae51b062b821b9c57b16250b5e2dd86f106e6146c16b47cf89be01040bc82370f7a2b0c2fe85f515891ef630f861d09c91ede2828e571e01139611290148657163c7824045865601940c88a451552010455e8045160636dc34a826100be00a456e404580ca06441958aa9008a1c040c887b720de13923dbc19109e613965838aeb148a2b7401484e4808b2aa455e862105620aac0f18a5f0afe011427ac4f515d50cae0328191148a0d4456e423d81fe17e2032c1990f6e1ef415582af00ca1424276850b09d6096c11e9079065627943e0c5e916410cae2f58b20847b0abc155825b029e13347f8834521022bca032c14f099a3fc43db87bd0c42187c259823d15b200a41a8861f0be22a940208af31bca019211ec2ab055e0cac014833f20de096c3e082af0556096c11e907f0a2617ac3e7507fa0f22aca11ec23d0e7317a439c47c185620aac5628ab109d241fc2898faf03ca2c5c0e883c70ace1f0283fc5150f9e09c43848b2103a2166458b47398e7237aa195c61f065617c4572432b954613a403286950daa010c2f4834506551ede84287bd029e2914266907f0f6e28f283fca3514720ac415582af09da13ac12d8a4f03ca41fc52447b79fe2188430f84b30f6e41bc52747b7947228d431082ab055e178411e825b210e1f3c3db85132105421e19c8a409fe3188430f830d1fe12b4605f812501f92ad63058a4a8f7b1ef45644aa1a0f22b5a3dec1991476421c565833f15420ac4155814f099a2ad43de85090a1613ac0f28ad103a20f1c844c56713491ef655a8aa10c420ac430f82ab096642240f28ad103a20f1c3de85670a261f02844cfaf0b322b5a3dbc2b1055615940e881e50bd61eda843c6210c3e053c1869085159a13347f850858a020662841c5751491389e1ab8e26a1030ac415581e515722a94577907f847a074483ec5e9132541ee573833f14a141e615282ab0c3a41de17c864e9f37187c7cd4af195e22b2a83ac3dd0ba92bc63058af0a0e72b5c3028b20a0e3161c560506f8c3e17c2836c4f30afd41ae3028ae48e0f1c1c3058b0c878f07441e344b9897612e45714f07870212fc78383b29de306d40ac48579de207e2425c84b10ae14dc424484b8a6a14cc425506989d613dc0cb505b85aa115482d50678aa6168a832c47720c70b8409e5061805212fc7314dd3898e374a684c58b0e412e9e5d3835b068a34225d3cba706822e8a7eac02700bd)))) (q (q (ReplayFast.packedGroup 6 0x11454e802709ba12f412c87390bda062c77f868702b1062e0d6850103160d2c0228a9d004e137425e8307029618742f685e51dfe1b4c36a8dbb0e0a1c440ad852f0de2082c58885811b55096630e85eb13cd09161068af5158e00441a584dd008a2a74280861f048a1bc40c585890b1e2c6414b8b10848b0d2c0228a9d0086009c777420d94a209140228a9d15ce131c019820d15fe2b1c12c8b09066229fc01f805f1e16199c0da86e7162237041be806909de188430e84c90a2a063c1b985610b022acc58c81ad0e4109665288ac7048a011454e8ae7098e00cc28d8daf15650916573835114a1083619e8b2105560abc573820d14fe0fac6d78ab304c609144f2835514a1083619e8b210c063af4584406980d22b5c1068f9b164218043038b1d07ba2bfa106cad7008a187c152861d055e2c242dd860b20e62bfc58e85f31b12125c106406980d209646d78af484b30044034815115ae011454e86210562187c15282af04b22c2427884b30996132481c8b1d20f62c4456381c3041e06d44b2425980d2187c15582af04b2396412e425980d2095c8394069846e2b5c0228a9d14a2009c15582af1566096c12c8ddd15ea38dc34986951b7609840e986ab163a2bfc034815b1c7212f4584475789da17c21eec0450c3e0a9430e82af09962a847f0420d9c1a0f741154069808a2a7430e820b041e083458e806914e11d4e76289c71395134615682a3045512be008807f205d12ae2558c35169a040c5f244ab97ae2ca40808b3e86d3226c1b444a58022134477e436994122834201889e86c73d0437d8d411d110c460f98ea4861b17a476440118f0e0c443c684a5095e17c40088363061a1dbc3bd85e9064a1e0457987e6862312ac008c9ab06d20c440084741814a3b62188c41f06c50c3e2df84590e810046008875284a702941738da8847f0adc13982f082cf0b9c11f412186a20ce45a84011802204843c6401182ce11e4008875704a61954527401180221dba0b3c0110ede04843c681670eae293a0b3c1210f1a094c328830f07521dd2090c01106c6059c3b787e7061a04820b3c363002211dc245845d08490046008878d0eae004419b89ab04a61f9418686551936320c6448b5b0fba13840148dde80230c4418683670022059c1b1401d887e1114245401186c6094c008801d0fce0a94327859b016e1fa452f809082cf106418881668eaf094c3ab876a86d30da43c64a6188de390a3c9c2c51ca1156605280b484a7094c3c989ab0ab11f763f2830d19120e5464d425384a629843c647a98dce3aea2acc2530f1a12ae3b783a30ef5127620b848084a71f94255849d061a0d8c3ee864b0c92121424185590ab6297c3d48d6515da2c2c1ca82528ab31d4c16283630fba120c24286490c9612ac24e8ab5010a15643f387e985622a0a3eecffb15aa118422e849d095e17543f2830d08be12ac008801d0ac202442d187a91a1e2f1c6928d011a520e541c187dd0fd12b6e1a1835d170d1e063f2830d1a5e0e546894167893a12bc2ea84a50be21e1c3c085e91a6104860b3812095ab11dc2454acf9b0218da566c459076e03342e34acb85ca04f2564ce611ac51f963a987e50f1a12ac252831d0afd2ad66b282a5056201140e04ab1850639a2550d075045509ee161827a94cb0b146bd47f5897600cc6ca47e59f5e1dec1d189ab0edd1ece0528a648f531ea43fa87b30a6a1f92541c04503852a0602282b1054a070a181c30305e11d5e0a187568ff31fe437e4633859a1544319430f88ce0c3a1e5c3cb17d529ee23286470aa23afa53bc5511e91299e143830085f70b54533427b84f60bea533c2b71ff23fa251dccbd19c928c616d8dce8fc317c43e0436994c21e4a187c30f1da10d8e1b4836314610c46230861d061e0c445334369861a0d9451d836914611ebe5878d811e611ea63d487e10a6e1eba3d4c5310a661ea2518ca310edd29d61768cca94df0e5428c856e94db06d47904a6788ee11322b7c4e10add0d7e682834906be0d54676453b897e00cc0da853b1de10d1e19d8347171528c65188a6694d700cc6e9435386a62e6252dca5b18f9299e1868a6717120ce45cb4a67861a0d141a88cea94cb0b9c09f4a61874e1dea1b1c30d0a260d8a52fc45f1dc5296e19c8c848adf01340e8856f1b6d293e1868c830672322251dc4a5093a1452518c35b061a0d341a08b868b9f07c42e74a2f9a822c3a4d5c30d1dd51f9e24284831ac91f762df87dc8fb30f4419047cf86ba12ec0148dc11bc219da3dec51d0a4207a23dbc4970942157233bc03d0ced1b7e01f86de82f315f46a38e7902f11c1e02180271bc51bc625e85048dbf009c08680608d930b0429984550c510f361c1802a87970f2c5f383c917dd0f2e1e683cb18fd19ae2608ef08c0b117424345fb86020be4163864c8bcf00cc73145bb95ae183c5844585882e050c82d44b98972370228dc4df0b261eda27dc5830a7912e66f08f00885318846fb43738c4218742ca855884a71f9c2c58abe808f011c1cb8dd6847b187c27d825283172c242fe8b1c82d315b42b48a1482cf0d1419c8a3c824329041a88ad881cb29045778ab915da02c6020858480cb162c0e883951355011602280b1066e36bc0588065008a0634520835d15d502c60328045029e02c426984e515b2053c02280b109a6) (q (ReplayFast.packedGroup 6 0x82072c3511f65011e1a18cbb008d02c60588b5106762d3a058c355069231ea034c4590b8d00b65178734800b00b430e8069000a0a9415580b10a1e41da058c011008a188430f9025096613c40c940658992166c2ad402d800a01140cd4005808a00b40a58005097a2a2a002c16900d200b40028065016203940a58a9f03161c441308041008a3f54545418b89be41c42824169805a28e20a5c065005a2af2072c065005a2af401680e481632af40728abd008a2a2c54f84df0c3e02c455c814b1c6e15f438683290de22b142c685fd157e086c561414b8c3e08dc6c185eb158902c622282ab03ad00160028445055602c409f40e586ba28e2058c44505560f6c128813c800b00b4032800520e22af2002c065005a2af456080b11572011454584bd000a010c51c40b195822af426c80b102a2139451c8ab7008a2a2c378870f1b761b9c25e861d006636541c08abf05ae056c26783c31d8a2b0a058cdaf157a0d0c55c402d80ca01140168a9315ba131c05881ad148a0d44785870700822bac6d78aa8816301940168add01620d4452240b180ca00b456e80451526131c01980e500d2188430f843f0c3a11240588af7029615841be8ebb0d9e196c0ad820b0bae2c141ef83c90416187c30e85dd142e1704582414b80ca2bdc0228a93098e00cc21f861d0892133c7748b051c3e1b3c32d8ec502b502c63108445055618747c280b10b02162c2ad8d85160502c61558445027a011454980330c3a05a458180b102960df43d486dc82d3165c6c887b31081052e058837d0e2a0eca058c61d1dea0ccc5228f0315d500b603480e501620d3c25d8593008a0ac422582a5087e18740a5838b0382157c2cb81690052146c0c584d91e0600b452a8daf14a5062e0228a97079a295a0b4c18b1491052e034806501ca02c41a785930c42052c0b4818b10a629220c5c045146600cc25d86210c3a136472d87f50e1e0df43738dbb0bce3c840ad81ad0ac2133c2e28a4a82d301a403280e50162052c1a78593008a112c222843f089200a40c581690b2e2a5c72d8f030e22395413084fd00be00fc1998a7282d30d3c0228621088a21043d98def02d22a5a0c5c06900ca052c1a785930c421c4c0c58841039a37bc0f080b4839b36bc50a8aef073205a40528a5c831700442c98713005205441a784bb0b2e062c72d870f0e221b9c6dd82610bce056c33b806300be033401f8daf14ba29e4534806b006a145a0c5cdaf15dd052e02281968163011454684bd0b2628f41ae80270a361c4c0588aa281cb019402282b108960a9421f861d03860e240728a8d15ba2b7c0a584c1036a062c4bd89770f4a14b40cb8a3d047a009c57286f709b6178c24a418b95ba0d7451e40e5887e112c1c48065008a03940e684d5041a0044113858f008a188430f8381069e284c0c587d70b422a6425984f30bfa2a6a113c011008a0ac415281c30c42187c54981b5070216444bb897d0f4e0ce42d084f509650836008843f08960e2402282b1054a070c310861f09ae12cc1068a93036a0e043d3420d869e0e043eb41cd80ca039421f844b0712011415882a5038608340e684db09be0d3c1c08977036a2a6c11e8a88841b011415882a50386019422282ab152606d41c0859112ee25f419c85a115d6075e273813e839b0d3c2c784bf03160e04022861d0a0a365438780310dce298c18c82270786158a0c5c58f097e00cc0da8e9081cb011430e8a951602164c01984c7069e03940c58d590e1e1b9c6dd85e702b60f0c793418b89b6137c000823d155503960088b01008a188430f84d5161a039426b84df0966054455540e5808a2a5426380331ab21c3c3738dbb0bce17140ad4065831e0192058cdaf15b10196034862105620aac03280b109de139c2cc86588163096402282b1054a1114155843f0c3a07340f281c303ae02c45248afb161608341ad85910f46062c4bc40b1808a03945488aa7148602c457c40e5808a162c0728a351466291c0e881b512c21e6c0c540e5808a0d6c0728aab152a098e0e884e300823abc7ea40e58b16112c21f82631fe2143c1c48ea701c9098e02287a30f7606d40e88a8883af011455d8a9f15162b0451c835b004e075c7598a5884b30cc422282ab0279062e2878ff081cb01145518adf147a2a3457080b1836a02c2032c0690022039402286210562187c15282ab00ca16042cc859b0a12143c0f281c30966062c1a287db0f461eec2b6820d1581062e51a8a39149229bc523406581ca062c15882ab0852079412c8345146a28e40328a4884b30ac415581e5008a05a454b8a49155a3ca458b4245848a15b42b389ae848b269c2b48a2082d305a4844899e841b011454b81b5161507362cd8f1081cb2a94310861d14822ae402080e50992166c1e7855b15de06b468440e595720114547862115da06d407285991bed01a61068af520f601a20c5c61f0ead01a6034818b156607343e0418b83162c240348245163213ac30f87e0848b00442b2817103162c241068af50c420ac430f82ab158e07940e883c70f76159c7d089a480d3062c584820d15ea01a40228a9d031e2acc5288deb004e1b5c3368f008317083457a834300d2062c11e8ab3008a2a7425e820d15ea41bc2798b19063e2b1a0c5c20d15ea29441a58b21048a2acc0c582370e71062e1068af50696) (ReplayFast.packedGroup 6 0x32041a8835719223204263804104c60dcc7858c9906fa0e040d68e4d00010d5e64084c7004e0d5c28d420788aa17046e88d928013003400480fc830f0b8c0d081e3030e187416682071fc60732103c2cd0c3a0b8c0d0820707b91a1e2398f6c8ce711bc744465d80621f621a3c349068d1966134905c81330aa404c406f870a01ba2a3c5471ea5041e13581068c833e9c7b7462b88e619ca312c2bd0c490fb613883ec84330b6c7614045808a0862158c28b1f11026615880988c230b746d043038606120200dc6110035111613584448c3f192c7fd4611859a18aa0aac0851f19006e0a98155003617ca2c4c5890ecd17ce30e90108aef106c709444583fa3f9217ac56d19350a96256849f02a6053c0e08f23207d047e20f8dfe80370a943b385f30aee0a7c152874f0c3a12b4007801f02aa053c00d90250a620b9476982f508c211dc08f903f06f618b4222828f046603841ec86048be74094132829f054a17cc308903e8be71d7415c8ea50f05111623b8487094e127c0a8814f083e11122bbc2a50e9e14c43b384ad094e15e43c7875f0eee07c42b58cda854b15dc152861d0bbb17740324577858e0bfc5da82dd0962129c2f984ad0aee187c37687648c5f09bc752462b8aa240fa310c2cd14ed187e3af85690f1d185e2308dfe8c231d9c3c787770b12155c1d087708bef392c35d4047872e011a27ac27d09e9176623b813c8b1305440a785890eaa09e416a87831a3e102c2f487470cbe186428081968b1317643b2826f0c22129c25885f70f0617b4674858905d2179432846118f2a17643b2826f0f0617b4305877d0bca1e2422a840507160a2c3b1460b88b216fc20090428bcb106c2f1c45d1bfd176614290248b8f366c74d45898eca1e0c3be8795094e127c25885d50bee09bc2f685bf19cd158622a8f928ab7102c2f686148667103419945419a863b0229fc455090114c60a8815305ce182a0ecc19f0ad20762225c40f06651126253849f02a2053c222c515032d0e263aa85890ef90bde16a8d6f1fd10bd617a879b0f7207cc3df42f585ea1e840f887ac85eb07b40f787d4856b165465842a585ea40920cac45520a501961708d3f056a18741c487cd093e12c42eb8195054a0bfc17b864d0b02019429682f904ca10fc22483e507be04a4140875b0fde41743e94389856a34fc24f84b10c3a175c0ca82a505fe0bdc326858100ca170417c844508aa0b0423785310b820b04225843f0a7e14dc1c487c48a7f170431487351a820dd414087c28a6305440a9852b0b2e18a40f287350f6a35047cc87c880cb001419b861d095a05440a78a99155e2b0c0da8b0d205a01941be8b0515c6137c3fa4445893e12c430e85d7094e171c14085f30fa217ac58d42f7856a0a9417f81951a7e127c15a861d089610fc256864b000a156c222838905ed111624f84b10c3a175c222843f161a176429641959a7e127c25882b50c3a175c256854115862c740ca864b0ab61eb42c88b0c832b34fc24f84b1056a18742eb85410f622c74002879d0f56193422a846f0a26364c0ca8735050235041ba879e856b0ad40a98155058e0aca297c5830c810bde17b87f30a6a1f8a17bc5370a661f7a15ac2b505ee14c418082c3093e003c00f84b1029e17946fc85d70a5e150429f856117f206d460645618ac206d462e810f16c51586638810f16f114be0a78cdd0a5e32fa298c2ff05ef054c0aa82f7056514be0da875c8a5b14bc2e0852c856b35d415a82f785ee409215ac5e50a620b0c256849f001e007c25880df056a175c3b187550bc60c7c2b08c25021e2eca15ac2b51df5182e05281e2856b0c0416182b5093e054425885010bae0a043c487630bc6182c3ca876508aa18ac20b873b198a197c308460b895a127c0a8814f177a33746948cbf198a009c398855b0b2a34b22f3c34f1b2914c6161849f02a2003c00f84b1029e064c17b8df90bae053c29845e582a2053c79245e38b821e522eec15302aa0b1415945c78f9617043f8411f8aae0b3481f41138b8e044c08e811f1651171e2e38b7f02222cba2e3c6f3021e303a2ddc2c5001e054c0a7801b1e3e40fa058c0b114b5163e0758fe48a5317bc2944589819a1d8a2a0c79d0b821ec229fc7590b821d6a298cc9f0ec514be3e685c50fd914b62df87c68a5307f4806451789de397227ac17b1b8513ce425881f104a14c441344e588f2139445888a889cb0e9c1d688a6844f07a411381e289b70d1c5c344b383d23f1c11e42fd85c20bf2009c013001212ca26ac3250c2d0c7e23b831e835306a429444cf85ce029409c44bd856e18ba25cc1ed0e6d12ce23b81c9014204ea252c46b06650e4e1c983950cf21d1431d4495a0ca0d2c7a344298576389417943eb88de114432e8bd087b706841ed43dd834236a41edc1e31ae212940e043c988ee1c8c008813c878f0b2c31a439985aa37321c5c5c104ea410a1b9c02906a212e21a5c06b006a004219ec053065d0cce2288480863f117c245406f8a3e01bc1bd40118022145a18cc0111eb50abe0089032855700447c0429780223daa12cc0111ee103ee00880fa839300440e4423d80223dca04cc0110131089e0088efc8437004479b40d980220362106c0110a7d0786008854083af004477041cd802238ca0c5c0111bf505a60088de88297004425940218022))) (q (q (ReplayFast.packedGroup 6 0xa1c79644a784ee081a1f7c3ef0c4d127e2b683e0892b0b941ab806b0e45124e37a8d811c9112262118c8c88af0b540f88d371c85112e22f8f3880ab030c02a44498ada16da21bc279060510a616a82b9161e07b469b40bf83e202fc2e743338dea366c199405580aa03f2178c6bb0df61cd4178853f0c1a15820bbc5f502ed105628685a6860b17fc3134299860a1e14202829887c3067c03243dd8ff2120214cc2990f090f36050809d00410c26173820d02710c1e0508ed485330c141f08769060e0a641c48d970e8e0c221c3c4550b8e364a185c5e9070d0c2622984550ee61e5c2e487910bd235fc3bc4305860a1e2a14cc30905320f72182c305061641940758785079a365c3a384151f321d8220ac31d0ea10e1e13b8614861711cc3c2430986160c1c1848473070d0c16182876887f311843248488860b0c1416a83f90f09103e22f8dfe87f310241ee43b988c20ee2182c3050ed90ee63228488802f08dc00b430587720c1430b879687c30b541ee40178bea005a182c30505aa0fec3c283dd86160c1c1ee43d38bd23efc68f43b9860a0c2c18383d307f6106416a83b90fd60f762f48d1f08e63efa1dcc30507f60ee21e9c5e3060a1e143bf840107710c163b4830505fa1e5a182c769060a0c2c7a38751014a1de43b083e108b20f742df83d3145e1b8a1f7c5b90c5214ac7b443e188ee177c3bf43dd88021e121e6c30b060e17a41fc43c98d623ee21e2c37901b10ee6182830b0b7e11646ec8f30870f19e43748386837306e40224389885a10ac1c3c5e907e10e0e2078bd100d21cfc21886b908950dce137827104d6221a19dc04d067638c47178f2a86af11dc07d813c86970ae47c3433188aa22f4724414f8066053a0f2c2dd1c123b340bd82ad0bc240140f2431785aa0aec82d845505e2181c306869720910b5e07b8ed90256027405080d8817f1aec6a082d508de14bc05f42af91e2218c0668926830f0d74031400f801e061a155c00f0695004e007801284c7003c1e44259801e125211ec00f095d004600780108473003c157421b801e096207dc00f01f5072600781c8841b003c11e41e1801e086a06cc00f01b1075e007820c839b003c0f04153801e075a0a8c00f0399052e007814a8043003c010414f9e56131c74740df9eee111c1f0408b887204f2032c2db1a99007e28981968037118470a854f1c55005e2f68006801f098c007801b00ca1d9a007c263093e003c0a98017003e12c40a781510ece019411c82c50b7606b40e1808b070e0df4812828d05020a1c22480df0bae0cdc15583e5088203f483142ab893e12c42eb800f003e037c0a783890a5a2fdc78e8c1a854b106c302415182a2053c155806505c217741628ffb15020a942cd819685571d9c131c2e90b12006c3ae874f0a621d7c0f6874f0a621d7c25684a709621ddc2bf85f10f0615b42f48cd8849b11dc70a41d383da067c16981d28473054c0a78e4700c9074e587856d1a9506260cf81da82ef17ac00341758bd2001a0b1cf310e6a350474540bf88aa10a204bc1631e9102362d2851d0b4d01862f48d1f0816406202cc16b05550146277804980ae0cd2003c007192232041a78c6f00c2317c5ac8c8100520164388826103122f2c0288049000e36941b34059800e32442c9806118be001c6488c811cb6326427b84bb0a0a137402c8c8680c32d646408029000e324425d851a809332845ac8c81000e324401480610dce3c4c1c18bc11cfe000404b837d05ae12ec0468c9909b2141438882610cee2f2c035804918b602f601b8f14809336ec6408007192212ec0ad85c5193a18b4024408d99022d6401480610dce001c6488e7f0002025c0468c8709ce165c05a8840812f001c648859318dd02366378007192232045ac80610dce0b5c1e184bb049a322c74f80430e22098471380ff0849019e3168e3c80c331bc387866719022d640148007192212ec72d818919322f2c2738e9f190d01263738dbb1d763cac790837d078606b4710400b89521572003cb590016317c13183570016317c0208c8100522a140e98c5b0092001c34986950dce098436a8ef700c2322c07f8115021a2fc461c80bf066202346438c9d1bd637c426184711b8239041b88457078a2b22024c3511901001e0058c5f008232040148ef303a6316c0058c5f008232040148007190e012461c8331191638ec64e8097092212fc0bb80670001025e6408dc1082a0e041c18bf100020fbc5e040498016317c0208c81005208ec024849302ea138c6e081cb193238fc1c08000800f002c62f8041190200a4368800b18be38dc11c837f03961be40e98c5b1bd637c400380011c7e3e72003c47100823204014814d150a12fc8308dc1076e115c1b880070d66199c6cb8ef707e5019e0e5800b18be38fc7d18c6e800f0dc42388c39029e32041828a85076e0c5c22b86b31b2e0fcc20a8bf1017a00e40038067012e00445e540bd877202f421b41d386e6002e6408b5906a232045ac8029031e31e4637818d18b6002c33386e71b763cac3358f2103a60f0c00081ad07ba3272005c00b17e232045ac8029031e31e4637818d18b605440c486df179630e41a583cd1781002e6408b59031e31e40c68c5b06a2002a1eece231941098e1318c5a86e7098c62f41f58cd606d40fa4357832231e2131cc6f16b2) (ReplayFast.packedGroup 6 0x18da0dbc1b70e79076e1378d4f0e9a198c3a4869f0e8e1ab42f58f3b052a0a4c0ed84b304911d763e4875d11411f260f881ef10e91d3e15b82750e9d1f1e69f8319855214ba10ec6330aa218747d6821d0b9614bc15483190a12169a3a7c74f0e991f1642f85ef10d51f0e2f4886a8f830a0439247bf98a221c23ddc5cb03ad1ee67fc8fbc8f6b075435d47b18ef222ba0efc1a102fa077c80381508aab0b342aa84cb0c711eb6823844c812f0b3404b4235846a02d204bc555012d08160d082e30409136e81e835f09b51eae449826f11311ea62bd856919b51e9e2818d448f4b2c3c43347318ad21cc23d1c86510de0e8443347a191720c7444042078bda081a3cfc455202d1dfe203846f05b217bc3cd842d1b9908463c282110efd1e6e2d680ed0f351e763a38d971ac5129e20384a68f1f105c1ee478584221e140a1879d0b9e40ac81b82d50f3e3d743c782791ea219ca3cfc14305f623ca3cec785028608443cf89348f0b1e7410887a30f42245449d82e11d3a24142d687451a861e123d0c7a10f473fb448a47a1880e24ec25388f28f3b084449a4795806a41423c3c0ed0bde358a3acc27d1f511afe0f888d28b670b2434d448988f2122229fc8f9019a251a108c2110286114c3cf85b304221e1c0a184530d7e050c2298759028614fc43b83988f0f1e741088787082e050c22983990bc213d447247878286114c1cf86bf02861d5c4bf45b38f3a08440a184530f0e1e843cf84530f2a050c23c8f5d0b6640d41cc47a18f0e1e74108814308a61e7c40b84530f42114c20b82d502863d046e786fb0aca35043d18d7311c91e8e53089508f43050c23c8f5d0aa216cc1cc85e102be09f47c786e91e7a02040478eb48f0f08443d0845302861e7a35fc6bf0d721e1a3d0c2d508de050c3b689528f3b08440a184530f3e1e7447c479f880e17a41cc479d8286114c15b878a8117023c045479b8bde39b2112c2650bd2081a108c22504221daa3cac3ad12a1129e2f484a684231d8c2ac83171fda0b843ca8d3f04211e5e2d68f9911b11e5639a8d411f321df2108c453073e084235ec5a50b42154432841758bea05d218bc39f127d0c167cc88da85e30aec16a846f20b60c5c17886bd1a82350c18290488f230e9c498478f857223223c6c1650335079614081e48f1711bc16a84368f1315cc7e145078ae6141a3c3c4171e811dfe3bf89308f0b3b0469f88f28edf19347fd4225873e204a0e0c647058e18cc2a88a7b0386134c112876f03811e0e7eb8e48835f14d40d7408d811a169a338c2db0ce11e061548da08eff0e9c49c477d873e2382046cef501191dee0e88c608bff054405b4211928a364c47a417985b217fa08cc0310421012e02581788227044c08c418983de0622252c3fd09490d5e17283568ef30ae469c467988062b32294c2d90a5108fe0a1823e8cbb0b3433c44f585c613d2261c4c30cb91dde1438562872711d41c945e78976179a0bcc4e902f1156e5408f548a5303b4294427184e2156a28dc35d0a351dd61a28f028ee702540324771859a154431c476d88aa1db23b7ce010bb51db615d8437882e10da3b5c3ad0ed30e7c4a14767873e219a0f5c1eb13f20e8c4fa41eb875207aa3b2c4171b9d18d616581530c691d8e1cf89168ec3247c1d389168ebf068c0d2837a8ebb07b443d475b91d618dc45f475785a61d5a3acc2b905aa3d323abc1ed1f791d567ed88e88ea309bc7248d3509730ae425c474f8cc63cea39fc15101651cee427856910511bce2b48a048c37186c41c46319ace1bcc4b145dd8ad228c22cfc5dd1889070616285510b3e06440e1418b831607022a2c28d033103be318854501dd1ce62a98e048e63159c43f4715887238aa389c2ad018e062a383c36120811c160cb90691b5905860b08dbc823331cc5918b4d02322d4a37cc4971d011bde22a8453115502362d2808d0afd1bce15f89208627277c4ee831313b5141e28385a48de3167476f46ef88763d2a376c61710251ba61648f4e8dc70e9c4ac46df84de244236ec46704710c0e16a83028dab203c1d188128da7114448c46d19e362052360c6c1074e0e7c42446c1909e0eb442146b585163dea291c5230d6701cc1bd43738d660dca358c24106f50dce1b986b08d670dcc13c827511091ac6448827713611aae50589c30b7e26fa34bc845073e213234ac7ff0ff908fe16a823e8d27178410c43d58b7e0f521c1c0cd070519e62a88d70840b08142f946778662202a310c02d17a1186e1cf883a8c2f0e7c40845ff8bd6380c72445e3901e0e8c41d44d189a233fc118449b82be35a40e2862d1ee9002e24d800a8bbb040c60b45b3843e289445c441183c2168a1e2c4110b8a186a02ac05503c5037e1c68f7701be413c1e24489843e12222a3cd6b0c42134c0d082e70be63cfc2d981e10a8e052a2ebc951074e24fa2e7c4531269171e2aa8545029516ee2f589e08b1317ac4f8424b84961d1a29ec41f1c890e46360839085330a6429e455d8662264a29fc5eb12d90cce16083328a6317ac83e452f82be34ea14cc719053114b66a0851d961e24fa14cc2990ddd143614c870489ef17ac4f544b3812a03ac72f416d8a061862043c2e70aa60b240d0816d1d2e3d84540808703c23dfc25944dd8c9e122a263cf7f0d6a03f2258c46d127d12be0bb89ee895b)) (q (ReplayFast.packedGroup 6 0x3847e985d3093633940a882030b8e061471640218aa214bc0d282a91eba15447c7815f04fa02043748f75011e054c0c18758801f003c0108fdd0f49008600780210f4a23ec32380d70c6629ec01680ff0b5e038c123802d01ae29ec800890d0bd6070460a40978012385a010c0d7001e0b34728400f81ae05cc007865d03420b340b380a505ce15c40f181df012e05a2007c173005a03fc4e0800f051e195448680d70342059c6c38d831f55003e06b82cd001e027c051820502a20584010414181f605020b9c91d01ae05cc2a8802d059a23ec4a78473081617a42848ec90b723f444a4417382e628444ff83a1140505ce32a89550f5e239a016c0d71bce086c0168e2901ae00b41a58172834707140e3816b0552068c0e4813d0272110405080d10e2505ce48e8173126d086e10d8de701ad086e10d802d14ca035a10dc0d720aa1e920e0c781038104ee0e4843b087204f409d82a701420f3410d80c681af035c15885c9123a13fc06b858f05960ac435785b90a130b544a785e90816347c13c868e89ff035c15885c9123a163c165886d0b7a0b5415880d70d5e16e42a78fd3129224347be894f0f32347a1f4c6af0b9617442a781e10352168428486dc86d311cc3c342b18b1e035c158864714cd075e4f185eb05b203fc7bc85f5141a11cc2058ffd01da16b4030836903f61d1c28085d31fa637f43568d970b2e075c7ca83f702e20c8c27f42b1923a0ac413c855907d116f676c80f7060e09fc3e6412d857a067c096458f91a216f406b8e2911f6247431e862b1b1e163c473462b8c5618f62de80ff01ae195c31e854f0e2918f6158891c8b7b035c7f688fb0b7a24340fe8f7910da3ff44a7463b857a1ed425c46118a9e14a22dec0d70c2215644e083e9123914a611e838c815b0b9418380ad02710fa67c888e711a2253c0ecc1ed1d49035e4aa81d901ae09a61638d7a83b3035c7cb855903b102b607c80ac83b3035c0ec887912d206040e7896f03fa09a4804898483b307642bd818107d226344dc81ef0bd617d466c43e987d221b222bc083016d0fa60c085f51f8218f466c863b03de1d1c4d689950d5a14a2123c269048d041e083863e815f067c0f78065012a02bc34c4371881216f21b4ca09113e28341b483b70f3503d605280f5099d0c46205861285d710747b4424784ee26e20ecc0d7039f0b1c72841818ad23ffa06bc91d12aa234406b81f31f22250416a8d490e9a198c13c8e9881af07cc7c887a501ae02942678181039e03d607a80f3015b08f405641d5859636720e7c1f305d2225c45c8f790f7d060626780eb0f6611a405282e91f223b6445c88af05aa35243a3874d1b2e198c1778371014a3b640e740d781ae3e447be81f31d321aec6a081811a8207cc0ec8fdb13d9035e0ea8f9110da3b6418380f7013a035c13f87ca81af195c2348ed9012a0c4417580d7048e390c4d640d78e921d3434f866301ae06244c6424784ea091a188c1f31d321aec34e8311031226b21b8c65501263b1c45b416d881205b20eacf9103aa02941b882d503e61ecc2348fbd0d76350469c863f143e17bc4f643719db21ec20eacf9103aa0b540f98fbd0d760dc416a81f30f710dc64d681d913dd091e6ae898c83ab3e440ea865708d2115c3bc41d583aa11cc45c41d588ae220a02ec33700b9073e13a888e83033f6c4d441738f4a0ac40b987a311f625041ce86b5125505ce10581811b1e1e947b182b70b02243447381fd0bd6075435d872920060bbc0a3867f0d0a351c388894106e215b458784750e8e1d2435686610d86091c0b981cf07360e741f486150c32170c282469388ca16e43b841818f4a0ac40c087a28c2717a43478f988303239c1428275129e17a47cc87470cbe330c4a484650ee216e430986150a020fec20481991256060476d4227855a080c11342b18f461a4c3e887d30c3a243447d82cb1efa133c173894f01d63f940fd82b10566069c0e447d38416363c2c7c90d03fa133c2c7894e8fa31e8c3a0869391ce1a4c468862b9efa12e435d8d41161e2502096c56d0c55036606c812c8f9b02743e5c0d102551f2614282d68d271e8c46881ed033e1f2447d81ff04fe03dc76c82e504ba025434989408f9307b425e894e8f5307c432987a88ee7195c76c84690ee51e963d289368f7f0b5480d47a58f4a25523d7c57b0e7d12be4868017095d1de63bc89a88f4b0e844a0473f8ad207c466d434b899e029407980f50e7d035e13a834a81a3034406b80208f4700b43fb461f84d610ca046c4730bd23a846cc86f4805b00b43d1886d0c96123430f831d049a3ce4046845d0a2610923d0c4610c92122a39ec47308ea22b21eac3b707a90f261db83c8805b00b44304537959e347a016c7f7005a2192131c19f03da3b5a016c86d0f4600b4628873d0f4211dc2ef826311460e74456426388ee18141fd82d508b60aec2f48d1f07161d146a186290c4e14ac2dc84770bbe098c1ce85371111098e445815f0a5e1bfc79e81a301ba098a3d0c4770bbe22941ce88b28e7b21b43d1802d0f7e1cf43d088b50f5e22b239ec2d508b60aec68f87451a863cc431486271b2614ac2dc888d0a6f057c29780b70dfe3cf40d1808104c512ce39a8d410f4900b63d1886d063a216c126886710e221640168636836f14dc0db8636852717ac44a42499f4a) (ReplayFast.packedGroup 6 0x15405a802a80ab13d40bd872703cd00ae19b820b00ca0b9c09f8443150e31c409c80091eb201542a682f301120df46e28bc319061ef47e2802b18b9052e285851102950ab623c82f10ca901561568054835306a4178c20b1d2601920d4c5850416019440b83db014a054c29482f11235054e165854f0d5e17442e581e10352079c2d084f102a50f6e2b88509127d094e05282e703420b2412980851ec20f6a284c46d074e283c16a85088b2f1154438458f92b20e9c4a2457188f219542b84317862e24d22c2c21110d515c604984888667207440a833310091586155812e85e30bc44a9455185e222ca298c57f09d6169a294c45512a514763b489388a1322ec3b68a2a882f1724108422f91d20e9c470419583e621ca0b0c8bf03e623a2032c16100ca3e5c46b406582c2019446d4161832a078c0b0819500ca14740ca8529045e3fb416d88f911fe23cc29b88c0845f14a40b08fed032a08ba175c0a1016908be47a88c111fe2c3c22a82c10e8a350c1d186290c4e1bd4478852b0b720bac47b41618a1206540b08de7082d058628485291fda0b840ca88c110ba23fc47a8b0f0422115416087451a8618a431386f50a5616e447b8f77071a110c1bc822f01060582294c19500ca23ba28eca6511dd14260ca8808821b167c08a810d17b90f265a48b85020a2cea117c4471fdd07ae143822e8137037404d419580ca06541e48fb103d513fe2498d2f072715b437941eb8b7a124c2fa8917072613fc80981ea89ff001c23f8479038e194468d849b883a1032249c5e90b750e4e1d1846f0da62c3c3a586b9140e120458787471b2e03fc480891b123205142f583b70d060e4c3348063149910de11e80b6881b245c1d189128793065403283c8876b1014237883b0c360e8c41b8393076a0edc7b3883c87270e4c1f843c99f6220320c2cb0f03090656032840d1f2e06521acce1111a50656430821108f2065416581c712321d8422882db08de1abc2dc89170ada2c3c3b287471b2e246c188810b1d8d06561088479124219443b0845507922314160891b1f321d146a186f5032a18a448c85b90a563ddc2238fef01aa0d6405a440d80ca3e5c406418594c2250a032c06511ae061403281e391ea0e9c47e41c184de078a0c2c0650382103447a818511ea379c460856d03da067c3a8877311d9103603281c1081a105e108885c881b23d4206854f10ba050c2148e951181103623682d310ba23fc0a1876c830b0e7c4794065838201940c282998efa237a0c2c1850b7a236447082e908f20a6447582cb038e238c20684e5074e16e435788e8853339243a28d430576124c2b0879f11c609162dc852b05d60e8c46e41d58bea14c40034185830a216c0a182e908f2071c47184510f160ae445f829903a9061642d81430309019603281c0840b1dac3c841a3882e1014435408b85d209e43d5406585d211e4045865500ca16f409dc5f50af604ec2bd85f5206a0914697413b8bd234bc2b685691285022e03285bd040a10dc21d82c9093615447ae81a3011601f409d87710b7213441b484e584de1e0a268c405081a251a24dc5f505d211e4328836904de17ac1458ce8887723241cf88ca886f1d441b4c905073e241a102c0650516081405a4183928a10a446a406580ca060c179c21109c908662f485888307060c174847900ca19540498f2f0432091a032c2f300ca0a640c1406580ca0bce3c2821d8ece2192032c1830a9e3f4c237821910b2219c0f6819f0ea215b4032836910bd08662378143043211444668429127908660a182d3086e1d9415c856d1195060e10c8183042211bc43882bb0439060e10c82f3010a060c438886f08de390c3a28d430f3e14ac7c7418384320b4c0a1846f03061db437142f3848e359c1b1814305e5086617484790ca20b4c10c83c90f0a2194438886b1a3e1d146a1879f0a560ea42d3851310c50f26164855320ce309c2d381a51c69086610c878505a6219443888590a6e21aa10cc21903da23542c288588433359c179814310b21f0c0cf875110be219c10c8369812a02b2179c46f05a60bcc35d8d41161e060a1b1c1ed0d7d0d660508528856303e439942998aa202147c7424790ce0e9c437421d90de3ac4432421b8f2e1472102c09d0142034405b823d01e604aa101c51d159e24d20e0c1c1100d06160c288ea8383070440441e38bda182a0e0c1e30382204c1d386d50d6a206a0efc1df1d3507060f18813038220120f1c2e92046200c40b846b0b3a0d8a0efc6fb1a8219ca0ebc405102d0756233855703a9071e16585d31fbe024a0e2ce9b1fee1bea0e0c19f03da11b42b6875100ca3454405418588aa0bc20c1c8670eda25120bec4790266109c6464173822e3c3a0b4c5190531059e2e086150e521cac36c8d431f99058609e8011027d035e22c83c8811f00845d2402d970231d40878c1080430d341ac835b1715003e06b8de701ae0b3430e800f004206840b380a505ce3d841ed81e31efe05f40a84021801e00b407f80d70042023c7fd40e186d2045c321408b81023d5a010c0d7001e008410e802111ce15ec48e873f12a9008606b800f005a03fc0108655011616e428481d6811715447c7808102be3cf47ae877101161bfa010c0210ca9023e166815f050e126c268808101c2080404740e1850e341c1548d3e811f))))) (q (q (q (ReplayFast.packedGroup 6 0xfac0a788ea819303a42ac80930192055c25287030876198c14c8757039a245a064c0c901d3156404980e902af246c47288cf085224fa074c55900ca024c25286fb0dfa35046a18bd10f2e195c76c809501d21c542a789210306055a049c1c701261bb2065c4050195071e0e3809312660e7c49e41e183da099c3df41d793fa0e7c50041c7812601540e381d701cf03dc14180b701ce04aa0ebc0550126029c0e38559062e04ce1fe80a905323fb409941c7812615640e3831700aa029c21d8299039a05cc48b41cd833e15b41cf877303da24520e3c0930193156402a80a706d210ec2fb80c882cb1e5c3a686630876032615e8165073e245c47080c9120d059615e88df122a2414064c1ed04ce1cda053c8f3073e23d2049c47d014e20540538055012605942e481c701ee0a0c40b83b709a2202440e8069019204aa0e3c5c900aa06a640481a78cee20720b2c0a720b1024e053881700aa029c40483fd076e41640b280f70126207403480c9044a04aa049c0a702ca0b9407b854f0125059640585ad0bde1d143a38d431b2e197c78780eb02fe01945e881a711d6059449041a78a9e024c14f86af0b72066e135900e82ff015417380930a56153c31886291039032e1358206814f029c17480ff028a19fc33e80cb01e303d4032805508f209a407884d102fe04cc4848331129905fe32b828301ee10e42218d57016e108404185131fea066a099c21b0e8a350c5e8895312221714135861281e306143a28d4301e2252c46686c9129903c60c287490d3e1d146a1806501e23b6404a8bd111aa06244ac40f184361d146a18bd10b1d032e07a8065117e0af447188e5076e0ff4470813300ca03fc0a788eb17a201a439a80cb066202342f486d901e20c9c1f8414f8b9208ba053c0a701ea01940a789191242245c31088da829f029c07a8065029e055c0bf893d119a15b40cf81ed0ee505fe0bf819f03da05cc3b9856d127d05fe46a8621119505ce0f684bc82af23ac471816311c9053e05380f500ca053c0ab8b0f127a2514465890703da356a0abc74d02ca198c4668157121105963a2874d1a86198c5e888d51222055e13384b8829f019447588e317a21cd46a0814e826711ac25840a781ea029c32b8ed908860254074854f206103a63b082d501121d2434f822f02660d8c07441339286062446540e98ada0e9c1ac40a788de03d403280e90266231448b890111b62c3c2b687450e9219c43308435016a02541cd80a7081904ce07a80e90a9e02d404a80a10266055c46681ed11c5055e1768065056e05940f688c3119607f458787450d520e8c0ab88c682cb019415b88e111b207f40a787450d520e8c46e81578a26168438281570b8a08520a7ce4911b104ce16a846f00ca04cc0a788c3093e241a0a7c2b704ce1ed4177413380ca0adc46c82670bee0bba074c76100ca0b54044874d0cc603a4092c36302c103a615b8d76811306143aa88e080ab0154229808901d2084443240e98416019474980110112015422a80e90b2e050c49040e981d211e40e340e98112004402a847b08a210b4215886902861b4c74e89470f362422044c0550b3a004402a820b011201942e7847b08a63ae448a84cf01d63cd2044c20b01ea019202ac2f10112015481180108113022402a809984220872044c20b00aa0194178801108f202940a780ad0bea022409290290132109c09980e91a35053e02a801105e21d840a18246824b17d40a780e98926050c3e240a9840a147202ac20b00ca156402a40a786463baa02ac20b00ca3ccc178847900aa194400888170bd217d458f828b19d2337c40582ed0b5a1d1c6cb83b481271c5409e405585e2082c03282e7102e024c14585e900aa3e0c2e98fd31e860a6c2a4820d044d01561058065014e03ac105806500aa205c30d869702e619ca049c20b00ca3ccc17885f5102e11e432a828b012617a467481650dbe2482049c2f10bea205c23c8655039603fc165809303ae029c36085e91a361084092833718622efc012846701d2150c31a84d702fe1c2466340a785160b9c09c80a701521f2a0bec24b0b5905960b2881b102e1b2439a8d41074e16b441a4165904a0e9c41041538c9a090a08ccacf06e903ee728890e8023082c032855900223ccc07d409f89861c7c08c4075834e027c1bc807f00e9028e05a80b7014608f2086cd330ae903ee0ba881681bb40f426d835f068e0d4a015c10d0791004600881a904160194015817d0912024c06e82110dee05d43fb80a5060e141c5e6833519120e5c13d8551113103760ba82b108c60b9c04c85cd077640a41f280dd0612083407d82571ca5053e23c8423043e346a04cc507039a1054208402b8056082c0328099014a04de1088694813300ac10880b50d2900ae015847905e2071c3284089814a054c328402b88f2082c03280110056194402ac2cb07d100ae0d4820b00ca00ac0528011010e11ac32383328057082c032801105ce11e4178865105961abc2e885cb03c207a43c480988023082c032802b014a1b04156802b0022082c032817d09120cdc1e18733190608340a7816518b900461058065055a19bc01580a9014e029417381370ae205f42448a87066e0f0c23184c71906053c62e8e0f02ca083400880c5091e0f941bb8fc9071900ae1058065055a19bc2b8817d0912) (q (ReplayFast.packedGroup 6 0x50c22488e8817f01f412980548153029405640998096000c123404b80961564032404b8132129c025407584ee184a025c04b013202fc03e807502f21dfc07b4075809602fc03e80750a9e058203ac09900fa029417380750efe0bec05489008097026405f840708d601f406c817911d609dc2f48f9905b6184c0308ef90e8e1d242e1842d1b2e1a7c1c483f3128a379c1cb8395064a2354708819f1d3e0774025870c81b302fc06c416185f6248206cc0a705b6071416d8099080e09dc17d8f9900c21d1c2808d9707120c8c1b3840c814f029c46d40bf813201f405f80d90b92050632c80f7814a02b448840d98132050c03e80a50cb202b448040bf813201f405f85c91bce23ac46a865904ee3e6416d819f122225140308749015a15b4280869f012a07740b88281033102fe04c8143124202640a1807d0a9e236c13b83110cb2171405f890112320a7c183861101f204f42218f7681530e3404187150281026604c80a88197022442e40a980fa000c03280a501662174042805481330264054807d0006029405680cb10bd02a604c8ec10e6a35047cc800310b5026604c807d0b92000c4384099800602642ac885a8133000c03e8de710b205cc430407d8132000e0eb80f7002e000c05480b7010a24c423688df161e1d146a180b700fa020404280b502c202840e48ec101b224ec4998fed122a071c49a40f7802e03dc532876281b3107406c40f7802e000c05480b501420584237847905d2144c35e839f0e5e24fc82281c7127902a600b8de70152005c6f383a9074624c2054c925073e248a001c0a901ee000a05fc5b90b8a18e4232891880071d840b280bf002e0d2c474800308f2194c4a1857b05e9059605f81650a3902a600b80a903bf155c74a40bf8006075c0ef83a7017e23820efc3ad074e059449841d78696005a05fc0bf1289000e00180a8839b0e84470400386fa000a0bec5ef02f9071e200830c834f11c41b8419b84ea18ea0c1c45907a905fe239879a82f303fc20b414588e63b1a077c06513190226105806480f703fc10840798c3a03ba001c017069602140bc8623035a03fc23c86530af6022448f8145122e236c340856b0cea2f2403d800300f102260bc801702c20d2c15f84550b82189c39a8d41011105e600b816102f2245449c834b11be298400b834b0e9e237a0bcc01702ca0d2c4758959124211e43d44165a0ae005a0b0c34b00c9055e6c98808829f144c1b641339a3e233a096c0b7016a15840984119858218dc37a89cc81ef11e40a940af8ad202ba074c46f0605037e2f484050715029e03282fb11c9005e0538817014e1bb40538805014e005c074805501be172440481a701ee0a0c36a841d025d037e0538055025a037c08c80a701be16740ef411990560e1c41f40df825a015400b80a701d211e423f8119105620fc41d83a30ca2203c2f485c1083a037c68d8d190a963832096c0e9002e029c2a780df0232178a06fc41d01bd0466053859d00aa0b544048d1f0bd212f43a2874703da350c356880702fe03ac07b86c3101503c627c8e5c81d34164053c0f10232029c074890b0e8204ca078c0a7029e019408c80e9002e04b4064830501e21e5a0a7c741023203a41b44119814e046419880648267233c10188e48233053c05380e900aa1ecc267846901d604640998966823304cc08c89ce829f029c2ac80cb00c9029e0748017014e053c0ab816101e2075a0b0c9f313d227847f683ad13e1055e074814f014e0ba44858741119e24fc0e688e4829f053c05380e9002e15640ab80f1122e23140e688da82af24444828901075a3fb4487414f814e03a4096c12d00ca12f414c81ed087504b63a0836881e30a0c16b40a781d2029c02a80f1126a254c09683ad12363fb44a8412d82c22392078c4cf11f203ac09940a78b5a1d146a180a7046e17d4074855900ca03c40a78157025a1d6a0abc0e904d203c20a7c269127503c60788064826709ac0fe8178814f03a402a85ad0e8e1ab4053806505d203c611b8164814f17bc26780eb0d86029a074c01701ea01943e4813301e2157419880e913d503c600b87c9026603d403280f1027703247cc40f1857e115447080f10e8a350c31482450c4d04ce09d895301ea04ec47580650bea04cc096c921128a235448885e904d604b41468ad2826701544b581328277053c09d8fed02ae246c48581618ea2233a0abc017027617d47f680f500ca055c2498901122e2314202812d09362bf20abc13b01ea01940ab82b704ea0764461415782ae005a09dc0f508f215ec09d82690bea195427f413b81ea11e417486550275053e07a814f1fda236c00b80f511b223940abc40509ca0bac2dc86110d5e034e15080d2829f03d40a7815704d2266a0abc0f5029e11e413485f50af619544cc899d0bd23b3a0a7c06511ca058425e413392a623540f0891081d32c3c064c5410e89024e2e2819a802f024c00b88148127032400b809301d103c610d879711c903a62288813100e15b42688a3081cf0a1476640c9802e205c049801702ea0324406845108de134424080f70df635040f240c9802e024c02a82fb1011005e064801711c62334049893d073e10a449980f11231005e06480930e82242400b8946819315640328055019203a418b80e7026503a6064855900ca024c07888e507fa) (ReplayFast.packedGroup 6 0xcec5f040ef89921b1a074c0031219037e001895681b3000c4aa40cb8006239a064c00311ce24344ab861f11f5029601484bb0a350226012806580062472012c003004a253c0128bc5063a022447c890b03362392012c0030096003c04480ff0ca2032413a80650e82133c05280170bea12bc5e98bbf19d200f409381231a3630c4204802500be19a434181468193000c00789d905aa347c0b185370e9a27544e886630f9203d46c784b901dd0196001817311cd012e04480650bca0c740b9804b11c501965e285f5063a004c04480650b02032c06c8461023e0cbc06440d9863a0364327831e819702240328bc50bea004c20d845d023e0cbc0654065863a2f1415c85e501be0934074806502c607b44c540df857226ec06f898e81b30b5415c80d901d326444de80df83da18ba06cc2170231023e4a581c1121d0226044808f0132000c4a782d51a3e1d146a1800311a2000c4ab8d93017f379c7a24099800623ea047c089011e23e423b82a511fe058c47b408f8112023c4678473038e11dc15288cc811f379c13a8bc50696023c04c8dff089e2394485843312a5026613a83fb0836251c49f890b12a616fc7ec408f84ea0b542398d1f038e1d146a1808f089e11746c9894c811f11cc2f4811f1bfe0fec20d8eab0ea6170450e839d14350226044808f013202fa065c2d50bd2347c3a3865f0196135447840bf91fa000c00788f507420e9447980bf11e103262bd82d50bd2347c3a38d970cbe032406585671a220c944d980551311032e4e289b504de05b2064c9d313ae27241ff89ba817f107c1c740998006003c2308bc50696047c05f80c912a202644a8850304ea0b540538d490e8e197c1e28946819309d416a85e908e612f468f81c70e8e197c4a5816d03e2268205fc0030bca003a053c2d513d601544d3409985aa279402a89a2811f230404480a70006003c05f8bc5063a023c04c40bf8006003c230841b0c0a123422084431eee18b41ef40a7800602240078461063a047c5e282d504ea02642f48d1f097a1d1c32f80a703e205b44ad40a7930225f41ce897881330b544c3896d00aa257a047c473097a071c4c181f112b90226001800f18a238546938469083623044668087838e233a010c08f00420d741a88cf880fb16d42b985f080d305ec7f540658576058c752826f136d01560f881da8017002c1e0404b88e6071a00bc0031f8100461db840100d1000e008804b0286000c43580170022012c0a18098802f000c0088ee50095000e001801700aa0194404881320b2021c30b40658096000c032881d0b3a037c40b406580060154409801720b2151c30b40558006205c032807d00aa01940258003002e205c235881d100e071c2028275102a1a4c309407d8276201a02ac0650096000c40b8807103607c425e404b809601f404480bf0ab202fc16f8479014e202402a81a11cd233542ad8739026d029e05387f6817f019405f84a711ca3b042968734817f216c10180ca811301f402580112046218404488ef094e246a053c4a7102d01f60258623002e000c03e80a700960194105800308aa201c05f87451a86055a05fc00303c9029e75c8ab1035101f6001880c80f70e4c06c404b814e01ec40e804b12a501ee05380bf0b92191c03d807d04861fda05fc0a7040a2032054c30b0e521cac6a086a91d4618fa053c0a7103a000c03e8871011223fc054814112a502a64a280f712a5029e3b09059014e156482c40a7839e029c4a881cf014e15ec03288e514c21d142b480a9121617d481a88cf162a19c2054cde700f9029e03280990cb203dc4834089817e0222008c0110152029c064804b11f1032605381e281532024053c0a90346029a054c0a7080a075a053c0a702ee05d448540a7819201f405480a68193032422a846f07b9032640e86f101920b1c7f980a68193167440682d5056e029c1cc80e91b9e178413285651ac1029e05381c5019201940ee88ea814f029c0e28179019208ba0e2c0c9038a216c0ebc003102d0716064885b014e005c16281c4814f032405340d9933a159c4cc40c9819201ec237806501b207a40bc81d70096379c0f081e7040e2c3c3a28d430a5212041fd88cf12a60af41f7420780ca032406c81e902f208320f3c0c900ca03640f481790df63504587820c83c305e42379027093a1bec6a08b0f03c225120ebc07b08de16740f3820709020fec4098b0f0e8a350c0eb881c840f1bec6a081e483d30364064846f00ca07a410282b704e616dc2b68206841b07744a24207809624fa102c04b123507a6064806503ca1d34331823f101907965878812830b09dc18840d9830a07942eb80c900ca196420380d90bba115407b8945039e241a0f2c0c905b616740f28764830b032403281850e9a198c11f876083cf20741c18814838b39c40ba40c980ca07143fb81e70132032458788ac83cf079c0e281e9038a091a101c455057e1704259862683d33fb443841e780ca079c0f4846f056e219c2b682f683d3019400182fb102d079e43081c585b6000c0e241e58ada1cea0f0c383127907160e2881683bb1154237878e838b16740e241d7857e0fba0b2c4f104bd05862f4903482730cbc02d8053027103ee066891881ef0e9c06cc04b013201944a184a70132019402580d912b2247c32c82c701f503662358273056e))) (q (ReplayFast.packedGroup 6 0x45c343413390360364053890f05aa03b42f4894b1a3e01d43a3892d1b2e069c4a140d39286252c19280751259029e20181630bd207ac09980eb121e0b942ec800f0389024e13b8092811311841e34087836a0042038c57b01961cfc032401385ce003c3268eac8007160400185590af5000e0098fb10005004e00980710111000e00980870ab2000a043c0130b02003c329805517760d4468140718026015403885810026021c00780b7010601fc0e48e73079a0b84326842101a60bfa043c5810026021c0078152810f004c04485810026003c329828b00aa2e9c02d812e80e30e941d581c080272f142c08055028a01c42fa8013063a15ec1978569074a029c2f48086828b004c5e2809700e20c7402a8581072615ec19785f5074a059c043cd11068a2ee202ac16d028a021c03880551205021e0a28925000a05b41728723012a2f1403881f11fb611d43a682631f6a198c0ce82950e6e021c43185b304e623c20a2c16d012e244a09cc26d120503562468e0b090d01561698054812f01c47a38095012e140c09c8a6501aa051209cc31d0b0215ec04b818905c234fc17e80710bea04e42b18569029617f42c98cd88297164c66b4139a0ca3d1c050818901fa030c04b850305c2027404a807108ee117403a8005028a19041628de70d6102c62c88cd8812f0c742c0857b00e20b6c2b481890bea052c04b816119b207bc008409785c234fc7a3809d01420bf48328ffb058a299417c824f0482099404b8005027217d418e857b08ee05cc6c58191031e379c0ed837b00c2190422e84850a7e3074058811d166905ce2fa8c8f175630846908173021e0a4a0a5c1890bea0c742c0857b00e215a41708d3f1e8e027405082fd20ca01d406a80b701c6158c00480fd0412030c0e382c51bce09040ed814b191e2eac0878c20838f17d42b484770122117c0b08b171a4219041bb814a828b0514492418980e211dc32b8e51058a0a042b4831d0b0215ec7a38095002207bc5ba8c6d19920f8408d873c82e717a469041678bd213da0a2cb0f0e921a7c0c4801081ab3d1c050841f1db501c60388075063a0352038c31d11ca01c418e88e280eb11dc2ef407180e211dc03a8145027901d618e82e500ea159c07088d880eb0c7403a885a828b03ac09fc5e9028a045c6bf4133876e05fa03ac31d08ee01d429e80d591c20e9446e407580ea0c7446f4075863a0732038c31d11c100460388173002211dc04388c507f2235483280eb00ea21640ff88cf012711cc2f4840b02cd021e03a885900e205cc16a82b704e6021c4698805063a049417786bb1a823524465408785aa0044038817308ee0ee472288d51192116c6c987351a8204ca03ac8cf00e205cc5e288c303fa082c0ff8fe501d64194462802510090046038817300ea23340088859178a230c46780930d1216b2008c07100ea0044466407582e601d41fd807108ee0a9420c88cf10b2231c239865903fe17a446182e5027a03ac0b388d50c92191446288d305aa140c030407587f601c40b9807511a6021c262841910b2233c46381ff0a06035403082d51189021e466807511a601c44678473027e2164008c0cd119e11cc0388173010e004446282fd11a904fe0388173178a107c46188c704d617143d3407587f601c40b9813f10b22f1426288c3119a233c03a85ef08e63b24462413f82e611dc70a848b08ba2334038820b038e233a06ac17320ca03ac03888cf05fa07fc23985e902ce2352038c0d500e2235446588c502e611dc402831d117e2c3c3a287471a86365c79888cd0bca177c42c88c7119e17a40d380eb01da04f417288c280e305cc038831d100901c645f81fb01aa231416a88c102e611dc30e82cb0c8a234c02a88c305ca1a6c0ee8071027d080e2df8459208507ee465820311aa05cc402831d117e03544628477161e1d146a18f3103f5080e0b9847708c2122a0fdc8cd08ba122a0f5c4730f3a3a1206ac8c101aa3a7446140d582e6230446785e908e63d1c832804f01d60b8416c85ad0e8e1ab46cb865f1d42233406a8d7910b1035611b82c301fe0fb413880fd03f616e406a81ea83ff05cc13b826b10b22f1446141e9822e05120e3c8d50cf2230203ac8cd00ea05cc32588cf20ca0b8417e80eb0512235446082bf011901d646788cd10b20edc0b9864b082605fc461827b1182171433c807511aa3f7445f410d9b6204320d7c8c90a6624ea0d4c8d3035e24e20bac4f31d6e06a40ba8535038d078e6028c6b021e2dca016c02d03c62d540888b3283c7045408d8bec80b30b24159829700b202040f141e78b22162c2c98d1c83cb06442d041e385423e7a0f0c0850aa60e320ebc35103ad077630e82cb0d360b9423b846103fe12a425085210a4e17c48258fd30e1609f412e41819b2e1d1c2d6400380060602007c003001d076e00187a2808f000c02341d780063c1a0e7c003075d071e0018854838b000c51641c1800628620d4c003108d068e00183b28343000c1d8419b800622da0bcc003129d05de001886c82eb000c4114173800623420b6c0031255055e0018936828f000c4a44143800620620a0c003144504ee0018940826f000c51341239ebe363208fc4a31aa1046606d85d307c5015e02b836681ef20c43688c2e81eb2d6c0818bf28163001c05882af17be2f9c5f483cb17d6) (q (ReplayFast.packedGroup 6 0x18243078cb5196632946dc8196815f047462c4063994e02bc61d803f01fe00f4655805580aa00a471c8cb300c638ea057c0471b4e32a2023c03d1956011c10f40638d9e19b402e40579bea1b5c3368062808f0c8c1b2803d82ce04645ae80c702ce32b401e8c59015e093c20f8701194e2f3c3e7837d03b6042461d80570e5d00f65ae8167195a05c45e7803d008e32a465384bb005239945ae824f02ce32b465184df030f017c72b824882e32d7412780c7083e059c65681711946094c6548e6704b6329c61d802903420df42f3417182ce05c40cb40c7994e093c5ae802902ce32b425d80c70e1e1c443738261048e097407f818684bb0f0c21141a18342076a12dc4d90e0232c2063c0c704a632a40b38cad194e12ec12787011d0632c426c824884a7059c1918118849f059c656816b16b906860848c5882cf2d741298ca900860874653802902ce107c0d0849109d2328c0c78ca504b6090c367866d049e017212dc37d03b6093e08d8c588343094c654821d02ce107c28581a1194e00a4021805f0eea199c3328cb10dce351c746825b04860df41d081db049e206a12dc4bf1b6232ba0b3ccb704a632a465380290eea050c658800f02cd073e36d81ce8343094c6548ca70b02075c0d08caf09c20ad20d0c581043a075c657859519620e540d086db1d19094e1b08b5d045e329a127cc5916ba02d405b810f02122fd41558c3a849b0cf405a41fd842207ea0f7c1fd057a07ba125c2c10021017e19b805e84930cdc28241cf866e073a0d1c3370345068619b81a0848f0cdc7314245866e0c6a121c3371b81018e19b8062847f0cdc6f6405586aa015211cc31500a908ce1d28054845f0d4402a4229869e0152113c35b00a908962048054843f0d2402a421d868a015210dc34300a908161a0805483cf0cfc02a41df867201520b5c35d00a9044e2008112815f1d0c0b540a3815e028a0eec1dd039905d62958174828b0b540a2407180e221820ebc02903ad052e16a814a81df165407741c39c2a003a0dec21504710656693800e812f025c0094089811207320c5c24d001d060e10a904a82a70d3402a415191fa28ec4ba4121839a1942089c30f030616fc22c82910dca343207dc75d0329031e05a81428183079c0a985870b1a334a039c2ab022501be037807306f502ce0a8818a80e701cc0594003800603ec6ff800e8007000c05a4079840a0152001c1df001e314407d861d0006106419e81190aaa14542508079009e11dc04e8135016e0dec247815080f303ec08c8555001e000c20c8c510a2a12840ef861d014211dc04e813d016e0dec153815107b234aa012c12100a9000e0ef800f18a203ec166861d05fa11dc04e80a1016e122c0a8808106ae086c10e82a7026a031c31c81bd00f2030411981c3051e107c0128003123d070e09581db06e612aa063c0fb059a18b40e184d3018e16c40af85da818f111c1bd80c70452348a10ec00f0be6030c2ec421b85521d7c247402180420db402a421787560152069c49301a61622106c1e30b0631b45ba810f180d0486090820c842b03ec230814284230c9402a420d969e0d1463d4209982631dc0878b82840f15640a1420593ee2dec1a28ce083ff0dac06ec0dd00a904661b3811900a907ee1fb843107e9074e065813b03a600420becf0d1fdd041e16c8106815309dc20585e908e602a20b6c6250b821cb209cc5e9102d01564078139125e05b402a824d125904e609c891305c205f469f88f082fb04e4489816d20ca03ac494817d10c62f14222890282fb04e4489816d20ca03ac04989288273203c0b68139120624a4239830708ee0b9418e8723027a249446e809501f2098c2ff88c6827305b409c88630bca249c0b18928827305b418e88dd046e04e416886231abe24a432c80ed0f7e0184478817d03da14040b88f65118d01a6171806883e3050c00782430c9a07c425681f10486166c3e341f1a076003c162828d1be6379c0f48f45019107be0cf81ef0d4d06260c488fc83d70194074813b05760e420f4c0df039b003c0a141c785d200920e2cc030b1a30120e0c0010163160c05841a78b8217144a6419d82122cca0bdc0e307b20a720b5ce83195903ce0b580f305be0a0417c872502f506262e085c5145105ee15187271d5105ce20f812c82d73f9c140817b001e0b7c17c82a31d5206640b3c5990c99054e667858319a103ee230800e81e70a041718df3054205ec12d40af821e04245ee40a3967604045a4407181f623ba009c013001e1604329855900e1004e00780df0b02004c17082810bf5004e05781530b02133c009809902f203a4124865902ae05dc07980a282a71604008800f0edd02be2c086230c9a3fec09d8011019611d41608533015d046608c834f15b504de61b8b5502062fb204dc2c902d6026a099c4970669046608c835106722e6208ccb8b068a33b2053c5f5002e34ba047c43d1ce9012e48f8951026e029c06982e9011e0364230841b0096046422082a481a7252c099813708ee0ba4069892d083e0352069c2d508e6034c0a2414b83d2347a0a2c401076e0f4a09bc0a710dd04ce007813702c60712069c3251285023e4ac80d910de0ba4012808f04fe35540b1894a811f0ba42bb808e819b23f4066894a814f206c05380d902660b942ec80d301d60b542058d1f022f) (ReplayFast.packedGroup 6 0x1a6034886e82cf1edc00186f880df147c03741438e0202d2078cc6b0b1a31a2073cfcf1bc2039a057c39509c2050a034c069016a046438080f110ce21ac2b385e919b2164c6904069816e02d40348867015e08ca034c5590026219c119841900d1057e009845f09d638fc699857880d3004c0ed808308ee12540ed85810af61f142fa8013016e020c22f80b5000e07041c2816502be0224398806919b105965dc858b16ed057e084810f02be0aac8238a7d0899057e605858b185501a62c081db010a01a2000c139000105060a0881082af0cac0cb41558a62168a0a9c7471b2e07ea0a8c0b5014202742ac828b01a204ac0e4901d1f6e1e320a3c1df168500e60c9819900723b2a0a1c1cf047d050610b881a801f0a14007813702ca145209dc227040a054c5c34137801e3632090c58709b2068c37082488037107c00d886a81f30b9418385d901f210da00dc41f03b6106400d8869011221c40b18860823f031c05a410d801e0f3a000c1750abe0002083c10702360444593410796d6043c5fe40fb801e1452079c04103663bb2073c02700bd037e3468a6c81b70b7c17c83d71ad903665a58b3d02022c9a026c28b038d003e264850f0a22125c00780e71272206c026838101b50136007850f0a22133426484cb01e60144026886f01d2032406c80fb043a32e466580df19c1036614588fd01b22d7c5c38213040a2cac0948b8881b3089c10e8cb919d6084c0948c18809b144426584c9001e143c073881b01e6014400284cd020e063c06480ad016a02dc074804d043a043c0848c190556311a026c0ff01b22d7c5c38b6d16ce06d4102804d0e422e245c784850906148c226810d077a0f64595810104262d0447e804f04fa03f2086cb87040a10945c441078a22132c264800f0a1e03cc02884cd019203a407d821d0236338207dcb5f16da2dec06fc2ed036a083c0a880df11f903ce28884970a1e003c11a881a81cf143c007881b0a1e003c1be84cd0a22125c073823501e6077c0eb84b516de2d840da803314da07d434581cb0e32381c27d8b9c81e7144428784cd001e0df4264905f01ce125c11a84b501e608746658cb9036a009c0fa866b03961a2c703871909f633c2079c0d908be125c5b68b5f170e06d44c08395021a2e3a074cc7b043a2d3a073c4c90a22125c06dc2350191003e288800f0992143c06d400f8a2208cc10b88430286003c31184c90a1e1c5422f84dd0a2208cc00784cd0996039c196805081cf1704416828701bf08b469f400f8a2208cc06f8143001e050206fc5110466085c26484cb092e037c40886ef1cfa0e341bc88511ad6060c827817d105a36cc42685c500a1037e264850f0a22036e24b8d85046a035e06485910b0633341178b74819703340c48c24819303240ef821d17190326677822f1735031e2d280bf8e020462059c41f015f145c1b240ad815a077c10e8b94815b2e8c1178cf6815708bc5d4405180a233cc10e8b9080a308bc02840a984fa08c2053cf590012024204dc47101ad00565dc8109021e3154615801515a102666498bb1023604240878ce3189e308c00a80e304fa2b42049c1a9002214d40d74065826e01940878101168901960ce8bd8802f13bc11a40138276050c2ac80cb161e1d34331801700ca003c06f80130132071c801809302ed004e09d81430ab2032c58787451a86003c06f801700ca0aec37a8147002602a400882c905620c1c13e815f013602ca009c13b028615640658b0f0e8a350c2b6801301b2005c032800f01be0aec0548011024202ac0af81551e8a18a4295852f034a029c834857e8157050c2ac800f01be02a400880bf019102a60a18017039a037c05480e9035a01942ac813b03a6032c04a8b0f015a1d1480f8156815307a400b806504de005c03281430ab2032c0f682d1046e07aa00bc14305c202ac00781e9027611d405481f102ee34fc00b40a9815603a410380cb0022092c0cf8d3f0132032421786b68127170415f81790126040405440ab82760a0416e8143001e03cc06f8e9d1afa032c0bc809900222c3c3a28d430b823e2c0c281470f9205da044c1db0112112c0bb408982ee4194036c86b00da219a03ecf5905c2025c23b80aa80db21bc044806d01d6025c23b85df00f902264378013028501f609f880080db08cc43740698eba03ec43e4017802e04ec07480990b8211d415f810680c716440eb405d895201b47b040579af20b0c153822d0456036c08f40559726077c5d0405183be2e7a023c7bb011100fe03480e700fa382201ec03f16ba00f465580af008d00fe5ae803d195600fc02080431876328c6548055194a063c656860300a101565ae80411946010c65484fd007e30ec01e8cab0c1a181c6598dc91969011e02e8cad008e015465484ef102e397405a4055807a32ac02a8cb500ae2d7202ac05d195a2d7401e8cab00aa329a02ec03d0a020082028cda71969011e0638051008e00f4655840b081e076a028c0c7007a32ac205840100c6066c0ed846300a213b402e8c3b02ce32943068e3919650176031803d1956102c0ed837d044a10046538b5d00520914367866d007e01720b3cdc704aa402c1ef4051807a32ac65a8e7707ce30ec0288ca880c7031c023cb5d007a011c65484ef00c639dc0248c3a80c7031c0318b5c818f00f46558cad0c06)))) (q (q (ReplayFast.packedGroup 6 0x49c0cd803f048e005c0078123009a00ea01fc03f0336015c00b859b0159015e0cd8246807f066c0d0822d011e093408c828b006500ee24980548063068401880b9006200fc116808f06de0e3403f8e95012a066c0d0824d045e077c055811900a62d4404c8b7d021a164410582ed173a146401d809b03a6070402b403b8a322d445be82ed097e046412d818d16d2053427181d10d4207dc01d86a301a21c5c286809f0a7216a402886230ba9026e51f8b6104b229ac29d897312e2092c04d403f8336093408c803f0062068405cc28b013100fe04a819b03be00c40d0824d0172014c2c88939045e2d445be81c105da27ec11c803f16c2096442b866a807f02540cd81df0062068412680b900a6164449c81c1045e2d445be82ed016e02d4035803703922d0c01f8313047606345b4403f8336077c018824d012a02d405b806b0172014c2c88939038208bc5a88b7d05da00dc0e4803f031a265c5b481d1173a043405640b9833602aa04ac19b00620e0405540318336093405b809506fa066c11781df01fe030402880e5165a00c426183d10d9619ec04f8127168602ec067820b042639bc5b0409f965a02d405b837d01fe04ac5be804f013e02e411e40e583360304028822f03be04a45be8119099202b4122860100a903060cd8119012a02dc04281a11c4602b205fc141015902560cd8141045208bc04a8bae8133066c123819b0066025600b80ac8067008c05a8eb300460434055803d00a600cc0ef821d01d22e3c28c8395021a2e3c2b78b6709e2063c07d8b7b0332064c17685630d560142019c053021a02ac0198cf101d22e1c0138cb9029206347658cc1035a094a013c027036a19ac348868b19821a940fc818f049100ce029810d015612fc117838116a22e7404a81990326158c02886ab05da2df40f2825916c213ec019871b0e3a1b3432d83210b8a057204ac0b7015604dc07d893900aa135c2788edd1d2a020c5b480511d9605342d5825902d1014e02981df045e2dba029cb6d043a332a01ec023007a030405a84e7023100f6011858107ae03ec27780d6805f158c0c48b368047067c0cd80e30336067c011803500a6026403480bf016a02542c885830b1a2d2c01e8b27146e08345b88107098200bc0c7870116ca2dbc5b683811f9e1b14367857d0cb638dc1bf815903de056a05fc19b00d2067c0668b2501e62caa04cc0b500d2038c04c80e50b22033459884b701e2048405f8b3481e30e0459540e5964e2dc42c680cc813305240c88ecb0006158c04c81890b22041c5a54053833600d40348023033e03940a480e301e2014c76580030b220452029c19b033e03940a480e301e202d401a8119033601a4011819f00a61c040608115000604cc0b74115819a158c0c48063183503c6072819b006a01a40cf81c517c60454631819101e203320e2c0e5033600d40348023021e041c0c881c503ae2ffa072c19b006a01a4011819f01ca086c01e81e3040a033460482090ac508162608027016a083438082050086017c33386e71b76056429a824317fe043c632410382062f540878c328207040c0848be2843703940f1819b006a01a4011819f047e1644104819f0ac6075c60d40e5833600d4011819f01c6086c072423f8b22033210dc591043503960cd803500d2008c0cf803d01ca086e0c4820983a6012a072c027016a083438082050086017c33386e71b760efc0728bfe840b319c0878c008287050c08c40f3870208fa04ccb570412044459b402383c6032405b8099006a008c32780cb976e30a40878c96813300d40cf80ca806b02d428980bf0b41008e0cf819b03a6000c05b80c9006a078c0168065051e09441028023006e007c2ac857b00e2026459980f317f5081606481e303a6066c016828f03e7081405b41e38336067c071403596e631ac08481e3006a3102064c19b019101c603880cd02d707cc0084035806a17e2065c1d30ac607c404b80ca8193006c03440ab81920cb4055816b065a33ea0b5c16b1719079e0f3821b02d62e820f3cd0b175a079c67e425f834a093a02ac055045e087467a425d884a037212dc4cd023109665b78b9b036a2d8212ac19302f9094e2c5869081bb037400b813a849f05f40cf817d0342065c0be8179033a1092055c229015508d61de84248283050402dc05b0b36046202dc05b0469091e1268118846b05042cd81cd023105060a08247023208d40a041cd867a073206ec24d01b9092653a8ce0848f166c0b380fa848b166c6c6413b827609145c481df172d091610e822f19d508fe0d18e6b1f9d08ce119881a846b059c11a40139b3e004a07cc0f9002502ce05980128037006c0094231992a004a03ec07d002508b673e801282f705ec009417382e6004a047c08f002501d603a801281ab0354009422b8bb2004a113c40f002508963e08012842f1e84009420f8a7a004a103c44b0025081624a801283eb391400941f184b2004a0f6c31f0025007600e801283d7181400941e9a0ca004a0e9ceb70025073e5e28012839b397c00941c18e4a004a0d9cdff002506be70a80128353177c00941a58906004a0d0c41b0025067e20c8012833b1174009419b883e004a0ccc6450025065e23b80128327192c00941858c92004a0bec48d002505e6245801282ef121c0094175890a004a0b8c45f0025) (q (ReplayFast.packedGroup 6 0x2c0ba80b5016e004c155813501420274002843f0042076c2ac80a701fa030c00c802300b200942bd85f501960584058804a804b168c2928154803306ec0df40138012002c0ba80b5000a004c00c8eea802708ac1728021004a0a3c002800b0bea00240ba80b5014202dc0ed855900ea15ec00980410f2a088c79e81671b5a009c0b0804b02120592013c1d518e21dec64d402584560b94004800b02ea02d405080b7000a00840ed855900ea1c1c08c802b1f6e038c7168794803300141b080c68017065c00580d4801b02d403980b68017053c002400983660014004802300160014004802100ea00cc00681f30bea00640c98199051e0dcc2b18161007e339a00cc1b3000a00340f98009004601bc2fa802100ea038c01981db00ce00640018185004a0a3c1b9807102c2305200cc5f50042001403a80e30c9e025c04a8189043230b2004c033032e002400c800d040202dc04880030592009c01a864f05c234f40f8848f048206e47278e7b150100d60138009001a006405b80910066001401a80bd0b360464732801e806b065c5408319091d009e004800d003202dc048806f0ebe14ba004c009000a002c01a4009807200cc32780050072002c013802103b601d400180b5079a1acc0ee80b700121e54032809b0b22012a013c005007200cc03a81970c9e18740c1844d0b960f02005c027001500e601081e91d3a0bac07e4027816a02842ff400b80de00cc0028075032e002c0cc859b1dea02d472e81188017157c30e800b089900960cb861d089a0084002807501c6031404d401781920016126801702320f5c07d800502ce035c029802503a6000c2ac8125123d009600b811901f600140b383d7004a035c056864f026e016c02a4025804a008400b8069004e02da002c0b7007a001401c8056800b011c0218053000a021402f808302e2014406e8021070a0f643d6403d80a603740238005010a05c400b802100d2014401280b50086040401e804f047a08d4226838500bf021c05540478232008400b806903220094013c0630169005e08c80b7004209741e18047015a166c2cc8581002e014c01280ab098202cc5c3802719e1005e01080ad0326014c01280b5008605240c8807900be0bb400b805503e617d2021c043043a077c5af406380f2017e08d810b022200f4155805680b70a0410c405181ba008412f825c80872d841178cb88083004c05180f480530004044401398920104009837d00b62d24014851302fa0d84625804300a2039c02f8c57187a19940c6857d187e0dfc0e5815e80b708bc5a440518086004c1be80ae808301046268593188501060288c4d1692004c014837d1aa639ac0d14013969208bc01480411886018c629817d00262d246268119014a02e2009c36118961dd462b801301dd01065a48029045e20441c08c5302fa01fc02d85810176313408c84bb1cca30fc26f8041030d02ee1b0859518960e5462b40b99cca30fa059c38101bd027e02380b3102d011e1918119043a011c04f805a808f022c023825c8167084402d408d8bd2023408981050361027e1ca81df171d026e08180d88133092c6b38920812b033443740778136026201cc22f043a3062010c00f0042003c04f80dc801f066c007808b0091000601c808b0002066c024c233102500e60078001800215140008e6503fd0006024828d025a00e40be808b000203ec1eb84f101b6018409c8d111772087c68b4001851a000201cc5f5050639c4098812f058a095c74e8038809313bc1468049025d018637585670ad2238202dc81300b624f403b818b00c20fec48b8945038215642df826511c2184c49f4077831601dc4a28163127d01de49e805b80b6093a030c17d00b702cc0c9893f00b6058c48b405b902624f40c9893f0172065c0d485e90ab2093403b805b122e0b5413c80610a02168404a81e680ef064c48b807703c2004205cc08b10cd02ce0cc89448003066c0b9819705c207d417c82c5030a064c000406b97de047460f40478b32093a009c0130b32093c0018e4d0026166404584eb008e065401184248027000c726821509d603ec059819f0046060c0de80130b96069405b80b500d602440068ee6816713ac07d857b1c323b6a04fc0b30169026e0848101167102665a3810f17b5025670083288037022c0ed801b03e9022e045851303360082045c08b02760cb4010808b801e205c0cd81a10462204c40a8473042205144064077835a24fc03b80f91d161d343318559012a022c25c88e0812b05440e34077832e204c49880110ab2070c4708945036e01dc05b4047808e004a03fc81110260e8440d4057965a077c595405184523132026c197159500f601e821d045e311a01fc1a711ee16fc47f403d828e2d0201dc4730c321ca46a086d90c7e3a141678197027a226407581fc8067065c0bc403182d6012a00bc5e91139003e00780330382066c02b8017039e00c4074805300f20bb424985f500a900ce0cd8057002e06840e7800f0062048c07d80e900a601e402a82ed0c02014405684a3034a085c249400f8336049c019803b001e091a01dc19b0516091c019828d0342066c01d8017024603ec02a8167007a034a019c19b007600fc00b803304fe17d40b08054807f02d408c811f09ce05042d040338342066c01d8017017e00cc056403b851a) (ReplayFast.packedGroup 4 0x7ea005c0031f76205a004c197035d001e0018814800b000c0a58814800700240f6800705d2001432780030ab215ec01880610015001600382e90012089c002845703e607b400b83fb0ab201d40cc800d0026005404c82790022006430583b702fe244200cc1d911c500562f4800c8027379c004400d801207b40cc8007044e001422b81f3002e0fec03a816104f2254c1018946800f00240f68559000e15ec2cc8142800f00242ac800d000e081c0304007801a0024113800508ae07cc2fa80170ab201ec2498007016a02dc28985a103760d9c6d18707003e055c1118045026a01da006c009044e001422b81f30bea005c03a80210026124c00640138012089c002845703e617d400b80750042081c04b8219001b0054003400b8012115c0f985f502c23362004c00b012e07a400482150042076c0028075016e07c40098255001a1ddc1438095031201ac0174013801607a4004802102ea0c047fd8281014d002e0048215000a002c0ba80b5016e00640f980810026157c28980c68027002c05b801903e600dc05a80130556001401180a9001600140118019001210fc03a8559042a05d405b80b5013a004c09a82ab03e600dc04080250d3600840ed84a30442397401681191f96175425481550125009615181ab2042017424c40198012))) (q (q (ReplayFast.packedGroup 3 0x4c41d4015832e000c10781a90ff6205c7dd883c8027000c0028232801b0014001804880170004036400981d60132002c0030012202c0018225101a065c00182e5027a03ac40b8005032e000c40b82e5027a03ac0f581a907f6027c08b8e8a8013065c001800b032607040048179033a1ddc045801d050e023c0bd80f68017065c001800b04de08dc045800d03b6006c0fa83fb0bd6205c04f85f51d1600ec3a385011b2e07ec07581cd03cd0036001800b102e03b42f681970006205c0068177081600140cf8e8b013e054a006c19d0009002e0458861032e002c00681a9000d0036001881701da102c2f5809f0302) (ReplayFast.packedGroup 2 0x400582331075002e0cb81f5032e000c0068217033e00a440b87930022000c40e80050006102c2f4881b058205b40468e9d105d000600a80031016065c002800303d2000440d8013035201f440b800b0cb23eec749882e8027001400181e90002206c03e8817001619640098e93105900560018833002a)) (q (ReplayFast.packedGroup 1 0x159c070814b0012202a006c0050006067c024400b8006003c3fb4001800a000c40d80010016205c0068227033e20f402680eb027e20ea006c0050006) (ReplayFast.packedGroup 0 0x2800300fe065c0fa8001001a000c40b800700160014001881b1026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22638 : (runProg 6 (evenMask 217) (s22638,get4 s22638 0) p22638).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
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
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 58] [12] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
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
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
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
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h14 h40 h60 h63 h64 h68 h78 h79 h80 h84 h88 h98 h103 h104 h107 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s22638 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4744 u8 8),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1286 93),(R (R Z5726 u103 103) u107 107),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u60 Z2245 60),(R Z7229 u88 88),(R u60 Z2245 60),(R u60 Z2245 60)⟩,(R u60 Z3056 60)⟩,⟨⟨Z285,(R Z4973 u107 107),Z285,Z285⟩,⟨(R u84 Z1444 84),(R Z6300 u80 80),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R Z2458 u64 64),(R (R Z7451 u80 80) u98 98),(R Z2458 u64 64),(R Z2458 u64 64)⟩,Z3470⟩,⟨⟨Z566,(R (R Z5127 u14 14) u78 78),Z566,Z566⟩,⟨(R (R Z1657 u80 80) u88 88),Z6656,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2628,(R (R Z7762 u64 64) u98 98),Z2628,Z2628⟩,Z3763⟩,⟨⟨(R u84 Z970 84),(R Z5484 u103 103),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u40 Z1936 40),(R Z6834 u68 68),(R u40 Z1936 40),(R u40 Z1936 40)⟩,Z2840,(R (R Z4164 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4805 u8 8) u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1346,(R (R Z5824 u103 103) u107 107),Z1346,Z1346⟩,⟨(R (R Z2289 u107 107) u124 124),Z7279,(R (R Z2289 u107 107) u124 124),(R (R Z2289 u107 107) u124 124)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u79 Z331 79),Z5008,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u93 Z1485 93),Z6408,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2511 113),(R (R Z7488 u64 64) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3545⟩,⟨⟨Z585,(R (R Z5146 u14 14) u78 78),Z585,Z585⟩,⟨Z1737,(R Z6712 u64 64),Z1737,Z1737⟩,⟨(R u113 Z2714 113),Z7838,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3825⟩,⟨⟨(R u93 Z1070 93),Z5544,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u40 Z2033 40),(R Z6854 u68 68),(R u40 Z2033 40),(R u40 Z2033 40)⟩,(R (R Z2889 u88 88) u104 104),Z4326⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4864 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1375,(R Z5996 u68 68),Z1375,Z1375⟩,⟨(R u109 Z2318 109),(R Z7338 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z441 65),(R (R Z5089 u14 14) u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1509 29),(R Z6480 u88 88),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2529 49),(R Z7588 u98 98),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3619⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R (R (R Z5167 u14 14) u78 78) u103 103),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u40 Z1823 40),(R (R Z6769 u68 68) u98 98),(R u40 Z1823 40),(R u40 Z1823 40)⟩,Z2763,Z3880⟩,⟨⟨(R Z1142 u88 88),Z5603,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2133 u107 107),(R Z6944 u80 80),(R Z2133 u107 107),(R Z2133 u107 107)⟩,(R u60 Z2959 60),Z4408⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4910 u14 14) u78 78),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1411,Z6172,Z1411,Z1411⟩,⟨(R u109 Z2358 109),(R (R Z7422 u64 64) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3335⟩,⟨⟨(R Z507 u78 78),(R (R (R Z5107 u14 14) u78 78) u103 103),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 (R u79 Z1582 79) 93),(R Z6556 u98 98),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u49 Z2587 49),(R Z7688 u98 98),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3694⟩,⟨⟨(R u84 Z921 84),Z5427,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1852,(R Z6797 u68 68),Z1852,Z1852⟩,Z2785,(R (R Z4135 u14 14) u78 78)⟩,⟨⟨Z1193,(R Z5657 u107 107),Z1193,Z1193⟩,⟨(R Z2184 u98 98),(R Z7189 u80 80),(R Z2184 u98 98),(R Z2184 u98 98)⟩,Z2999,Z4608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4755 u8 8) u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1299 93),Z5733,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u60 Z2250 60),(R Z7235 u88 88),(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R u60 Z3066 60)⟩,⟨⟨(R Z294 u78 78),Z4981,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1451,Z6352,Z1451,Z1451⟩,⟨(R Z2484 u80 80),(R (R Z7460 u64 64) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3489⟩,⟨⟨Z570,(R (R Z5131 u14 14) u78 78),Z570,Z570⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6672 u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u84 Z2661 84),(R Z7781 u64 64),(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3773⟩,⟨⟨Z988,Z5511,Z988,Z988⟩,⟨(R (R Z1971 u98 98) u104 104),(R (R Z6841 u68 68) u98 98),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,Z2847,(R (R Z4170 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4818 u8 8) u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1353,Z5848,Z1353,Z1353⟩,⟨(R Z2294 u124 124),(R Z7286 u64 64),(R Z2294 u124 124),(R Z2294 u124 124)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u79 Z343 79),Z5025,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u93 Z1490 93),Z6428,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2515 113),(R Z7503 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3564⟩,⟨⟨Z607,(R (R (R Z5151 u14 14) u78 78) u107 107),Z607,Z607⟩,⟨Z1788,(R Z6753 u68 68),Z1788,Z1788⟩,⟨Z2731,(R Z7847 u64 64),Z2731,Z2731⟩,Z3858⟩,⟨⟨(R u93 Z1083 93),(R Z5561 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u40 Z2041 40),(R Z6869 u68 68),(R u40 Z2041 40),(R u40 Z2041 40)⟩,Z2893,Z4336⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4872 u8 8),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1383,(R Z6016 u68 68),Z1383,Z1383⟩,⟨(R u109 Z2323 109),(R (R Z7361 u64 64) u98 98),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3306⟩,⟨⟨Z459,(R (R Z5093 u14 14) u78 78),Z459,Z459⟩,⟨(R u93 Z1531 93),(R Z6496 u98 98),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2549 113),(R Z7639 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3635⟩,⟨⟨(R (R Z803 u8 8) u14 14),(R (R Z5173 u14 14) u78 78),(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨Z1827,(R (R Z6778 u64 64) u68 68),Z1827,Z1827⟩,Z2771,Z3884⟩,⟨⟨(R Z1147 u88 88),Z5613,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2150,(R Z7033 u64 64),Z2150,Z2150⟩,Z2978,(R Z4446 u107 107)⟩⟩,⟨⟨⟨Z218,(R (R Z4914 u14 14) u78 78),Z218,Z218⟩,⟨Z1416,Z6200,Z1416,Z1416⟩,⟨Z2382,(R (R Z7428 u80 80) u88 88),Z2382,Z2382⟩,Z3353⟩,⟨⟨(R Z511 u78 78),(R (R Z5111 u14 14) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1606,Z6576,Z1606,Z1606⟩,⟨(R u49 Z2591 49),(R Z7732 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3718⟩,⟨⟨(R u84 Z925 84),Z5438,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R (R Z1868 u68 68) u98 98),(R Z6809 u68 68),(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,(R u63 Z2796 63),(R (R Z4147 u14 14) u78 78)⟩,⟨⟨(R Z1198 u88 88),(R Z5674 u107 107),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2198,(R Z7193 u80 80),Z2198,Z2198⟩,(R u63 (R u60 Z3005 60) 63),(R Z4644 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4759 u8 8) u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1323,Z5743,Z1323,Z1323⟩,⟨(R u60 Z2256 60),Z7243,(R u60 Z2256 60),(R u60 Z2256 60)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R Z298 u78 78),Z4991,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u29 Z1468 29),Z6376,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2490 49),(R Z7477 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3498⟩,⟨⟨Z577,(R (R Z5136 u14 14) u78 78),Z577,Z577⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6688 u64 64),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u84 Z2670 84),Z7792,(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3799⟩,⟨⟨(R u84 Z1030 84),Z5519,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R (R Z1976 u98 98) u104 104),(R (R Z6845 u68 68) u98 98),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,(R u40 Z2856 40),(R (R Z4175 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4836 u8 8),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1357,(R Z5968 u68 68),Z1357,Z1357⟩,⟨(R u45 Z2302 45),(R Z7292 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3198⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),(R Z5032 u103 103),(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨(R u93 Z1497 93),Z6444,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2519 113),(R Z7508 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3591⟩,⟨⟨(R (R Z617 u68 68) u80 80),(R (R (R Z5157 u14 14) u78 78) u103 103),(R (R Z617 u68 68) u80 80),(R (R Z617 u68 68) u80 80)⟩,⟨(R Z1814 u103 103),(R Z6758 u68 68),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2748,(R Z7852 u64 64),Z2748,Z2748⟩,Z3866⟩,⟨⟨Z1106,Z5587,Z1106,Z1106⟩,⟨(R u40 (R Z2055 u8 8) 40),(R Z6874 u68 68),(R u40 (R Z2055 u8 8) 40),(R u40 (R Z2055 u8 8) 40)⟩,(R u113 Z2927 113),Z4362⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4881 u8 8) u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1394,(R (R Z6028 u64 64) u68 68),Z1394,Z1394⟩,⟨(R u45 Z2330 45),Z7390,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z488,(R (R Z5097 u14 14) u78 78),Z488,Z488⟩,⟨(R u29 Z1554 29),Z6520,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2555 113),(R Z7674 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3642⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5179 u14 14) u78 78) u107 107),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u40 Z1831 40),(R (R Z6784 u68 68) u80 80),(R u40 Z1831 40),(R u40 Z1831 40)⟩,Z2775,(R (R (R Z3979 u8 8) u14 14) u78 78)⟩,⟨⟨Z1155,Z5620,Z1155,Z1155⟩,⟨Z2156,Z7165,Z2156,Z2156⟩,Z2990,Z4494⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4919 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u60 Z1423 60),(R Z6232 u64 64),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2393 45),(R (R (R Z7433 u64 64) u80 80) u88 88),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3365⟩,⟨⟨(R Z533 u15 15),(R (R Z5117 u14 14) u78 78),(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R Z1629 u64 64),Z6592,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2605 113),(R Z7737 u98 98),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3735⟩,⟨⟨Z936,(R Z5456 u103 103),Z936,Z936⟩,⟨(R u45 Z1873 45),(R (R Z6823 u68 68) u88 88),(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2817,(R (R Z4154 u14 14) u78 78)⟩,⟨⟨Z1210,(R Z5694 u107 107),Z1210,Z1210⟩,⟨Z2210,(R Z7200 u80 80),Z2210,Z2210⟩,(R (R (R Z3046 u107 107) u124 124) u127 127),Z4702⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4763 u8 8) u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1335,(R Z5791 u103 103),Z1335,Z1335⟩,⟨Z2279,(R Z7248 u98 98),Z2279,Z2279⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R (R Z324 u8 8) u15 15),(R Z5004 u103 103),(R (R Z324 u8 8) u15 15),(R (R Z324 u8 8) u15 15)⟩,⟨(R u29 Z1475 29),Z6392,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2507 113),(R Z7484 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3528⟩,⟨⟨Z581,(R (R Z5141 u14 14) u78 78),Z581,Z581⟩,⟨Z1733,(R Z6700 u64 64),Z1733,Z1733⟩,⟨(R u49 Z2682 49),(R Z7831 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3813⟩,⟨⟨(R (R u84 (R Z1040 u68 68) 84) u88 88),(R Z5534 u103 103),(R (R u84 (R Z1040 u68 68) 84) u88 88),(R (R u84 (R Z1040 u68 68) 84) u88 88)⟩,⟨(R u40 Z1987 40),(R Z6850 u68 68),(R u40 Z1987 40),(R u40 Z1987 40)⟩,Z2871,(R (R Z4184 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4850 u8 8),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1362,(R (R Z5984 u68 68) u88 88),Z1362,Z1362⟩,⟨(R u109 Z2313 109),(R Z7305 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3209⟩,⟨⟨Z406,(R Z5042 u107 107),Z406,Z406⟩,⟨(R u29 Z1502 29),(R Z6460 u88 88),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2524 49),(R Z7522 u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3613⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R Z5161 u14 14) u78 78),(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u40 Z1819 40),(R Z6762 u68 68),(R u40 Z1819 40),(R u40 Z1819 40)⟩,Z2755,Z3875⟩,⟨⟨Z1127,Z5593,Z1127,Z1127⟩,⟨(R u45 Z2090 45),(R Z6879 u68 68),(R u45 Z2090 45),(R u45 Z2090 45)⟩,Z2946,Z4378⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4906 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1407,(R Z6124 u88 88),Z1407,Z1407⟩,⟨(R u45 Z2335 45),(R (R Z7399 u80 80) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3320⟩,⟨⟨Z500,(R (R Z5103 u14 14) u78 78),Z500,Z500⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z6536 u98 98),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2576 49),(R Z7683 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3684⟩,⟨⟨(R Z906 u20 20),(R (R Z5188 u14 14) u78 78),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u40 Z1835 40),(R (R Z6791 u68 68) u80 80),(R u40 Z1835 40),(R u40 Z1835 40)⟩,Z2781,Z4070⟩,⟨⟨Z1170,Z5645,Z1170,Z1170⟩,⟨Z2166,Z7183,Z2166,Z2166⟩,(R Z2995 u124 124),Z4556⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u14 14),Z4961,(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨(R u60 Z1432 60),Z6260,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2435,(R Z7442 u80 80),Z2435,Z2435⟩,Z3410⟩,⟨⟨(R u79 Z550 79),(R (R (R Z5121 u14 14) u78 78) u107 107),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6636,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2615 113),(R Z7748 u98 98),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3756⟩,⟨⟨(R Z960 u20 20),Z5469,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u109 Z1906 109),(R (R (R Z6828 u64 64) u68 68) u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R Z2836 u103 103),(R (R (R Z4159 u14 14) u78 78) u103 103)⟩,⟨⟨(R (R Z1227 u8 8) u20 20),(R Z5717 u103 103),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2215,(R Z7214 u64 64),Z2215,Z2215⟩,(R (R (R Z3050 u107 107) u124 124) u127 127),(R Z4736 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4745 u8 8) u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1287 93),(R Z5727 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2246,(R Z7232 u88 88),Z2246,Z2246⟩,(R u60 Z3060 60)⟩,⟨⟨Z286,Z4974,Z286,Z286⟩,⟨Z1445,(R Z6316 u80 80),Z1445,Z1445⟩,⟨Z2467,(R (R (R Z7452 u64 64) u80 80) u98 98),Z2467,Z2467⟩,Z3471⟩,⟨⟨Z567,(R (R Z5128 u14 14) u78 78),Z567,Z567⟩,⟨(R (R Z1658 u80 80) u88 88),Z6660,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u60 Z2645 60),(R (R Z7765 u64 64) u98 98),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3764⟩,⟨⟨(R u84 Z971 84),Z5490,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u40 Z1937 40),(R Z6836 u68 68),(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R u40 Z2843 40),(R (R (R Z4166 u14 14) u78 78) u107 107)⟩⟩,⟨⟨⟨Z35,(R Z4808 u8 8),Z35,Z35⟩,⟨Z1347,(R Z5830 u103 103),Z1347,Z1347⟩,⟨(R (R Z2291 u107 107) u124 124),Z7283,(R (R Z2291 u107 107) u124 124),(R (R Z2291 u107 107) u124 124)⟩,Z3158⟩,⟨⟨Z332,(R Z5015 u107 107),Z332,Z332⟩,⟨(R u93 Z1486 93),(R Z6412 u98 98),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2512 113),(R Z7489 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3546⟩,⟨⟨Z594,(R (R Z5148 u14 14) u78 78),Z594,Z594⟩,⟨Z1765,(R (R Z6749 u68 68) u80 80),Z1765,Z1765⟩,⟨(R u113 Z2719 113),Z7844,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3830⟩,⟨⟨(R u93 Z1076 93),(R Z5545 u107 107),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u40 Z2035 40),(R (R Z6855 u64 64) u68 68),(R u40 Z2035 40),(R u40 Z2035 40)⟩,(R (R Z2890 u88 88) u104 104),Z4330⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4868 u8 8) u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1377,(R Z6004 u68 68),Z1377,Z1377⟩,⟨(R u109 Z2319 109),(R (R Z7342 u64 64) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R u65 Z446 65),(R (R Z5090 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1527 93),(R Z6484 u88 88),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2530 49),Z7625,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3620⟩,⟨⟨Z796,(R (R (R Z5168 u14 14) u78 78) u103 103),Z796,Z796⟩,⟨(R u40 Z1824 40),(R Z6770 u68 68),(R u40 Z1824 40),(R u40 Z1824 40)⟩,Z2768,Z3881⟩,⟨⟨(R Z1143 u88 88),Z5606,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2136,(R (R Z6945 u64 64) u80 80),Z2136,Z2136⟩,(R u60 Z2961 60),Z4422⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R (R Z4911 u14 14) u78 78),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1412,Z6180,Z1412,Z1412⟩,⟨(R u109 Z2360 109),(R (R Z7423 u80 80) u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3339⟩,⟨⟨(R Z508 u78 78),(R (R Z5108 u14 14) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u93 Z1590 93),(R Z6560 u98 98),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2588 49),Z7723,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3707⟩,⟨⟨(R u84 Z922 84),Z5432,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R (R Z1865 u98 98) u104 104),(R (R Z6805 u64 64) u68 68),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,Z2786,(R (R Z4138 u14 14) u78 78)⟩,⟨⟨(R Z1195 u88 88),Z5658,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2185,(R (R Z7190 u80 80) u88 88),Z2185,Z2185⟩,(R u63 (R u60 Z3000 60) 63),Z4614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4756 u8 8) u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1307,Z5736,Z1307,Z1307⟩,⟨(R u60 Z2252 60),(R Z7236 u88 88),(R u60 Z2252 60),(R u60 Z2252 60)⟩,(R u60 Z3067 60)⟩,⟨⟨(R Z295 u78 78),(R Z4983 u103 103),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u84 Z1453 84),(R Z6356 u88 88),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7472 u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3491⟩,⟨⟨Z571,(R (R (R Z5132 u14 14) u78 78) u107 107),Z571,Z571⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6676,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u84 Z2664 84),Z7785,(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3774⟩,⟨⟨(R u84 Z1017 84),Z5514,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1972 u98 98) u104 104),(R (R Z6842 u68 68) u98 98),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,(R u40 Z2850 40),(R (R Z4171 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4827 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1354,(R Z5858 u107 107),Z1354,Z1354⟩,⟨(R u45 Z2297 45),Z7288,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R Z3183 u61 61)⟩,⟨⟨(R Z349 u103 103),Z5027,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1492 93),Z6432,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2516 113),(R Z7505 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3572⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R (R Z5152 u14 14) u78 78),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨Z1789,(R (R Z6754 u68 68) u98 98),Z1789,Z1789⟩,⟨Z2734,(R Z7848 u64 64),Z2734,Z2734⟩,Z3859⟩,⟨⟨Z1091,(R Z5562 u103 103),Z1091,Z1091⟩,⟨(R u40 Z2042 40),(R Z6870 u68 68),(R u40 Z2042 40),(R u40 Z2042 40)⟩,(R u49 Z2895 49),Z4350⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4874 u8 8),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1384,(R Z6020 u68 68),Z1384,Z1384⟩,⟨(R u109 Z2325 109),(R Z7369 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3310⟩,⟨⟨Z469,(R (R (R Z5094 u14 14) u78 78) u103 103),Z469,Z469⟩,⟨(R u93 Z1533 93),Z6500,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2550 113),(R (R Z7643 u88 88) u98 98),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3637⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5174 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1828,(R (R (R Z6781 u68 68) u80 80) u88 88),Z1828,Z1828⟩,Z2772,Z3885⟩,⟨⟨Z1148,Z5615,Z1148,Z1148⟩,⟨Z2151,(R Z7080 u80 80),Z2151,Z2151⟩,Z2979,Z4450⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z4915 u14 14) u78 78) u107 107),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u60 Z1417 60),Z6212,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2383 45),(R (R Z7429 u80 80) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3357⟩,⟨⟨Z512,(R (R Z5113 u14 14) u78 78),Z512,Z512⟩,⟨Z1612,Z6580,Z1612,Z1612⟩,⟨(R u113 Z2602 113),(R Z7734 u98 98),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3719⟩,⟨⟨Z926,Z5441,Z926,Z926⟩,⟨(R (R Z1869 u68 68) u104 104),(R (R Z6818 u68 68) u88 88),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,Z2797,(R (R Z4148 u14 14) u78 78)⟩,⟨⟨(R Z1199 u88 88),(R (R Z5681 u103 103) u107 107),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2199,(R Z7195 u80 80),Z2199,Z2199⟩,(R u63 (R u60 Z3006 60) 63),(R Z4651 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R (R Z4760 u8 8) u14 14) u78 78) u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1327,Z5757,Z1327,Z1327⟩,⟨(R u60 Z2258 60),Z7245,(R u60 Z2258 60),(R u60 Z2258 60)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R Z299 u78 78),(R Z4994 u103 103),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u29 Z1469 29),Z6380,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2494 49),(R Z7479 u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3500⟩,⟨⟨Z578,(R (R Z5138 u14 14) u78 78),Z578,Z578⟩,⟨Z1723,Z6692,Z1723,Z1723⟩,⟨(R u84 Z2673 84),(R Z7796 u64 64),(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3800⟩,⟨⟨(R (R u84 (R Z1036 u68 68) 84) u88 88),(R Z5526 u107 107),(R (R u84 (R Z1036 u68 68) 84) u88 88),(R (R u84 (R Z1036 u68 68) 84) u88 88)⟩,⟨(R u40 Z1978 40),(R (R Z6846 u68 68) u98 98),(R u40 Z1978 40),(R u40 Z1978 40)⟩,(R u40 Z2859 40),(R (R Z4176 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4838 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1358,(R Z5976 u68 68),Z1358,Z1358⟩,⟨(R u45 Z2305 45),(R (R Z7295 u80 80) u88 88),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3206⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z5034 u103 103),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z6448 u64 64),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u113 Z2521 113),(R Z7509 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3594⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5158 u14 14) u78 78),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z1815 u107 107),(R Z6759 u68 68),(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z2749,Z3868⟩,⟨⟨Z1107,Z5588,Z1107,Z1107⟩,⟨(R u40 (R Z2056 u8 8) 40),(R Z6875 u68 68),(R u40 (R Z2056 u8 8) 40),(R u40 (R Z2056 u8 8) 40)⟩,(R u113 Z2928 113),Z4364⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4887 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1395,Z6052,Z1395,Z1395⟩,⟨(R u45 Z2331 45),(R Z7391 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3314 u127 127)⟩,⟨⟨Z489,(R (R Z5098 u14 14) u78 78),Z489,Z489⟩,⟨(R u29 Z1555 29),Z6525,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2557 113),(R Z7678 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3644⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5181 u14 14) u78 78) u107 107),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1832,(R (R Z6786 u68 68) u80 80),Z1832,Z1832⟩,Z2776,(R (R (R Z3980 u8 8) u14 14) u78 78)⟩,⟨⟨Z1158,(R Z5628 u103 103),Z1158,Z1158⟩,⟨Z2157,(R Z7172 u64 64),Z2157,Z2157⟩,Z2991,Z4506⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4952,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1425,Z6240,Z1425,Z1425⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z7437 u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3366⟩,⟨⟨(R u79 Z539 79),(R (R Z5118 u14 14) u78 78),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1630 u64 64),Z6596,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u113 Z2612 113),(R Z7738 u98 98),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3737⟩,⟨⟨Z954,(R Z5458 u107 107),Z954,Z954⟩,⟨(R u45 Z1879 45),(R (R Z6824 u68 68) u88 88),(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z2820,(R (R Z4155 u14 14) u78 78)⟩,⟨⟨Z1216,(R Z5696 u107 107),Z1216,Z1216⟩,⟨Z2212,(R (R Z7201 u64 64) u80 80),Z2212,Z2212⟩,(R (R Z3047 u124 124) u127 127),Z4714⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4764 u8 8) u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1337,Z5800,Z1337,Z1337⟩,⟨Z2281,(R Z7254 u98 98),Z2281,Z2281⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R (R Z325 u8 8) u15 15),Z5005,(R (R Z325 u8 8) u15 15),(R (R Z325 u8 8) u15 15)⟩,⟨(R u29 Z1477 29),Z6396,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2508 113),(R (R Z7485 u64 64) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3531⟩,⟨⟨Z582,(R (R (R Z5142 u14 14) u78 78) u107 107),Z582,Z582⟩,⟨Z1734,Z6704,Z1734,Z1734⟩,⟨(R Z2705 u61 61),(R Z7832 u64 64),(R Z2705 u61 61),(R Z2705 u61 61)⟩,Z3816⟩,⟨⟨(R (R u84 (R Z1041 u68 68) 84) u88 88),(R Z5536 u107 107),(R (R u84 (R Z1041 u68 68) 84) u88 88),(R (R u84 (R Z1041 u68 68) 84) u88 88)⟩,⟨Z2003,(R Z6851 u68 68),Z2003,Z2003⟩,Z2877,Z4314⟩⟩,⟨⟨⟨Z88,(R (R Z4851 u8 8) u103 103),Z88,Z88⟩,⟨Z1368,(R Z5988 u68 68),Z1368,Z1368⟩,⟨(R u109 Z2314 109),(R Z7308 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z408 1),(R Z5043 u107 107),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1504 29),(R Z6468 u88 88),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2525 49),Z7553,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3614⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R Z5163 u14 14) u78 78),(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨Z1820,(R (R Z6763 u64 64) u68 68),Z1820,Z1820⟩,Z2756,Z3876⟩,⟨⟨Z1131,Z5594,Z1131,Z1131⟩,⟨(R u109 Z2115 109),(R (R Z6880 u64 64) u68 68),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u60 Z2949 60),Z4382⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R (R Z4907 u14 14) u78 78),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1408,(R Z6132 u98 98),Z1408,Z1408⟩,⟨(R u45 Z2337 45),(R Z7409 u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3328⟩,⟨⟨Z501,(R (R Z5104 u14 14) u78 78),Z501,Z501⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z6544 u98 98),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2577 49),(R (R Z7684 u64 64) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3689⟩,⟨⟨(R Z907 u20 20),Z5421,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u40 Z1836 40),(R (R (R Z6792 u64 64) u68 68) u80 80),(R u40 Z1836 40),(R u40 Z1836 40)⟩,Z2782,Z4114⟩,⟨⟨Z1172,Z5653,Z1172,Z1172⟩,⟨Z2175,Z7186,Z2175,Z2175⟩,(R Z2996 u124 124),(R Z4558 u103 103)⟩⟩,⟨⟨⟨(R (R Z273 u8 8) u14 14),Z4962,(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1440,Z6276,Z1440,Z1440⟩,⟨Z2448,(R (R Z7444 u80 80) u98 98),Z2448,Z2448⟩,Z3417⟩,⟨⟨(R u79 Z555 79),(R (R Z5122 u14 14) u78 78),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1654 u88 88),Z6640,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2616 113),(R Z7754 u98 98),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3758⟩,⟨⟨(R u84 Z967 84),Z5471,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1920 u103 103),(R (R Z6829 u68 68) u98 98),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R (R Z2837 u103 103) u127 127),(R (R (R Z4160 u14 14) u78 78) u103 103)⟩,⟨⟨Z1254,Z5718,Z1254,Z1254⟩,⟨Z2242,Z7222,Z2242,Z2242⟩,(R (R Z3051 u107 107) u127 127),(R Z4740 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4753 u8 8) u14 14) u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1292 93),(R Z5728 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u60 Z2248 60),(R Z7233 u88 88),(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R u60 Z3061 60)⟩,⟨⟨Z289,Z4979,Z289,Z289⟩,⟨(R u84 Z1447 84),(R Z6341 u80 80),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2473,(R Z7454 u80 80),Z2473,Z2473⟩,Z3473⟩,⟨⟨Z568,(R (R Z5129 u14 14) u78 78),Z568,Z568⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6664,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2651 u20 20),Z7776,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3767⟩,⟨⟨(R u84 Z972 84),(R Z5494 u107 107),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1960,(R (R Z6838 u64 64) u68 68),Z1960,Z1960⟩,Z2844,(R (R (R Z4167 u14 14) u78 78) u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4809 u8 8),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1348,(R Z5838 u107 107),Z1348,Z1348⟩,⟨(R (R Z2292 u107 107) u124 124),Z7284,(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R u79 Z334 79),Z5019,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u93 Z1488 93),Z6416,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2513 113),(R Z7501 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3547⟩,⟨⟨Z595,(R (R (R Z5149 u14 14) u78 78) u103 103),Z595,Z595⟩,⟨Z1770,(R Z6750 u68 68),Z1770,Z1770⟩,⟨(R u113 Z2720 113),(R Z7845 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3837⟩,⟨⟨(R u93 Z1077 93),Z5547,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u40 Z2036 40),(R Z6863 u68 68),(R u40 Z2036 40),(R u40 Z2036 40)⟩,(R (R Z2891 u88 88) u104 104),Z4331⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4869 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1380,(R Z6008 u68 68),Z1380,Z1380⟩,⟨(R u109 Z2320 109),(R Z7352 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3304⟩,⟨⟨(R u65 Z447 65),(R (R Z5091 u14 14) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1528 93),(R Z6488 u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2531 49),(R Z7631 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3632⟩,⟨⟨(R (R (R Z798 u8 8) u14 14) u15 15),(R (R (R Z5170 u14 14) u78 78) u103 103),(R (R (R Z798 u8 8) u14 14) u15 15),(R (R (R Z798 u8 8) u14 14) u15 15)⟩,⟨(R u40 Z1825 40),(R Z6774 u68 68),(R u40 Z1825 40),(R u40 Z1825 40)⟩,Z2769,Z3882⟩,⟨⟨(R Z1144 u88 88),(R Z5609 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2144,Z7029,Z2144,Z2144⟩,(R u60 Z2962 60),Z4434⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),(R (R Z4912 u14 14) u78 78),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1413,Z6184,Z1413,Z1413⟩,⟨(R u109 Z2361 109),(R (R (R Z7424 u80 80) u88 88) u98 98),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3351⟩,⟨⟨Z509,(R (R (R Z5109 u14 14) u78 78) u107 107),Z509,Z509⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z6564 u98 98),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u49 Z2589 49),Z7725,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3710⟩,⟨⟨(R u84 Z923 84),Z5433,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R (R (R Z1866 u68 68) u98 98) u104 104),(R (R Z6806 u68 68) u88 88),(R (R (R Z1866 u68 68) u98 98) u104 104),(R (R (R Z1866 u68 68) u98 98) u104 104)⟩,Z2787,(R (R Z4142 u14 14) u78 78)⟩,⟨⟨(R Z1196 u88 88),(R Z5666 u107 107),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2187 u98 98),(R Z7191 u80 80),(R Z2187 u98 98),(R Z2187 u98 98)⟩,(R u60 Z3003 60),Z4616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4757 u8 8) u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1321,(R Z5738 u107 107),Z1321,Z1321⟩,⟨(R u60 Z2254 60),(R (R Z7237 u64 64) u88 88),(R u60 Z2254 60),(R u60 Z2254 60)⟩,(R u60 Z3068 60)⟩,⟨⟨Z296,Z4984,Z296,Z296⟩,⟨(R u84 Z1456 84),(R Z6364 u98 98),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z7473 u64 64) u80 80),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3495⟩,⟨⟨Z573,(R (R Z5133 u14 14) u78 78),Z573,Z573⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6680,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2666,Z7789,Z2666,Z2666⟩,Z3793⟩,⟨⟨(R u84 Z1019 84),Z5516,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z1973 u98 98) u104 104),(R (R Z6843 u68 68) u98 98),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,(R u40 Z2852 40),(R (R Z4172 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4830 u8 8) u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1355,Z5864,Z1355,Z1355⟩,⟨(R u45 Z2298 45),Z7290,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3195⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),(R (R Z5030 u103 103) u107 107),(R (R (R Z400 u68 68) u80 80) u88 88),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨(R u93 Z1493 93),Z6436,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2517 113),(R Z7506 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3575⟩,⟨⟨(R (R Z613 u68 68) u80 80),(R (R Z5153 u14 14) u78 78),(R (R Z613 u68 68) u80 80),(R (R Z613 u68 68) u80 80)⟩,⟨(R (R Z1812 u103 103) u107 107),(R Z6755 u68 68),(R (R Z1812 u103 103) u107 107),(R (R Z1812 u103 103) u107 107)⟩,⟨Z2742,(R Z7850 u64 64),Z2742,Z2742⟩,Z3860⟩,⟨⟨Z1095,(R Z5572 u107 107),Z1095,Z1095⟩,⟨(R u40 Z2044 40),(R Z6872 u68 68),(R u40 Z2044 40),(R u40 Z2044 40)⟩,(R Z2916 u61 61),Z4354⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4876 u8 8) u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1385,(R Z6021 u68 68),Z1385,Z1385⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z7387 u64 64),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,(R (R Z3311 u124 124) u127 127)⟩,⟨⟨Z475,(R (R Z5095 u14 14) u78 78),Z475,Z475⟩,⟨(R u93 Z1535 93),Z6512,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2552 113),(R (R Z7648 u88 88) u98 98),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3639⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5176 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u40 Z1829 40),(R (R Z6782 u68 68) u80 80),(R u40 Z1829 40),(R u40 Z1829 40)⟩,Z2773,Z3886⟩,⟨⟨Z1149,Z5618,Z1149,Z1149⟩,⟨Z2152,(R (R Z7081 u64 64) u80 80),Z2152,Z2152⟩,Z2982,Z4462⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4916 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1419,Z6216,Z1419,Z1419⟩,⟨(R u45 Z2384 45),(R (R Z7430 u80 80) u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3359⟩,⟨⟨Z522,(R (R Z5115 u14 14) u78 78),Z522,Z522⟩,⟨Z1623,Z6584,Z1623,Z1623⟩,⟨(R u113 Z2603 113),(R Z7735 u98 98),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3722⟩,⟨⟨Z927,(R Z5448 u107 107),Z927,Z927⟩,⟨(R (R (R Z1870 u68 68) u98 98) u104 104),(R (R (R Z6819 u68 68) u88 88) u98 98),(R (R (R Z1870 u68 68) u98 98) u104 104),(R (R (R Z1870 u68 68) u98 98) u104 104)⟩,(R u63 Z2807 63),(R (R Z4151 u14 14) u78 78)⟩,⟨⟨Z1203,(R Z5682 u103 103),Z1203,Z1203⟩,⟨Z2204,(R Z7197 u80 80),Z2204,Z2204⟩,(R u60 Z3009 60),Z4666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4761 u8 8) u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1329,(R Z5764 u103 103),Z1329,Z1329⟩,⟨(R u60 Z2259 60),Z7246,(R u60 Z2259 60),(R u60 Z2259 60)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z300,(R Z4996 u107 107),Z300,Z300⟩,⟨(R u29 Z1470 29),Z6384,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2505 49),(R Z7481 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3505⟩,⟨⟨Z579,(R (R Z5139 u14 14) u78 78),Z579,Z579⟩,⟨Z1727,Z6693,Z1727,Z1727⟩,⟨(R Z2675 u124 124),Z7825,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3803⟩,⟨⟨(R (R u84 Z1037 84) u88 88),Z5527,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u40 Z1983 40),(R (R (R Z6847 u64 64) u68 68) u98 98),(R u40 Z1983 40),(R u40 Z1983 40)⟩,Z2867,(R (R Z4182 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4841 u8 8) u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1359,(R Z5980 u68 68),Z1359,Z1359⟩,⟨(R u45 Z2310 45),(R Z7296 u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3207⟩,⟨⟨(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),(R Z5036 u107 107),(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104)⟩,⟨Z1500,(R Z6452 u88 88),Z1500,Z1500⟩,⟨Z2522,(R Z7510 u88 88),Z2522,Z2522⟩,Z3595⟩,⟨⟨(R u79 Z767 79),(R (R (R Z5159 u14 14) u78 78) u107 107),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z6760 u68 68),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,Z2750,Z3873⟩,⟨⟨Z1108,(R Z5590 u103 103),Z1108,Z1108⟩,⟨Z2083,(R Z6876 u68 68),Z2083,Z2083⟩,(R u113 Z2934 113),Z4370⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4894 u8 8),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1396,Z6068,Z1396,Z1396⟩,⟨(R u45 Z2332 45),Z7393,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨Z495,(R (R Z5100 u14 14) u78 78),Z495,Z495⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6528,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R Z2574 u98 98),(R Z7680 u88 88),(R Z2574 u98 98),(R Z2574 u98 98)⟩,Z3649⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5183 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1833,(R (R Z6788 u68 68) u80 80),Z1833,Z1833⟩,Z2778,(R (R Z4050 u14 14) u78 78)⟩,⟨⟨Z1161,Z5633,Z1161,Z1161⟩,⟨Z2159,(R Z7176 u88 88),Z2159,Z2159⟩,(R Z2993 u124 124),Z4538⟩⟩,⟨⟨⟨(R Z244 u77 77),Z4955,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u60 Z1426 60),Z6244,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z7439 u80 80),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z3373⟩,⟨⟨(R u79 Z543 79),(R (R (R Z5119 u14 14) u78 78) u103 103),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1639,(R Z6600 u64 64),Z1639,Z1639⟩,⟨(R u113 Z2613 113),(R Z7739 u98 98),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3739⟩,⟨⟨(R Z957 u20 20),Z5460,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u45 Z1886 45),(R (R Z6825 u68 68) u88 88),(R u45 Z1886 45),(R u45 Z1886 45)⟩,(R (R Z2834 u103 103) u127 127),(R (R Z4156 u14 14) u78 78)⟩,⟨⟨(R (R Z1224 u8 8) u20 20),Z5708,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2213,(R Z7203 u88 88),Z2213,Z2213⟩,(R (R (R Z3048 u107 107) u124 124) u127 127),Z4716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4766 u8 8) u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1342,(R Z5821 u103 103),Z1342,Z1342⟩,⟨Z2283,Z7274,Z2283,Z2283⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u79 Z328 79),(R Z5006 u107 107),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z6400 u64 64),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2509 113),(R Z7486 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3536⟩,⟨⟨Z583,(R (R Z5143 u14 14) u78 78),Z583,Z583⟩,⟨Z1735,(R Z6708 u64 64),Z1735,Z1735⟩,⟨(R u113 Z2708 113),Z7833,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3817⟩,⟨⟨Z1042,Z5538,Z1042,Z1042⟩,⟨(R u40 Z2031 40),(R Z6852 u68 68),(R u40 Z2031 40),(R u40 Z2031 40)⟩,(R Z2887 u104 104),Z4318⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4852 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1369,(R (R Z5992 u68 68) u98 98),Z1369,Z1369⟩,⟨(R u109 Z2315 109),(R Z7319 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z429,Z5047,Z429,Z429⟩,⟨(R u29 Z1505 29),(R Z6472 u88 88),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2526 49),Z7559,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3615⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R (R Z5165 u14 14) u78 78) u103 103),(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨Z1821,(R (R Z6767 u68 68) u88 88),Z1821,Z1821⟩,Z2757,Z3877⟩,⟨⟨Z1140,Z5596,Z1140,Z1140⟩,⟨(R u109 Z2116 109),(R (R Z6882 u64 64) u68 68),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2956,Z4384⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4908 u14 14) u78 78),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1409,Z6136,Z1409,Z1409⟩,⟨(R u109 Z2356 109),(R (R Z7410 u64 64) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3331⟩,⟨⟨Z505,(R (R Z5105 u14 14) u78 78),Z505,Z505⟩,⟨(R u93 Z1580 93),(R Z6548 u98 98),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2578 49),(R (R Z7686 u64 64) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3690⟩,⟨⟨Z908,Z5424,Z908,Z908⟩,⟨(R u40 Z1837 40),(R (R Z6794 u68 68) u88 88),(R u40 Z1837 40),(R u40 Z1837 40)⟩,Z2783,(R (R Z4130 u14 14) u78 78)⟩,⟨⟨Z1174,Z5654,Z1174,Z1174⟩,⟨Z2178,(R Z7187 u64 64),Z2178,Z2178⟩,Z2997,Z4596⟩⟩,⟨⟨⟨Z276,Z4968,Z276,Z276⟩,⟨(R u84 Z1441 84),Z6288,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u40 Z2450 40),(R (R Z7446 u80 80) u98 98),(R u40 Z2450 40),(R u40 Z2450 40)⟩,Z3422⟩,⟨⟨(R Z562 u107 107),(R (R Z5123 u14 14) u78 78),(R Z562 u107 107),(R Z562 u107 107)⟩,⟨(R Z1655 u80 80),Z6645,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2617 113),(R Z7757 u98 98),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3759⟩,⟨⟨(R u84 Z968 84),Z5477,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1924,(R Z6830 u68 68),Z1924,Z1924⟩,(R (R Z2838 u103 103) u127 127),(R (R Z4162 u14 14) u78 78)⟩,⟨⟨(R u29 Z1255 29),(R Z5719 u107 107),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2243,(R Z7227 u88 88),Z2243,Z2243⟩,(R u60 Z3054 60),(R Z4742 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4754 u8 8) u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1293 93),(R Z5732 u107 107),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2249,(R Z7234 u88 88),Z2249,Z2249⟩,(R u60 Z3062 60)⟩,⟨⟨Z292,Z4980,Z292,Z292⟩,⟨(R u84 Z1450 84),(R (R Z6348 u64 64) u80 80),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z7459 u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3488⟩,⟨⟨Z569,(R (R (R Z5130 u14 14) u78 78) u103 103),Z569,Z569⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6668,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2660,Z7780,Z2660,Z2660⟩,Z3769⟩,⟨⟨Z979,(R Z5495 u107 107),Z979,Z979⟩,⟨Z1970,(R (R Z6839 u68 68) u98 98),Z1970,Z1970⟩,(R u40 Z2846 40),(R (R (R Z4168 u14 14) u78 78) u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4811 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1349,Z5843,Z1349,Z1349⟩,⟨(R (R Z2293 u107 107) u124 124),Z7285,(R (R Z2293 u107 107) u124 124),(R (R Z2293 u107 107) u124 124)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R u79 Z340 79),(R Z5021 u103 103),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u93 Z1489 93),Z6424,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2514 113),(R (R Z7502 u88 88) u98 98),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3563⟩,⟨⟨Z601,(R (R Z5150 u14 14) u78 78),Z601,Z601⟩,⟨Z1783,(R (R Z6752 u68 68) u88 88),Z1783,Z1783⟩,⟨(R u113 Z2726 113),Z7846,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3854⟩,⟨⟨(R u93 Z1082 93),(R (R Z5560 u103 103) u107 107),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u40 Z2038 40),(R (R Z6868 u64 64) u68 68),(R u40 Z2038 40),(R u40 Z2038 40)⟩,(R (R Z2892 u88 88) u104 104),Z4334⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4871 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1382,(R Z6012 u68 68),Z1382,Z1382⟩,⟨(R u109 Z2322 109),(R Z7353 u98 98),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3305⟩,⟨⟨(R Z455 u77 77),(R (R Z5092 u14 14) u78 78),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1530 93),(R (R Z6492 u64 64) u88 88),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2532 49),(R Z7632 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3633⟩,⟨⟨(R (R (R Z799 u8 8) u14 14) u15 15),(R (R (R Z5172 u14 14) u78 78) u107 107),(R (R (R Z799 u8 8) u14 14) u15 15),(R (R (R Z799 u8 8) u14 14) u15 15)⟩,⟨Z1826,(R Z6777 u68 68),Z1826,Z1826⟩,Z2770,Z3883⟩,⟨⟨(R Z1145 u88 88),Z5610,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2145,(R Z7030 u64 64),Z2145,Z2145⟩,Z2965,Z4442⟩⟩,⟨⟨⟨Z194,(R (R (R Z4913 u14 14) u78 78) u103 103),Z194,Z194⟩,⟨Z1414,(R Z6196 u98 98),Z1414,Z1414⟩,⟨(R u109 Z2363 109),(R (R Z7425 u80 80) u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3352⟩,⟨⟨(R Z510 u78 78),(R (R Z5110 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R (R Z6568 u64 64) u98 98),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u49 Z2590 49),Z7730,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3716⟩,⟨⟨(R u84 Z924 84),(R Z5437 u107 107),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R Z6808 u68 68) u98 98),(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R (R Z1867 u68 68) u98 98) u104 104)⟩,(R u63 Z2795 63),(R (R Z4146 u14 14) u78 78)⟩,⟨⟨(R Z1197 u88 88),Z5670,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2197,(R (R Z7192 u80 80) u98 98),Z2197,Z2197⟩,(R u63 (R u60 Z3004 60) 63),(R Z4636 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4758 u8 8) u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1322,(R Z5739 u107 107),Z1322,Z1322⟩,⟨Z2255,Z7241,Z2255,Z2255⟩,(R u60 Z3072 60)⟩,⟨⟨(R Z297 u78 78),Z4986,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1462 u124 124),Z6368,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z7475 u80 80),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3496⟩,⟨⟨Z576,(R (R Z5134 u14 14) u78 78),Z576,Z576⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6681,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u84 Z2667 84),(R Z7790 u64 64),(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3794⟩,⟨⟨(R u84 Z1024 84),Z5517,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1974 u104 104),(R (R Z6844 u68 68) u98 98),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2853,(R (R Z4174 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4831 u8 8),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1356,(R Z5964 u68 68),Z1356,Z1356⟩,⟨(R u45 Z2301 45),(R Z7291 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3197⟩,⟨⟨(R (R (R Z401 u68 68) u80 80) u104 104),(R Z5031 u103 103),(R (R (R Z401 u68 68) u80 80) u104 104),(R (R (R Z401 u68 68) u80 80) u104 104)⟩,⟨(R u93 Z1495 93),Z6440,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2518 113),(R Z7507 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3589⟩,⟨⟨(R (R Z616 u68 68) u80 80),(R (R Z5155 u14 14) u78 78),(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,⟨(R (R Z1813 u103 103) u107 107),(R Z6757 u68 68),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨Z2743,(R Z7851 u64 64),Z2743,Z2743⟩,Z3861⟩,⟨⟨Z1096,(R Z5573 u107 107),Z1096,Z1096⟩,⟨(R u40 (R Z2052 u8 8) 40),(R (R Z6873 u64 64) u68 68),(R u40 (R Z2052 u8 8) 40),(R u40 (R Z2052 u8 8) 40)⟩,(R u113 Z2921 113),Z4356⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4879 u8 8) u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1389,(R Z6024 u68 68),Z1389,Z1389⟩,⟨Z2329,Z7388,Z2329,Z2329⟩,(R (R Z3312 u124 124) u127 127)⟩,⟨⟨Z483,(R (R (R Z5096 u14 14) u78 78) u107 107),Z483,Z483⟩,⟨Z1553,Z6516,Z1553,Z1553⟩,⟨(R u113 Z2553 113),(R Z7673 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3641⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5178 u14 14) u78 78) u107 107),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u40 Z1830 40),(R (R (R Z6783 u68 68) u80 80) u98 98),(R u40 Z1830 40),(R u40 Z1830 40)⟩,Z2774,(R (R (R Z3978 u8 8) u14 14) u78 78)⟩,⟨⟨Z1154,(R Z5619 u107 107),Z1154,Z1154⟩,⟨Z2154,(R Z7083 u88 88),Z2154,Z2154⟩,Z2989,Z4476⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4917 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u60 Z1420 60),Z6228,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z7432 u80 80) u88 88),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3361⟩,⟨⟨Z528,(R (R Z5116 u14 14) u78 78),Z528,Z528⟩,⟨(R Z1628 u64 64),Z6588,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2604 113),(R Z7736 u98 98),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3733⟩,⟨⟨Z934,Z5449,Z934,Z934⟩,⟨Z1871,(R (R Z6820 u68 68) u88 88),Z1871,Z1871⟩,Z2810,(R (R Z4152 u14 14) u78 78)⟩,⟨⟨Z1205,(R Z5693 u107 107),Z1205,Z1205⟩,⟨Z2209,(R Z7199 u80 80),Z2209,Z2209⟩,(R u63 Z3018 63),(R Z4686 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R (R Z4762 u8 8) u14 14) u78 78) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1330,Z5772,Z1330,Z1330⟩,⟨(R u60 Z2261 60),(R Z7247 u64 64),(R u60 Z2261 60),(R u60 Z2261 60)⟩,(R u60 Z3076 60)⟩,⟨⟨Z316,Z4997,Z316,Z316⟩,⟨(R u29 Z1473 29),Z6388,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2506 113),(R (R Z7482 u64 64) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3506⟩,⟨⟨Z580,(R (R (R Z5140 u14 14) u78 78) u103 103),Z580,Z580⟩,⟨Z1729,Z6696,Z1729,Z1729⟩,⟨Z2681,Z7828,Z2681,Z2681⟩,Z3811⟩,⟨⟨(R (R u84 (R Z1038 u68 68) 84) u88 88),Z5533,(R (R u84 (R Z1038 u68 68) 84) u88 88),(R (R u84 (R Z1038 u68 68) 84) u88 88)⟩,⟨(R u40 Z1984 40),(R Z6849 u68 68),(R u40 Z1984 40),(R u40 Z1984 40)⟩,Z2868,(R (R Z4183 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4849 u8 8),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1360,(R (R Z5981 u68 68) u88 88),Z1360,Z1360⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z7302 u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3208⟩,⟨⟨(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),Z5037,(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1501 29),(R (R Z6456 u88 88) u98 98),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2523 49),(R (R Z7511 u64 64) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3596⟩,⟨⟨(R u79 Z768 79),(R (R Z5160 u14 14) u78 78),(R u79 Z768 79),(R u79 Z768 79)⟩,⟨Z1818,(R Z6761 u68 68),Z1818,Z1818⟩,Z2754,Z3874⟩,⟨⟨Z1119,Z5591,Z1119,Z1119⟩,⟨(R u45 Z2084 45),(R (R Z6877 u64 64) u68 68),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2942,Z4376⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4899 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1406,Z6088,Z1406,Z1406⟩,⟨(R u45 Z2334 45),(R Z7394 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3319⟩,⟨⟨Z499,(R (R Z5102 u14 14) u78 78),Z499,Z499⟩,⟨(R u29 Z1564 29),(R Z6532 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2575,(R Z7682 u88 88),Z2575,Z2575⟩,Z3651⟩,⟨⟨Z883,(R (R Z5185 u14 14) u78 78),Z883,Z883⟩,⟨Z1834,(R (R Z6790 u68 68) u80 80),Z1834,Z1834⟩,Z2780,(R (R Z4052 u14 14) u78 78)⟩,⟨⟨Z1167,Z5634,Z1167,Z1167⟩,⟨Z2165,Z7177,Z2165,Z2165⟩,(R Z2994 u124 124),Z4554⟩⟩,⟨⟨⟨Z247,(R Z4960 u107 107),Z247,Z247⟩,⟨(R u60 Z1429 60),(R Z6256 u98 98),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 (R u79 Z2412 79) 109),(R Z7441 u80 80),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,Z3382⟩,⟨⟨(R u79 Z544 79),(R (R Z5120 u14 14) u78 78),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1645,Z6632,Z1645,Z1645⟩,⟨(R u113 Z2614 113),(R (R Z7740 u64 64) u98 98),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3741⟩,⟨⟨(R Z959 u20 20),Z5464,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u109 Z1905 109),(R (R Z6827 u68 68) u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z2835 u127 127),(R (R (R Z4158 u14 14) u78 78) u103 103)⟩,⟨⟨(R (R Z1226 u8 8) u20 20),(R Z5709 u103 103),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2214,Z7212,Z2214,Z2214⟩,(R (R Z3049 u107 107) u124 124),(R (R (R Z4733 u8 8) u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4804 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1344,(R (R Z5823 u103 103) u107 107),Z1344,Z1344⟩,⟨Z2286,Z7275,Z2286,Z2286⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z329,Z5007,Z329,Z329⟩,⟨(R u93 Z1484 93),(R Z6404 u88 88),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2510 113),(R (R Z7487 u64 64) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3540⟩,⟨⟨Z584,(R (R Z5144 u14 14) u78 78),Z584,Z584⟩,⟨Z1736,(R Z6709 u64 64),Z1736,Z1736⟩,⟨(R u113 Z2713 113),Z7835,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3823⟩,⟨⟨(R u29 Z1044 29),(R Z5543 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u40 Z2032 40),(R Z6853 u68 68),(R u40 Z2032 40),(R u40 Z2032 40)⟩,(R Z2888 u88 88),Z4322⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4857 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1374,(R Z5993 u68 68),Z1374,Z1374⟩,⟨(R u109 Z2316 109),(R Z7331 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z434 65),(R (R Z5088 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1507 29),(R Z6476 u88 88),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2528 49),(R Z7565 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3618⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R (R (R Z5166 u14 14) u78 78) u103 103) u107 107),(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨Z1822,(R Z6768 u68 68),Z1822,Z1822⟩,Z2762,Z3878⟩,⟨⟨Z1141,Z5601,Z1141,Z1141⟩,⟨(R u109 Z2128 109),(R (R Z6883 u64 64) u68 68),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u60 Z2958 60),Z4406⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z4909 u14 14) u78 78),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1410,Z6148,Z1410,Z1410⟩,⟨(R u109 Z2357 109),(R Z7421 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3333⟩,⟨⟨(R Z506 u78 78),(R (R Z5106 u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u93 Z1581 93),(R Z6552 u98 98),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2579 49),(R (R Z7687 u64 64) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3691⟩,⟨⟨(R u84 Z920 84),(R Z5425 u107 107),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1838,(R (R Z6796 u68 68) u98 98),Z1838,Z1838⟩,Z2784,(R (R Z4134 u14 14) u78 78)⟩,⟨⟨Z1192,Z5656,Z1192,Z1192⟩,⟨(R Z2183 u98 98),(R Z7188 u80 80),(R Z2183 u98 98),(R Z2183 u98 98)⟩,(R Z2998 u124 124),Z4606⟩⟩,⟨⟨⟨Z277,(R Z4971 u103 103),Z277,Z277⟩,⟨Z1442,(R Z6292 u64 64),Z1442,Z1442⟩,⟨(R u40 Z2453 40),(R (R Z7450 u80 80) u98 98),(R u40 Z2453 40),(R u40 Z2453 40)⟩,Z3469⟩,⟨⟨Z565,(R (R Z5125 u14 14) u78 78),Z565,Z565⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6652 u64 64),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2626,(R Z7761 u98 98),Z2626,Z2626⟩,Z3762⟩,⟨⟨(R u84 Z969 84),(R (R Z5482 u103 103) u107 107),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u40 Z1925 40),(R Z6832 u68 68),(R u40 Z1925 40),(R u40 Z1925 40)⟩,(R (R Z2839 u103 103) u127 127),(R (R Z4163 u14 14) u78 78)⟩,⟨⟨(R u93 Z1281 93),Z5720,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2244,(R (R Z7228 u88 88) u98 98),Z2244,Z2244⟩,(R u60 Z3055 60),(R (R Z4743 u8 8) u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22638 ok22638)
