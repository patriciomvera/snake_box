import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s24041 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 810742501865848876) (lf 90119) (lf 90119)) (node (lf 57727112224777) (lf 810733700471226396) (lf 57727112224777) (lf 57727112224777)) (node (lf 130856783528134) (lf 8560117987306438590472) (lf 130856783528134) (lf 130856783528134)) (lf 974951)) (node (node (lf 110510650499205) (lf 123151745450051) (lf 110510650499205) (lf 110510650499205)) (node (lf 1482805) (lf 7896071241543333707806) (lf 1482805) (lf 1482805)) (node (lf 5973401625) (lf 108861583835156) (lf 5973401625) (lf 5973401625)) (lf 3473693)) (node (node (lf 79724123619464) (lf 864770297587744784) (lf 79724123619464) (lf 79724123619464)) (node (lf 1548459) (lf 963864884029259820) (lf 1548459) (lf 1548459)) (node (lf 1925351) (lf 107764488110136) (lf 1925351) (lf 1925351)) (lf 3490145)) (node (node (lf 121506572181645) (lf 864790088797028376) (lf 121506572181645) (lf 121506572181645)) (node (lf 1026930679425286276) (lf 8265042170506912530496) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1080992019110232232) (lf 129755660517446) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 105557411520536))) (node (node (node (lf 7158066364012550996100) (lf 864790095440904244) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1044936279962452104) (lf 900805693018800156) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1513271052548505616) (lf 9076842994153359736840) (lf 1513271052548505616) (lf 1513271052548505616)) (lf 7852597305)) (node (node (lf 24740957921293) (lf 1008885487810838544) (lf 24740957921293) (lf 24740957921293)) (node (lf 6936804533563976614036) (lf 8264916056523206393896) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 761931) (lf 9003074038853966594068) (lf 761931) (lf 761931)) (lf 3457325)) (node (node (lf 46731190542357) (lf 1008885487811264528) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953559221) (lf 900815588086579246) (lf 12953559221) (lf 12953559221)) (node (lf 7315693605) (lf 130855172161606) (lf 7315693605) (lf 7315693605)) (lf 3449251)) (node (node (lf 999903581552427150) (lf 1008911876090232856) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 48933166964805) (lf 1008923970718318676) (lf 48933166964805) (lf 48933166964805)) (node (lf 131957302051044) (lf 9002893914660080746552) (lf 131957302051044) (lf 131957302051044)) (lf 123151745310744))) (node (node (node (lf 13221601413) (lf 123158389325878) (lf 13221601413) (lf 13221601413)) (node (lf 130303739125901) (lf 8264898036627138740254) (lf 130303739125901) (lf 130303739125901)) (node (lf 102762974726248130400518164) (lf 134149814779916) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1720439936224313406)) (node (node (lf 702640716170477700) (lf 711647909585862672) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1515577) (lf 900812289551695912) (lf 1515577) (lf 1515577)) (node (lf 6241820749) (lf 9076626829067826954262) (lf 6241820749) (lf 6241820749)) (lf 3547567)) (node (node (lf 47830836387863) (lf 1080949679992307736) (lf 47830836387863) (lf 47830836387863)) (node (lf 516127) (lf 900818887158333492) (lf 516127) (lf 516127)) (node (lf 7047274535) (lf 8560036937906308562980) (lf 7047274535) (lf 7047274535)) (lf 3506559)) (node (node (lf 88255274414894044026257412) (lf 6641539521041959993372) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7047028745) (lf 7231799291609604079624) (lf 7047028745) (lf 7047028745)) (node (lf 1080995317913796782) (lf 8707836088069808390212) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 107212853313564))) (node (node (node (lf 13355786375) (lf 109964249628744) (lf 13355786375) (lf 13355786375)) (node (lf 96218744414351) (lf 8855220868584682405918) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804250415255) (lf 82473304375316) (lf 135804250415255) (lf 135804250415255)) (lf 3383707)) (node (node (lf 96217938927759) (lf 774698304369164304) (lf 96217938927759) (lf 96217938927759)) (node (lf 4362543129) (lf 7896017206044386557996) (lf 4362543129) (lf 4362543129)) (node (lf 15101321375) (lf 101166210285606) (lf 15101321375) (lf 15101321375)) (lf 3473749)) (node (node (lf 48929945346057) (lf 92364077334552) (lf 48929945346057) (lf 48929945346057)) (node (lf 614467) (lf 109956800512054) (lf 614467) (lf 614467)) (node (lf 9076870068535266164902) (lf 7231952430489609371686) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 963859940119330832)) (node (node (lf 127005338443943) (lf 774704901438930972) (lf 127005338443943) (lf 127005338443943)) (node (lf 1044953874296242312) (lf 8560027915313891016712) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 16577880243) (lf 900806791725080606)))) (node (node (node (node (lf 1204357) (lf 94568939356204) (lf 1204357) (lf 1204357)) (node (lf 128104447402149) (lf 900805692213346332) (lf 128104447402149) (lf 128104447402149)) (node (lf 130856783495310) (lf 8707745983091911983112) (lf 130856783495310) (lf 130856783495310)) (lf 7986667575)) (node (node (lf 900799099506311300) (lf 702640708586242064) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 93091568025198314593337364) (lf 8265042151815214858270) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5973385289) (lf 134150351650836) (lf 5973385289) (lf 5973385289)) (lf 3408159)) (node (node (lf 1543675923) (lf 963849490866290704) (lf 1543675923) (lf 1543675923)) (node (lf 104466222563498) (lf 8855401020266358947884) (lf 104466222563498) (lf 104466222563498)) (node (lf 1990891) (lf 129754720993336) (lf 1990891) (lf 1990891)) (lf 3309923)) (node (node (lf 120958896808076) (lf 1008905279020367896) (lf 120958896808076) (lf 120958896808076)) (node (lf 12027736542807803314182) (lf 1080969471202000960) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906726091) (lf 129756868477016) (lf 15906726091) (lf 15906726091)) (lf 109955995164696))) (node (node (node (lf 1409392645) (lf 98961684193332) (lf 1409392645) (lf 1409392645)) (node (lf 11611234443) (lf 1008892084881031196) (lf 11611234443) (lf 11611234443)) (node (lf 5839167571) (lf 1146892) (lf 5839167571) (lf 5839167571)) (lf 1693418338862694456)) (node (node (lf 42333143932933) (lf 6420169578360718196752) (lf 42333143932933) (lf 42333143932933)) (node (lf 9002857884217955877012) (lf 7895990182247599030312) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827037) (lf 129752439291926) (lf 1827037) (lf 1827037)) (lf 3424565)) (node (node (lf 83418980840614172431630340) (lf 8855446040869469945872) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12685058205) (lf 963865983540953134) (lf 12685058205) (lf 12685058205)) (node (lf 15906709733) (lf 129756868477016) (lf 15906709733) (lf 15906709733)) (lf 3375485)) (node (node (lf 417827) (lf 1008916274136809496) (lf 417827) (lf 417827)) (node (lf 7047028807) (lf 78074452492296) (lf 7047028807) (lf 7047028807)) (node (lf 131957302001836) (lf 8560262128882793775160) (lf 131957302001836) (lf 131957302001836)) (lf 756694358065217564))) (node (node (node (lf 1543577607) (lf 900825483422752832) (lf 1543577607) (lf 1543577607)) (node (lf 1062952877763674276) (lf 774706002426953758) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 65426915254295) (lf 7969876222341210996748) (lf 65426915254295) (lf 65426915254295)) (lf 1835200)) (node (node (lf 774704907479523460) (lf 711647911599128592) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 35737953558553) (lf 92364614500392) (lf 35737953558553) (lf 35737953558553)) (node (lf 6241755165) (lf 9076897045045469675542) (lf 6241755165) (lf 6241755165)) (lf 3293509)) (node (node (lf 84023517546404981246148614) (lf 86865042718744) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1581121) (lf 963869282075770932) (lf 1581121) (lf 1581121)) (node (lf 7986798663) (lf 134151425392676) (lf 7986798663) (lf 7986798663)) (lf 878287698908119056)) (node (node (lf 99517145063557) (lf 711654508668895260) (lf 99517145063557) (lf 99517145063557)) (node (lf 110514274869385) (lf 91268592222216) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584194665) (lf 9002983994349209714758) (lf 7584194665) (lf 7584194665)) (lf 1008895937198424092))) (node (node (node (lf 11208417415) (lf 963880284506996808) (lf 11208417415) (lf 11208417415)) (node (lf 131403384938639) (lf 7896017198347805163550) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798002144061571222) (lf 1212436) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3195149)) (node (node (lf 11745222795) (lf 774698306382430224) (lf 11745222795) (lf 11745222795)) (node (lf 12416614568) (lf 963864884029079596) (lf 12416614568) (lf 12416614568)) (node (lf 1843297) (lf 129753513033766) (lf 1843297) (lf 1843297)) (lf 3408215)) (node (node (lf 48932092846101) (lf 94561624227864) (lf 48932092846101) (lf 48932092846101)) (node (lf 1663171) (lf 117653516156982) (lf 1663171) (lf 1663171)) (node (lf 7047028777) (lf 8560262118987189125158) (lf 7047028777) (lf 7047028777)) (lf 89620666875928)) (node (node (lf 8486285992611741450374) (lf 774704903452196892) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5167996997) (lf 8560036922513145774088) (lf 5167996997) (lf 5167996997)) (lf 958579) (lf 89620801552414)))) (node (node (node (node (lf 1204359) (lf 1008900880973979692) (lf 1204359) (lf 1204359)) (node (lf 101716168319113) (lf 1008892084880850972) (lf 101716168319113) (lf 101716168319113)) (node (lf 5167980561) (lf 8560181037701221892104) (lf 5167980561) (lf 5167980561)) (lf 16577773782)) (node (node (lf 1006739467) (lf 783705503086870544) (lf 1006739467) (lf 1006739467)) (node (lf 101716973740181) (lf 1008893184392658974) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510288921) (lf 9002839851673342902292) (lf 6510288921) (lf 6510288921)) (lf 3522847)) (node (node (lf 12013707411) (lf 864770298393133072) (lf 12013707411) (lf 12013707411)) (node (lf 4362575901) (lf 95663149203502) (lf 4362575901) (lf 4362575901)) (node (lf 1990819) (lf 108864805060676) (lf 1990819) (lf 1990819)) (lf 3285391)) (node (node (lf 1288081172555022350) (lf 5100716056) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 15503794375) (lf 109956800544840) (lf 15503794375) (lf 15503794375)) (node (lf 1941613) (lf 129757942218856) (lf 1941613) (lf 1941613)) (lf 10939432984))) (node (node (node (lf 4630683653) (lf 105564055535670) (lf 4630683653) (lf 4630683653)) (node (lf 8633859947400709554314) (lf 1080949679992766492) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1089988771729391762) (lf 118756651761676) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 208914994790492)) (node (node (lf 86321394720907) (lf 7379400270195359711248) (lf 86321394720907) (lf 86321394720907)) (node (lf 65424767508519) (lf 810740297004122152) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827019) (lf 108861718052886) (lf 1827019) (lf 1827019)) (lf 3391803)) (node (node (lf 85771907383428) (lf 783712100156669976) (lf 85771907383428) (lf 85771907383428)) (node (lf 4362592303) (lf 98961147215924) (lf 4362592303) (lf 4362592303)) (node (lf 16443613413) (lf 134155988795496) (lf 16443613413) (lf 16443613413)) (lf 3473789)) (node (node (lf 1466531) (lf 123151745384472) (lf 1466531) (lf 1466531)) (node (lf 5973286981) (lf 6789068426640514777096) (lf 5973286981) (lf 5973286981)) (node (lf 7449927727) (lf 9076843020541638803512) (lf 7449927727) (lf 7449927727)) (lf 89620667088924))) (node (node (node (lf 2617368583) (lf 107215269232704) (lf 2617368583) (lf 2617368583)) (node (lf 1062952877763625100) (lf 8855211861385427648542) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 103367511432038939215151126) (lf 1163278) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3260675)) (node (node (lf 25840603750407) (lf 6641584550441164013584) (lf 25840603750407) (lf 25840603750407)) (node (lf 3825655833) (lf 1008898681950863400) (lf 3825655833) (lf 3825655833)) (node (lf 1826911) (lf 107763145932836) (lf 1826911) (lf 1826911)) (lf 3227975)) (node (node (lf 963857191810515078) (lf 86867055984664) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 175926223028284) (lf 1080962874132299828) (lf 175926223028284) (lf 175926223028284)) (node (lf 15638257863) (lf 7305793448880598712356) (lf 15638257863) (lf 15638257863)) (lf 878297594512916496)) (node (node (lf 8412490009117514285188) (lf 6641584557038233780252) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128107668906181) (lf 108860778528776) (lf 128107668906181) (lf 128107668906181)) (node (lf 16175194345) (lf 8707908156658962727000) (lf 16175194345) (lf 16175194345)) (lf 756694358199435294))) (node (node (node (lf 22541666230281) (lf 5637767235) (lf 22541666230281) (lf 22541666230281)) (node (lf 1071961176664260750) (lf 900806791724974110) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1777753) (lf 118757188632596) (lf 1777753) (lf 1777753)) (lf 3277077)) (node (node (lf 6420178585566483398790) (lf 7379481334988652527632) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 499763) (lf 864785691555921964) (lf 499763) (lf 499763)) (node (lf 123709958095064) (lf 1605700) (lf 123709958095064) (lf 123709958095064)) (lf 3391835)) (node (node (lf 10330573028832560988168) (lf 1008900880973791256) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 97926681115943860034904130) (lf 123151745450038) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 128108608430249) (lf 129754720993336) (lf 128108608430249) (lf 128108608430249)) (lf 107212987154456)) (node (node (lf 31338833174565) (lf 783712100693688348) (lf 31338833174565) (lf 31338833174565)) (node (lf 7315496973) (lf 118756383326216) (lf 7315496973) (lf 7315496973)) (lf 7852433461) (lf 1008893184392585246)))) (node (node (node (node (lf 1335435) (lf 864786790463569966) (lf 1335435) (lf 1335435)) (node (lf 828755251310133384) (lf 864776895999770652) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 6510157841) (lf 8560262102494514708488) (lf 6510157841) (lf 6510157841)) (lf 7986815065)) (node (node (lf 11476787339) (lf 900799095143333904) (lf 11476787339) (lf 11476787339)) (node (lf 134702859493557) (lf 1080950779504394270) (lf 134702859493557) (lf 134702859493557)) (node (lf 14564376776) (lf 8560181044298291658772) (lf 14564376776) (lf 14564376776)) (lf 3326245)) (node (node (lf 14161436819) (lf 900799095412162576) (lf 14161436819) (lf 14161436819)) (node (lf 499765) (lf 7379562416274619760686) (lf 499765) (lf 499765)) (node (lf 7047258181) (lf 134153572876356) (lf 7047258181) (lf 7047258181)) (lf 3252619)) (node (node (lf 104464276177038) (lf 900825483422728216) (lf 104464276177038) (lf 104464276177038)) (node (lf 14430036103) (lf 1080973869248577608) (lf 14430036103) (lf 14430036103)) (node (lf 62129722466349) (lf 134156391448686) (lf 62129722466349) (lf 62129722466349)) (lf 117653516083224))) (node (node (node (lf 11074084997) (lf 5637693494) (lf 11074084997) (lf 11074084997)) (node (lf 11068532865973856059428) (lf 7084306415907579953182) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 102762089264516544363790356) (lf 8560036924712169029644) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1711431637323710524)) (node (node (lf 95117487743109) (lf 6198817656675055681552) (lf 95117487743109) (lf 95117487743109)) (node (lf 65424633258007) (lf 963862685005824040) (lf 65424633258007) (lf 65424633258007)) (node (lf 6510321749) (lf 134150485868566) (lf 6510321749) (lf 6510321749)) (lf 3408193)) (node (node (lf 1237015) (lf 900805692213133336) (lf 1237015) (lf 1237015)) (node (lf 4228309023) (lf 864790089602433076) (lf 4228309023) (lf 4228309023)) (node (lf 16443547813) (lf 135256305746036) (lf 16443547813) (lf 16443547813)) (lf 3383707)) (node (node (lf 55528894341157) (lf 131948912214040) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166948361) (lf 9002677715489687502856) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175194343) (lf 8707755023276515573828) (lf 16175194343) (lf 16175194343)) (lf 900809546141335580))) (node (node (node (lf 4765048839) (lf 963875884313002048) (lf 4765048839) (lf 4765048839)) (node (lf 61026049777679) (lf 783713201681711134) (lf 61026049777679) (lf 61026049777679)) (node (lf 122610110881991) (lf 127552879132686) (lf 122610110881991) (lf 122610110881991)) (lf 3449251)) (node (node (lf 9731956875) (lf 756683907336044560) (lf 9731956875) (lf 9731956875)) (node (lf 3825639465) (lf 7895990184446622285868) (lf 3825639465) (lf 3825639465)) (node (lf 6376054815) (lf 129753378816036) (lf 6376054815) (lf 6376054815)) (lf 3244369)) (node (node (lf 13745439023113) (lf 810740295393411096) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559225) (lf 105558753935414) (lf 12953559225) (lf 12953559225)) (node (lf 16040911015) (lf 101166210285606) (lf 16040911015) (lf 16040911015)) (lf 900799095143686160)) (node (node (lf 30239724216359) (lf 7895963154052764991516) (lf 30239724216359) (lf 30239724216359)) (node (lf 1044953874296258756) (lf 134149546344456) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16577896691) (lf 9076897090125446414440) (lf 16577896691) (lf 16577896691)) (lf 89620801306654))) (node (node (node (lf 92918464454791) (lf 131948912148547) (lf 92918464454791) (lf 92918464454791)) (node (lf 12148170899) (lf 1008893184392478750) (lf 12148170899) (lf 12148170899)) (node (lf 48934106603545) (lf 134150351650836) (lf 48934106603545) (lf 48934106603545)) (lf 3490073)) (node (node (lf 1140957193) (lf 810727102864588816) (lf 1140957193) (lf 1140957193)) (node (lf 417835) (lf 8855301941074556616748) (lf 417835) (lf 417835)) (node (lf 1925349) (lf 1933420) (lf 1925349) (lf 1925349)) (lf 3318163)) (node (node (lf 1279072873654419468) (lf 95662612267032) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 125907571875973) (lf 1080987063388209206) (lf 125907571875973) (lf 125907571875973)) (node (lf 132506789159081) (lf 118760409858116) (lf 132506789159081) (lf 132506789159081)) (lf 95668450738200)) (node (node (lf 57728185999399) (lf 810733698457960476) (lf 57728185999399) (lf 57728185999399)) (node (lf 16040681615) (lf 134149546344456) (lf 16040681615) (lf 16040681615)) (lf 134706416615604) (lf 900827139132686376))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 94568939175980) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999369) (lf 8264952078723155656732) (lf 57728185999369) (lf 57728185999369)) (node (lf 122059348295822) (lf 9076626821371245559816) (lf 122059348295822) (lf 122059348295822)) (lf 974935)) (node (node (lf 110512261111941) (lf 123158389325908) (lf 110512261111941) (lf 110512261111941)) (node (lf 64325255864357) (lf 8265006123018195828766) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332287332425) (lf 118757188632596) (lf 53332287332425) (lf 53332287332425)) (lf 3490077)) (node (node (lf 9731948684) (lf 900799095143579664) (lf 9731948684) (lf 9731948684)) (node (lf 1564851) (lf 963864884029325356) (lf 1564851) (lf 1564851)) (node (lf 1990887) (lf 108863999754296) (lf 1990887) (lf 1990887)) (lf 3514795)) (node (node (lf 103364630315148) (lf 900818886352863256) (lf 103364630315148) (lf 103364630315148)) (node (lf 125357547602052) (lf 105558754033728) (lf 125357547602052) (lf 125357547602052)) (node (lf 1080992018976014504) (lf 130855172161606) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 105564055535640))) (node (node (node (lf 1089541) (lf 900818892459933748) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 8265042150715703230492) (lf 1400875) (lf 1400875)) (node (lf 1513271053890682896) (lf 9076897037348888281096) (lf 1513271053890682896) (lf 1513271053890682896)) (lf 7852466233)) (node (node (lf 42333143965709) (lf 1080943082922508304) (lf 42333143965709) (lf 42333143965709)) (node (lf 9002857885867424759972) (lf 8855211866882985787432) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 778323) (lf 1228822) (lf 778323) (lf 778323)) (lf 3359023)) (node (node (lf 46732801155093) (lf 1080943082922934288) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953559213) (lf 900815588623450158) (lf 12953559213) (lf 12953559213)) (node (lf 7852564549) (lf 134153707094086) (lf 7852564549) (lf 7852564549)) (lf 3539321)) (node (node (lf 303139) (lf 109956263641112) (lf 303139) (lf 303139)) (node (lf 57729259987013) (lf 1080981565829988436) (lf 57729259987013) (lf 57729259987013)) (node (lf 1080994218402152620) (lf 7969885253729721565240) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 123158389325848))) (node (node (node (lf 11074183301) (lf 131952334995510) (lf 11074183301) (lf 11074183301)) (node (lf 130304812884133) (lf 774706000950558750) (lf 130304812884133) (lf 130304812884133)) (node (lf 1761367) (lf 7231952416195958210572) (lf 1761367) (lf 1761367)) (lf 16175079617)) (node (node (lf 774698310208405636) (lf 7084261372214724771856) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 35737953558581) (lf 900812290088566824) (lf 35737953558581) (lf 35737953558581)) (node (lf 761941) (lf 7305793441184017317910) (lf 761941) (lf 761941)) (lf 3178821)) (node (node (lf 47832447000599) (lf 774706000279355416) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953575599) (lf 8265042163909842763828) (lf 12953575599) (lf 12953575599)) (node (lf 7986864231) (lf 101166076067876) (lf 7986864231) (lf 7986864231)) (lf 3539327)) (node (node (lf 99517413531813) (lf 711654506655629340) (lf 99517413531813) (lf 99517413531813)) (node (lf 57730333745161) (lf 7305586267904576503816) (lf 57730333745161) (lf 57730333745161)) (node (lf 1974385) (lf 9076843027138708570180) (lf 1974385) (lf 1974385)) (lf 89620667334684))) (node (node (node (lf 10134610055) (lf 109956800512067) (lf 10134610055) (lf 10134610055)) (node (lf 131403384971407) (lf 810734797969588254) (lf 131403384971407) (lf 131403384971407)) (node (lf 135804116066455) (lf 82473304375316) (lf 135804116066455) (lf 135804116066455)) (lf 3211529)) (node (node (lf 10671497359) (lf 7084324422609508073488) (lf 10671497359) (lf 10671497359)) (node (lf 3825541145) (lf 8855247897879028072492) (lf 3825541145) (lf 3825541145)) (node (lf 1827031) (lf 108862791794726) (lf 1827031) (lf 1827031)) (lf 3490133)) (node (node (lf 48932092846103) (lf 92364614205464) (lf 48932092846103) (lf 48932092846103)) (node (lf 680003) (lf 1008916274136809526) (lf 680003) (lf 680003)) (node (lf 1908841) (lf 7969822193439333613606) (lf 1908841) (lf 1908841)) (lf 1008895936393117712)) (node (node (lf 127005338427527) (lf 7084324429206577840156) (lf 127005338427527) (lf 127005338427527)) (node (lf 1663051) (lf 6789149491433807593480) (lf 1663051) (lf 1663051)) (lf 16309182643) (lf 900827138461597726)))) (node (node (node (node (lf 1335429) (lf 94568939421740) (lf 1335429) (lf 1335429)) (node (lf 101716168335497) (lf 85767007682588) (lf 101716168335497) (lf 101716168335497)) (node (lf 1071978770662473870) (lf 9002893888271801679880) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 135805928259798)) (node (node (lf 900812293645844612) (lf 711647907975200784) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 93091568025196665124454420) (lf 8855337962174994251806) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48933972287513) (lf 7231952420594004721684) (lf 48933972287513) (lf 48933972287513)) (lf 3440927)) (node (node (lf 3422740499) (lf 1008885487811084304) (lf 3422740499) (lf 3422740499)) (node (lf 1548349) (lf 7896017207143898185774) (lf 1548349) (lf 1548349)) (node (lf 1925315) (lf 130854232637496) (lf 1925315) (lf 1925315)) (lf 3178857)) (node (node (lf 990895282651824268) (lf 1080962874132037656) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 98531217821732469624815622) (lf 963875879145603136) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726059) (lf 130856380121176) (lf 15906726059) (lf 15906726059)) (lf 109964249595928))) (node (node (node (lf 2483134469) (lf 1008905283517022260) (lf 2483134469) (lf 2483134469)) (node (lf 15772000427) (lf 1080949679992700956) (lf 15772000427) (lf 15772000427)) (node (lf 16309215443) (lf 101164465455116) (lf 16309215443) (lf 16309215443)) (lf 1693418338057388088)) (node (node (lf 42334217674757) (lf 6641530507245635469328) (lf 42334217674757) (lf 42334217674757)) (node (lf 9002857885867424645268) (lf 8264925063722461151272) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810643) (lf 91269531746326) (lf 1810643) (lf 1810643)) (lf 3359031)) (node (node (lf 99516339626131) (lf 711654505045000216) (lf 99516339626131) (lf 99516339626131)) (node (lf 12684992669) (lf 1008901980485746734) (lf 12684992669) (lf 12684992669)) (node (lf 16443580645) (lf 134154915053656) (lf 16443580645) (lf 16443580645)) (lf 3391869)) (node (node (lf 1351843) (lf 1080973869248479256) (lf 1351843) (lf 1351843)) (node (lf 4899528713) (lf 78074452492296) (lf 4899528713) (lf 4899528713)) (node (lf 1957999) (lf 9002983986652628320312) (lf 1957999) (lf 1957999)) (lf 774708756574732316))) (node (node (node (lf 2617319431) (lf 900827140743299136) (lf 2617319431) (lf 2617319431)) (node (lf 1062944631225090188) (lf 774706002963824670) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 65426780905495) (lf 8560181039900245147660) (lf 65426780905495) (lf 65426780905495)) (lf 16107962560)) (node (node (lf 1171471) (lf 8264852992934283558928) (lf 1171471) (lf 1171471)) (node (lf 4362543159) (lf 963862685006004264) (lf 4362543159) (lf 4362543159)) (node (lf 761885) (lf 91270471270436) (lf 761885) (lf 761885)) (lf 3342661)) (node (node (lf 118208171532435) (lf 864777994168942616) (lf 118208171532435) (lf 118208171532435)) (node (lf 1441187619047702584) (lf 1080962874132234292) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6912794663) (lf 7969822192339821985828) (lf 6912794663) (lf 6912794663)) (lf 711647910458277904)) (node (node (lf 99517413499013) (lf 8264852999531353325596) (lf 99517413499013) (lf 99517413499013)) (node (lf 128107668906183) (lf 1114120) (lf 128107668906183) (lf 128107668906183)) (node (lf 1657386792662171752) (lf 8707908146763358076998) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 1008892084880957468))) (node (node (node (lf 13355901063) (lf 1008916278633300040) (lf 13355901063) (lf 13355901063)) (node (lf 855780147877691534) (lf 8264952079822667284510) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9076770979996205891734) (lf 101165002326036) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3244303)) (node (node (lf 10671480967) (lf 8264916043329066860560) (lf 10671480967) (lf 10671480967)) (node (lf 12886417576) (lf 1008900880973873196) (lf 12886417576) (lf 12886417576)) (node (lf 1585320401457348696) (lf 130853024677926) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3424599)) (node (node (lf 48932092846089) (lf 864785690750451736) (lf 48932092846089) (lf 48932092846089)) (node (lf 1728707) (lf 123151745384502) (lf 1728707) (lf 1728707)) (node (lf 108807456308923179341512744) (lf 107764488110136) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 85766403489816)) (node (node (lf 1035920284480454790) (lf 7895981168451274506268) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5167996941) (lf 101164197019656) (lf 5167996941) (lf 5167996941)) (lf 958549) (lf 86867056287774)))) (node (node (node (node (lf 1335431) (lf 1080958479508570156) (lf 1335431) (lf 1335431)) (node (lf 128105521160357) (lf 1080949679992520732) (lf 128105521160357) (lf 128105521160357)) (node (lf 7584096333) (lf 8707754990291166740488) (lf 7584096333) (lf 7584096333)) (lf 7986913385)) (node (node (lf 9597722763) (lf 810727101253746704) (lf 9597722763) (lf 9597722763)) (node (lf 134702591025331) (lf 1080950779504328734) (lf 134702591025331) (lf 134702591025331)) (node (lf 5973286937) (lf 7305793440084505690132) (lf 5973286937) (lf 5973286937)) (lf 3178789)) (node (node (lf 14161191059) (lf 864770298930003984) (lf 14161191059) (lf 14161191059)) (node (lf 532541) (lf 963865983540707374) (lf 532541) (lf 532541)) (node (lf 8929278100447367282850) (lf 118760409858116) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3342703)) (node (node (lf 1288081174635470870) (lf 117653515976728) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 13490512007) (lf 1008916274136842312) (lf 13490512007) (lf 13490512007)) (node (lf 7584194661) (lf 130857453863016) (lf 7584194661) (lf 7584194661)) (lf 5637693464))) (node (node (node (lf 4630814725) (lf 105557613084726) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 8855401011470265925660) (lf 1417261) (lf 1417261)) (node (lf 48933972254741) (lf 127552744914956) (lf 48933972254741) (lf 48933972254741)) (lf 208914994790460)) (node (node (lf 95117487743115) (lf 702640711807500304) (lf 95117487743115) (lf 95117487743115)) (node (lf 65424767508503) (lf 810740297540993064) (lf 65424767508503) (lf 65424767508503)) (node (lf 1728715) (lf 118757322850326) (lf 1728715) (lf 1728715)) (lf 3522875)) (node (node (lf 98966516703378) (lf 810733698323546136) (lf 98966516703378) (lf 98966516703378)) (node (lf 4362592287) (lf 98961684086836) (lf 4362592287) (lf 4362592287)) (node (lf 15906676933) (lf 134156257230956) (lf 15906676933) (lf 15906676933)) (lf 3506557)) (node (node (lf 1351717) (lf 131948912148504) (lf 1351717) (lf 1351717)) (node (lf 7047028805) (lf 7231790284410349322248) (lf 7047028805) (lf 7047028805)) (node (lf 13503521126143666995246) (lf 9003074058645175894072) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 85766403702812))) (node (node (node (lf 4764852231) (lf 105564055699520) (lf 4764852231) (lf 4764852231)) (node (lf 1433647) (lf 6641611579735509680158) (lf 1433647) (lf 1433647)) (node (lf 103367511432038389123694614) (lf 101164599672846) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3293443)) (node (node (lf 9961448974183116652550) (lf 756683905859649552) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 35737953542169) (lf 1080956277062533160) (lf 35737953542169) (lf 35737953542169)) (node (lf 794719) (lf 108862657576996) (lf 794719) (lf 794719)) (lf 3457357)) (node (node (lf 117658348609682) (lf 963857187447488536) (lf 117658348609682) (lf 117658348609682)) (node (lf 175926223028280) (lf 8855401024664405458996) (lf 175926223028280) (lf 175926223028280)) (node (lf 15638257831) (lf 8560172045895129923620) (lf 15638257831) (lf 15638257831)) (lf 79169333936144)) (node (node (lf 8412526037914533249156) (lf 7084306414808068325404) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 119310502109321) (lf 118756383326216) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175177961) (lf 9003056061838852423768) (lf 16175177961) (lf 16175177961)) (lf 774706001822973982))) (node (node (node (lf 40133852274697) (lf 13086916684) (lf 40133852274697) (lf 40133852274697)) (node (lf 1071961176664227982) (lf 86866519310366) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53332287348821) (lf 127553281785876) (lf 53332287348821) (lf 53332287348821)) (lf 3277079)) (node (node (lf 1187857) (lf 783705505100316688) (lf 1187857) (lf 1187857)) (node (lf 499755) (lf 864785692092792876) (lf 499755) (lf 499755)) (node (lf 843877) (lf 1622086) (lf 843877) (lf 843877)) (lf 3440987)) (node (node (lf 10330573028832560971784) (lf 1080958476085461016) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 97926681079912863791333380) (lf 131948912214070) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132506789388489) (lf 130854232637496) (lf 132506789388489) (lf 132506789388489)) (lf 92369915805720)) (node (node (lf 22542605918217) (lf 7084333436405832597532) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939107644646129676) (lf 127552476479496) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16443654372) (lf 1080950779504255006)))) (node (node (node (node (lf 1597579) (lf 107214061273134) (lf 1597579) (lf 1597579)) (node (lf 1044936279962468516) (lf 7896071240443822080028) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7583899665) (lf 8707836055084459556872) (lf 7583899665) (lf 7583899665)) (lf 7986815033)) (node (node (lf 13624270987) (lf 79169937670160) (lf 13624270987) (lf 13624270987)) (node (lf 101716973625493) (lf 8265105202209998159902) (lf 101716973625493) (lf 101716973625493)) (node (lf 15034163400) (lf 9076689878363098628116) (lf 15034163400) (lf 15034163400)) (lf 3162407)) (node (node (lf 945853788350218387) (lf 900799095949033488) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 4094009373) (lf 864786791067549742) (lf 4094009373) (lf 4094009373)) (node (lf 7047258149) (lf 118760544075846) (lf 7047258149) (lf 7047258149)) (lf 3375481)) (node (node (lf 122056462221454) (lf 105558217064472) (lf 122056462221454) (lf 122056462221454)) (node (lf 8486466154191170060422) (lf 117653516222540) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315497005) (lf 8560172056890246201400) (lf 7315497005) (lf 7315497005)) (lf 117660831105048))) (node (node (node (lf 13221568645) (lf 117653516083254) (lf 13221568645) (lf 13221568645)) (node (lf 11068532865973856059404) (lf 756691603917439006) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 102762974726248130400632852) (lf 101164465455116) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 210014640652350)) (node (node (lf 95118293082253) (lf 6346391609265000529936) (lf 95118293082253) (lf 95118293082253)) (node (lf 65424633159703) (lf 1008898681950617640) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510321741) (lf 135249997512726) (lf 6510321741) (lf 6510321741)) (lf 3440961)) (node (node (lf 17044108140563) (lf 85767007469592) (lf 17044108140563) (lf 17044108140563)) (node (lf 516151) (lf 864790090139303988) (lf 516151) (lf 516151)) (node (lf 15369543845) (lf 91270471270436) (lf 15369543845) (lf 15369543845)) (lf 3408255)) (node (node (lf 88253503491431971867082756) (lf 1008923970718318616) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57729259970569) (lf 82472499068936) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507192058031) (lf 9002902928456405270596) (lf 132507192058031) (lf 132507192058031)) (lf 900805692213452828))) (node (node (node (lf 9597689991) (lf 963875879145463872) (lf 9597689991) (lf 9597689991)) (node (lf 11142112669538808283150) (lf 783713202218582046) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 122610110881943) (lf 129751902421006) (lf 122610110881943) (lf 122610110881943)) (lf 3482023)) (node (node (lf 87420906365063) (lf 756683907872915472) (lf 87420906365063) (lf 87420906365063)) (node (lf 3825639449) (lf 8264925065921484406828) (lf 3825639449) (lf 3825639449)) (node (lf 778271) (lf 130852890460196) (lf 778271) (lf 778271)) (lf 3375445)) (node (node (lf 31337759301653) (lf 92362600939544) (lf 31337759301653) (lf 31337759301653)) (node (lf 106115624304824) (lf 963875879145439286) (lf 106115624304824) (lf 106115624304824)) (node (lf 16577781959) (lf 127554489745446) (lf 16577781959) (lf 16577781959)) (lf 900827137522073616)) (node (node (lf 88859811084653856798556166) (lf 8264898035527627112476) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 972888033719779464) (lf 6125057697579801018376) (lf 972888033719779464) (lf 972888033719779464)) (lf 16443662547) (lf 86865915330590))) (node (node (node (lf 110510650499207) (lf 117653516222499) (lf 110510650499207) (lf 110510650499207)) (node (lf 16308936883) (lf 1080950779504148510) (lf 16308936883) (lf 16308936883)) (node (lf 53332287348809) (lf 8707601874500905631764) (lf 53332287348809) (lf 53332287348809)) (lf 3375389)) (node (node (lf 1224988445433233416) (lf 810727103401459728) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1414164371881738282) (lf 900814488574951468) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1990885) (lf 1949806) (lf 1990885) (lf 1990885)) (lf 3375457)) (node (node (lf 1279072875734867988) (lf 1008901980485435416) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 125357748953282) (lf 900825483691229248) (lf 125357748953282) (lf 125357748953282)) (node (lf 1080992019110461640) (lf 129755526299716) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 98966985670680)) (node (node (lf 57727112241161) (lf 7084360458003596869660) (lf 57727112241161) (lf 57727112241161)) (node (lf 14966907023) (lf 7231952413996934955016) (lf 14966907023) (lf 14966907023)) (lf 16443539636) (lf 107213658685480))))) (node (node (node (node (node (lf 1106053) (lf 864785697394393132) (lf 1106053) (lf 1106053)) (node (lf 101716168335525) (lf 8855247889082935050268) (lf 101716168335525) (lf 101716168335525)) (node (lf 130855441318030) (lf 7969876220142187741192) (lf 130855441318030) (lf 130855441318030)) (lf 974903)) (node (node (lf 110512261177481) (lf 131948912214083) (lf 110512261177481) (lf 110512261177481)) (node (lf 64324987297813) (lf 900806791993557022) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510288981) (lf 127553281785876) (lf 6510288981) (lf 6510288981)) (lf 3522845)) (node (node (lf 9731948680) (lf 79169937915920) (lf 9731948680) (lf 9731948680)) (node (lf 1564843) (lf 1008900880974118956) (lf 1564843) (lf 1564843)) (node (lf 1892547) (lf 118759604551736) (lf 1892547) (lf 1892547)) (lf 3539297)) (node (node (lf 120956816359564) (lf 98961147199512) (lf 120956816359564) (lf 120956816359564)) (node (lf 12027736550504451858498) (lf 963875879145537600) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7449976939) (lf 134153707094086) (lf 7449976939) (lf 7449976939)) (lf 105557613084696))) (node (node (node (lf 2483101701) (lf 107214463926324) (lf 2483101701) (lf 2483101701)) (node (lf 3154485291) (lf 85767544733724) (lf 3154485291) (lf 3154485291)) (node (lf 12396716473472743178256) (lf 78074720927756) (lf 12396716473472743178256) (lf 12396716473472743178256)) (lf 7047159865)) (node (node (lf 42334217707533) (lf 5829873768000938803216) (lf 42334217707533) (lf 42334217707533)) (node (lf 9002857885867424759956) (lf 7084333443002902364200) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 680011) (lf 101165136543766) (lf 680011) (lf 680011)) (lf 3457327)) (node (node (lf 46731190509573) (lf 1008885487811330064) (lf 46731190509573) (lf 46731190509573)) (node (lf 12953559197) (lf 8265042160611307880494) (lf 12953559197) (lf 12953559197)) (node (lf 7852564517) (lf 135253218738246) (lf 7852564517) (lf 7852564517)) (lf 3187075)) (node (node (lf 319523) (lf 109956800512024) (lf 319523) (lf 319523)) (node (lf 40136939708425) (lf 1080987063388209236) (lf 40136939708425) (lf 40136939708425)) (node (lf 131957302050988) (lf 8560181064089500958776) (lf 131957302050988) (lf 131957302050988)) (lf 131948912074776))) (node (node (node (lf 13221666949) (lf 900825483422728227) (lf 13221666949) (lf 13221666949)) (node (lf 130303739076749) (lf 7084324430306089467934) (lf 130303739076749) (lf 130303739076749)) (node (lf 65426915254343) (lf 7969822179145682452492) (lf 65426915254343) (lf 65426915254343)) (lf 1966304)) (node (node (lf 774704907479523466) (lf 7379409277394614468624) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 31339772813337) (lf 8265042157312772997160) (lf 31339772813337) (lf 31339772813337)) (node (lf 6241820701) (lf 9076680872263355498518) (lf 6241820701) (lf 6241820701)) (lf 3195205)) (node (node (lf 30238650327059) (lf 783713199668314136) (lf 30238650327059) (lf 30238650327059)) (node (lf 12953575583) (lf 8855337974269622157364) (lf 12953575583) (lf 12953575583)) (node (lf 7449927751) (lf 118758262374436) (lf 7449927751) (lf 7449927751)) (lf 79169333690384)) (node (node (lf 95119098552453) (lf 7084261378811794538524) (lf 95119098552453) (lf 95119098552453)) (node (lf 119310502125765) (lf 9002686722688942260232) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129856946281) (lf 9003074065242245660740) (lf 62129856946281) (lf 62129856946281)) (lf 85767544659996))) (node (node (node (lf 11208351879) (lf 109964249694280) (lf 11208351879) (lf 11208351879)) (node (lf 105015105872015) (lf 7379508364282998194206) (lf 105015105872015) (lf 105015105872015)) (node (lf 9076798002144061571270) (lf 90169885884436) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3293449)) (node (node (lf 11745239183) (lf 7379472327789397770256) (lf 11745239183) (lf 11745239183)) (node (lf 106115288703145) (lf 900814488306368556) (lf 106115288703145) (lf 106115288703145)) (node (lf 14967038111) (lf 118758396592166) (lf 14967038111) (lf 14967038111)) (lf 3539285)) (node (node (lf 31337759285257) (lf 1008898681950502936) (lf 31337759285257) (lf 31337759285257)) (node (lf 1614019) (lf 1080973869248479286) (lf 1614019) (lf 1614019)) (node (lf 7584161865) (lf 8560118003799113007142) (lf 7584161865) (lf 7584161865)) (lf 1008885487811190800)) (node (node (lf 783718705347707014) (lf 7379472334386467536924) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1925323) (lf 7305658325498614562824) (lf 1925323) (lf 1925323)) (lf 1108019665060905138) (lf 86866519416862)))) (node (node (node (node (lf 1597573) (lf 94563637682220) (lf 1597573) (lf 1597573)) (node (lf 128105521160359) (lf 85767544553500) (lf 128105521160359) (lf 128105521160359)) (node (lf 6510190665) (lf 9076680864566774104072) (lf 6510190665) (lf 6510190665)) (lf 16577872102)) (node (node (lf 900812294115631238) (lf 756683904919994384) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 93091568025198314593222676) (lf 86867056361502) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5973385241) (lf 7305739396888977145876) (lf 5973385241) (lf 5973385241)) (lf 3473695)) (node (node (lf 5570224147) (lf 1080943082922754064) (lf 5570224147) (lf 5570224147)) (node (lf 4362575925) (lf 864786790262161454) (lf 4362575925) (lf 4362575925)) (node (lf 1925283) (lf 134152767569976) (lf 1925283) (lf 1925283)) (lf 3211625)) (node (node (lf 1302559) (lf 105557411676184) (lf 1302559) (lf 1302559)) (node (lf 12027736550504384708614) (lf 1008911876090396736) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943787) (lf 134154915053656) (lf 16040943787) (lf 16040943787)) (lf 5100560408))) (node (node (node (lf 4630618117) (lf 1008905279020490804) (lf 4630618117) (lf 4630618117)) (node (lf 11745452171) (lf 963856087936303132) (lf 11745452171) (lf 11745452171)) (node (lf 14430134419) (lf 107761535320076) (lf 14430134419) (lf 14430134419)) (lf 1693417238545760312)) (node (node (lf 42334217805837) (lf 702640710331105296) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339772796967) (lf 7084360464600666636328) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810635) (lf 7305658333195195957270) (lf 1810635) (lf 1810635)) (lf 3424567)) (node (node (lf 99516339626117) (lf 756690501989793816) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564735) (lf 8265105211006091182126) (lf 1564735) (lf 1564735)) (node (lf 15638241477) (lf 135254426697816) (lf 15638241477) (lf 15638241477)) (lf 3416479)) (node (node (lf 1368227) (lf 5637767192) (lf 1368227) (lf 1368227)) (node (lf 48933166964745) (lf 81372987424776) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584210991) (lf 9076770962947600744504) (lf 7584210991) (lf 7584210991)) (lf 783712101566103580))) (node (node (node (lf 4764803079) (lf 105564055633984) (lf 4764803079) (lf 4764803079)) (node (lf 1062952877763674252) (lf 7895981169550786134046) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 103367511432038939215151174) (lf 8707836057283482812428) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3187075)) (node (node (lf 25840603766799) (lf 8855148803294062952464) (lf 25840603766799) (lf 25840603766799)) (node (lf 31339772715033) (lf 1008898681950797864) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101304989) (lf 1343524) (lf 15101304989) (lf 15101304989)) (lf 3162439)) (node (node (lf 118208171532423) (lf 900806791724777496) (lf 118208171532423) (lf 118208171532423)) (node (lf 1441187619047702584) (lf 963869282075836468) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16040927463) (lf 8560118002699601379364) (lf 16040927463) (lf 16040927463)) (lf 878288798419763216)) (node (node (lf 125906229502117) (lf 8855148809891132719132) (lf 125906229502117) (lf 125906229502117)) (node (lf 119310502125705) (lf 101164197019656) (lf 119310502125705) (lf 119310502125705)) (node (lf 132507192107241) (lf 9003056051943247773766) (lf 132507192107241) (lf 132507192107241)) (lf 1080949679992627228))) (node (node (node (lf 13356032135) (lf 1080973869248479299) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176664260774) (lf 8855247890182446678046) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076798002144061472918) (lf 107762072190996) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3375377)) (node (node (lf 11745222791) (lf 8855211853688846254096) (lf 11745222791) (lf 11745222791)) (node (lf 105565532881064) (lf 1080958476085542956) (lf 105565532881064) (lf 105565532881064)) (node (lf 15101321433) (lf 134151559610406) (lf 15101321433) (lf 15101321433)) (lf 3490135)) (node (node (lf 10330573028832560988180) (lf 94563100622872) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1613893) (lf 131948912148534) (lf 1613893) (lf 1613893)) (node (lf 132506789404873) (lf 118759604551736) (lf 132506789404873) (lf 132506789404873)) (lf 89620801110040)) (node (node (lf 1035923583015338118) (lf 8264916049926136627228) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7315497029) (lf 107761266884616) (lf 7315497029) (lf 7315497029)) (lf 958517) (lf 963857187447791646)))) (node (node (node (node (lf 1597575) (lf 1080958476085649452) (lf 1597575) (lf 1597575)) (node (lf 128104447385737) (lf 7379562406379015110684) (lf 128104447385737) (lf 128104447385737)) (node (lf 6510190609) (lf 9002902895471056437256) (lf 6510190609) (lf 6510190609)) (lf 7986913369)) (node (node (lf 11476770955) (lf 79168461275152) (lf 11476770955) (lf 11476770955)) (node (lf 103916265447589) (lf 963857187447930910) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709622509769) (lf 9002893894868871446548) (lf 123709622509769) (lf 123709622509769)) (lf 3195173)) (node (node (lf 12013723795) (lf 8265006115321614434320) (lf 12013723795) (lf 12013723795)) (node (lf 4094074925) (lf 1008901980485500974) (lf 4094074925) (lf 4094074925)) (node (lf 1876069) (lf 127556503011396) (lf 1876069) (lf 1876069)) (lf 3457393)) (node (node (lf 1288081174635470862) (lf 123151745204248) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 127008023060679) (lf 963880277192114248) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584194637) (lf 134155988795496) (lf 7584194637) (lf 7584194637)) (lf 13086916632))) (node (node (node (lf 9463472261) (lf 109964249595958) (lf 9463472261) (lf 9463472261)) (node (lf 59926403915789) (lf 6420223629252828135454) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327135043605) (lf 129751768203276) (lf 64327135043605) (lf 64327135043605)) (lf 208914994659388)) (node (node (lf 95118293049483) (lf 702640712344371216) (lf 95118293049483) (lf 95118293049483)) (node (lf 30239992635415) (lf 7896017203845363302440) (lf 30239992635415) (lf 30239992635415)) (node (lf 122060556353738) (lf 129752439291926) (lf 122060556353738) (lf 122060556353738)) (lf 3350935)) (node (node (lf 98966046916740) (lf 85765531074584) (lf 98966046916740) (lf 98966046916740)) (node (lf 532543) (lf 1008905279020384308) (lf 532543) (lf 532543)) (node (lf 15906676901) (lf 135255768875116) (lf 15906676901) (lf 15906676901)) (lf 3539325)) (node (node (lf 29140078370853) (lf 117653516222488) (lf 29140078370853) (lf 29140078370853)) (node (lf 4899512329) (lf 7305577260705321746440) (lf 4899512329) (lf 4899512329)) (node (lf 16175194347) (lf 9076897063737167347768) (lf 16175194347) (lf 16175194347)) (lf 864780749122306076))) (node (node (node (lf 2617434119) (lf 105558753960000) (lf 2617434119) (lf 2617434119)) (node (lf 25841409253391) (lf 783713200205316126) (lf 25841409253391) (lf 25841409253391)) (node (lf 119311441748167) (lf 127552879132686) (lf 119311441748167) (lf 119311441748167)) (lf 3350935)) (node (node (lf 87420906365067) (lf 7084306408210998558736) (lf 87420906365067) (lf 87420906365067)) (node (lf 4362543157) (lf 8265105207707556298792) (lf 4362543157) (lf 4362543157)) (node (lf 6510338079) (lf 118758262374436) (lf 6510338079) (lf 6510338079)) (lf 3178833)) (node (node (lf 117657878806662) (lf 1008893184392282136) (lf 117657878806662) (lf 117657878806662)) (node (lf 175926223011896) (lf 8855446060660679245876) (lf 175926223011896) (lf 175926223011896)) (node (lf 16577847527) (lf 8560181053094384680996) (lf 16577847527) (lf 16577847527)) (lf 864780748316999696)) (node (node (lf 8412526040113556504708) (lf 756690504405811228) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128106595131529) (lf 127552476479496) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507124990184) (lf 9076843038133824847960) (lf 132507124990184) (lf 132507124990184)) (lf 783715955963707422))) (node (node (node (lf 40134926016521) (lf 117653516156995) (lf 40134926016521) (lf 40134926016521)) (node (lf 1466419) (lf 86867056181278) (lf 1466419) (lf 1466419)) (node (lf 48934106603593) (lf 129752305074196) (lf 48934106603593) (lf 48934106603593)) (lf 3408153)) (node (node (lf 1140973581) (lf 783705505637187600) (lf 1140973581) (lf 1140973581)) (node (lf 516147) (lf 7896071249239915102252) (lf 516147) (lf 516147)) (node (lf 106994141370981130044981282) (lf 1769560) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490139)) (node (node (lf 1286173) (lf 95661135872024) (lf 1286173) (lf 1286173)) (node (lf 97926681115941660810297348) (lf 1008923970718318646) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132506789388457) (lf 134152767569976) (lf 132506789388457) (lf 132506789388457)) (lf 107213658325016)) (node (node (lf 57727112241189) (lf 7379481341585722294300) (lf 57727112241189) (lf 57727112241189)) (node (lf 16040681671) (lf 129751499767816) (lf 16040681671) (lf 16040681671)) (lf 134706416615604) (lf 810740302842593320)))) (node (node (node (node (lf 1335443) (lf 1008913530592428078) (lf 1335443) (lf 1335443)) (node (lf 1044928033423917192) (lf 8265006121918684200988) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1513271053890715720) (lf 8707908112678497615880) (lf 1513271053890715720) (lf 1513271053890715720)) (lf 7986683961)) (node (node (lf 909820592747806859) (lf 79170474541072) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 134702591025317) (lf 8855401012569777553438) (lf 134702591025317) (lf 134702591025317)) (node (lf 778333) (lf 9002983966861419020308) (lf 778333) (lf 778333)) (lf 3326247)) (node (node (lf 1220629) (lf 8265042144118633463824) (lf 1220629) (lf 1220629)) (node (lf 499757) (lf 864786791604420654) (lf 499757) (lf 499757)) (node (lf 7852630117) (lf 127556637229126) (lf 7852630117) (lf 7852630117)) (lf 3408249)) (node (node (lf 122058542669974) (lf 105558753935384) (lf 122058542669974) (lf 122058542669974)) (node (lf 1646665) (lf 123151745450060) (lf 1646665) (lf 1646665)) (node (lf 132507057873069) (lf 8707746009480191049784) (lf 132507057873069) (lf 132507057873069)) (lf 123151745048600))) (node (node (node (lf 10000375941) (lf 117660831105078) (lf 10000375941) (lf 10000375941)) (node (lf 95119232770189) (lf 756691604454309918) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974708232082422267924) (lf 118756651761676) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 210014640521278)) (node (node (lf 95118293049477) (lf 6420178585559972954128) (lf 95118293049477) (lf 95118293049477)) (node (lf 93696104730989123407855654) (lf 864783492532666408) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 794717) (lf 7305739397988488773654) (lf 794717) (lf 794717)) (lf 3506497)) (node (node (lf 17044108140551) (lf 85767544340504) (lf 17044108140551) (lf 17044108140551)) (node (lf 4228243487) (lf 7896071253637961613364) (lf 4228243487) (lf 4228243487)) (node (lf 9003074085041038983332) (lf 6789149506826970382372) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3441023)) (node (node (lf 88255274378863047984037892) (lf 1080981565829988376) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047159881) (lf 6124994647185017716744) (lf 7047159881) (lf 7047159881)) (node (lf 16175194287) (lf 9076689904751377694788) (lf 16175194287) (lf 16175194287)) (lf 900827138327379996))) (node (node (node (lf 10134560903) (lf 1008911876090257472) (lf 10134560903) (lf 10134560903)) (node (lf 11142328850567594852390) (lf 7895990176750040891422) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 135804250415303) (lf 135249460641806) (lf 135804250415303) (lf 135804250415303)) (lf 3514795)) (node (node (lf 96216999387271) (lf 6420241635954756255760) (lf 96216999387271) (lf 96216999387271)) (node (lf 35737953443865) (lf 7379508371979579588652) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101321431) (lf 134151425392676) (lf 15101321431) (lf 15101321431)) (lf 3391829)) (node (node (lf 48929945346069) (lf 864783491727163416) (lf 48929945346069) (lf 48929945346069)) (node (lf 565315) (lf 1008911876090232886) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 134151559610406) (lf 16577781927) (lf 16577781927)) (lf 107212048007184)) (node (node (lf 88859811120682653817520134) (lf 8855193845887406506012) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1044945627757707400) (lf 6789140484234552836104) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16443662515) (lf 864780749256523806))) (node (node (node (lf 110512261111943) (lf 117653516222531) (lf 110512261111943) (lf 110512261111943)) (node (lf 16308920467) (lf 7379562407478526738462) (lf 16308920467) (lf 16308920467)) (node (lf 6510288983) (lf 101165002326036) (lf 6510288983) (lf 6510288983)) (lf 3391773)) (node (node (lf 79724190736521) (lf 8264952072126085890064) (lf 79724190736521) (lf 79724190736521)) (node (lf 1564861) (lf 900814489111822380) (lf 1564861) (lf 1564861)) (node (lf 1876163) (lf 1998964) (lf 1876163) (lf 1876163)) (lf 3408225)) (node (node (lf 1279072875734867980) (lf 1080959575597105176) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 109964384813188) (lf 900825484228100160) (lf 109964384813188) (lf 109964384813188)) (node (lf 1080992019110461608) (lf 130855037943876) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 10939187224)) (node (node (lf 31338833158153) (lf 7379508363183486566428) (lf 31338833158153) (lf 31338833158153)) (node (lf 16040648847) (lf 7305739390291907379208) (lf 16040648847) (lf 16040648847)) (lf 2023543) (lf 963862690173468712))))) (node (node (node (node (node (lf 1138821) (lf 864785690951942188) (lf 1138821) (lf 1138821)) (node (lf 92919941079177) (lf 864776894657511452) (lf 92919941079177) (lf 92919941079177)) (node (lf 130856783528078) (lf 8560172030501967134728) (lf 130856783528078) (lf 130856783528078)) (lf 7986667575)) (node (node (lf 756683911430455428) (lf 1008923970718318659) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 93091568025198314593337380) (lf 900806792530427934) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332287332377) (lf 129752305074196) (lf 53332287332377) (lf 53332287332377)) (lf 3359007)) (node (node (lf 9731932296) (lf 79170474786832) (lf 9731932296) (lf 9731932296)) (node (lf 1466539) (lf 1080958476085788716) (lf 1466539) (lf 1466539)) (node (lf 1892515) (lf 127555697705016) (lf 1892515) (lf 1892515)) (lf 3162467)) (node (node (lf 120958896808084) (lf 98961684070424) (lf 120958896808084) (lf 120958896808084)) (node (lf 12027664485213765386246) (lf 1008911876090331200) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040960235) (lf 127557845188696) (lf 16040960235) (lf 16040960235)) (lf 107215269134360))) (node (node (node (lf 4630585349) (lf 98966985932852) (lf 4630585349) (lf 4630585349)) (node (lf 11745468587) (lf 963856087936237596) (lf 11745468587) (lf 11745468587)) (node (lf 1728595) (lf 82472767504396) (lf 1728595) (lf 1728595)) (lf 1693418338862825560)) (node (node (lf 24740957888517) (lf 6198808649475800924176) (lf 24740957888517) (lf 24740957888517)) (node (lf 9002839869819446395028) (lf 7379481348182792060968) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1558297154291384394) (lf 118757322850326) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 3391797)) (node (node (lf 46732801187861) (lf 1080943082922999824) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685058221) (lf 963865983540887598) (lf 12685058221) (lf 12685058221)) (node (lf 6778560549) (lf 127557845188696) (lf 6778560549) (lf 6778560549)) (lf 3219847)) (node (node (lf 352291) (lf 963880277192015896) (lf 352291) (lf 352291)) (node (lf 5973286983) (lf 76974940848136) (lf 5973286983) (lf 5973286983)) (node (lf 130307833233580) (lf 9076689898154307928120) (lf 130307833233580) (lf 130307833233580)) (lf 711654507528044572))) (node (node (node (lf 13221798021) (lf 900825489529700416) (lf 13221798021) (lf 13221798021)) (node (lf 846771849111306380) (lf 7379472335485979164702) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48934106488855) (lf 8707691942095406694412) (lf 48934106488855) (lf 48934106488855)) (lf 1966272)) (node (node (lf 774704907278172292) (lf 711647911062257680) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3825655861) (lf 8855337967672552390696) (lf 3825655861) (lf 3825655861)) (node (lf 761933) (lf 8707908120375079010326) (lf 761933) (lf 761933)) (lf 3227973)) (node (node (lf 47832447049751) (lf 810734797835190296) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819226783) (lf 98961684267060) (lf 12819226783) (lf 12819226783)) (node (lf 7449927719) (lf 127554355527716) (lf 7449927719) (lf 7449927719)) (lf 702640711203520528)) (node (node (lf 125905692598437) (lf 7379409283991684235292) (lf 125905692598437) (lf 125905692598437)) (node (lf 128106595147973) (lf 90169080578056) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584211053) (lf 8560262136579375169606) (lf 7584211053) (lf 7584211053)) (lf 963856087936163868))) (node (node (node (lf 13355835527) (lf 963880277192015939) (lf 13355835527) (lf 13355835527)) (node (lf 131404458746023) (lf 810734799982854174) (lf 131404458746023) (lf 131404458746023)) (node (lf 8191327264458147414166) (lf 91269397528596) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3326217)) (node (node (lf 10671480971) (lf 774698305845559312) (lf 10671480971) (lf 10671480971)) (node (lf 12886417588) (lf 94563100704812) (lf 12886417588) (lf 12886417588)) (node (lf 1826975) (lf 127554489745446) (lf 1826975) (lf 1826975)) (lf 3359063)) (node (node (lf 48929945329673) (lf 783720896249823256) (lf 48929945329673) (lf 48929945329673)) (node (lf 1630403) (lf 5637767222) (lf 1630403) (lf 1630403)) (node (lf 7584161833) (lf 8560172046994641551398) (lf 7584161833) (lf 7584161833)) (lf 1080943082922860560)) (node (node (lf 1035923583082487970) (lf 774704902915325980) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 1663115) (lf 7969741112153366380552) (lf 1663115) (lf 1663115)) (lf 2007157) (lf 107212987531294)))) (node (node (node (node (lf 1138823) (lf 1008900885470511148) (lf 1138823) (lf 1138823)) (node (lf 128104447402121) (lf 963856087936057372) (lf 128104447402121) (lf 128104447402121)) (node (lf 7583932489) (lf 7969885227341442498568) (lf 7583932489) (lf 7583932489)) (lf 16577872086)) (node (node (lf 900812294115631236) (lf 774698303697911824) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 101716973740197) (lf 963857187447865374) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510288969) (lf 8707691946493453205524) (lf 6510288969) (lf 6510288969)) (lf 3490079)) (node (node (lf 10134659219) (lf 7379562399781945344016) (lf 10134659219) (lf 10134659219)) (node (lf 4362575917) (lf 95662612332590) (lf 4362575917) (lf 4362575917)) (node (lf 1990851) (lf 135252279214136) (lf 1990851) (lf 1990851)) (lf 3342697)) (node (node (lf 1288063580368977934) (lf 109955995058200) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 14430052551) (lf 8855401031261475225664) (lf 14430052551) (lf 14430052551)) (node (lf 1071986469458493610) (lf 135254426697816) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 13086851096))) (node (node (node (lf 2483200005) (lf 1080962877555081268) (lf 2483200005) (lf 2483200005)) (node (lf 15772016811) (lf 1008892084881096732) (lf 15772016811) (lf 15772016811)) (node (lf 16309182611) (lf 108861046964236) (lf 16309182611) (lf 16309182611)) (lf 7852630077)) (node (node (lf 81000834017446539126980612) (lf 7084252365015470014480) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31339772698647) (lf 7379508369780556333096) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827027) (lf 101165136543766) (lf 1827027) (lf 1827027)) (lf 3359035)) (node (node (lf 810733704834072708) (lf 774704900767711256) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362592311) (lf 864790088797044788) (lf 4362592311) (lf 4362592311)) (node (lf 15638241445) (lf 129757942218856) (lf 15638241445) (lf 15638241445)) (lf 3441021)) (node (node (lf 1400995) (lf 117653516156952) (lf 1400995) (lf 1400995)) (node (lf 57729259986953) (lf 81372987424776) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449960495) (lf 9003056044246666379320) (lf 7449960495) (lf 7449960495)) (lf 810737553593761820))) (node (node (node (lf 1543626759) (lf 105558217089088) (lf 1543626759) (lf 1543626759)) (node (lf 8707709974640019669132) (lf 8264916051025648255006) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 103366625961301253300994070) (lf 82472901722126) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3227907)) (node (node (lf 25840603750411) (lf 6346436645261274316816) (lf 25840603750411) (lf 25840603750411)) (node (lf 3825655849) (lf 963862685006069800) (lf 3825655849) (lf 3825655849)) (node (lf 15034196124) (lf 101166076067876) (lf 15034196124) (lf 15034196124)) (lf 3211591)) (node (node (lf 86871553228934) (lf 86866519113752) (lf 86871553228934) (lf 86871553228934)) (node (lf 1441187619047702584) (lf 1008905279020630068) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16577798375) (lf 9002839860469435924516) (lf 16577798375) (lf 16577798375)) (lf 756694357259911184)) (node (node (lf 6641602578041397330052) (lf 6346436651858344083484) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 128106595147913) (lf 107761266884616) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175194349) (lf 9076843028238220197958) (lf 16175194349) (lf 16175194349)) (lf 1080971123422527516))) (node (node (node (lf 1122313) (lf 10939433036) (lf 1122313) (lf 1122313)) (node (lf 1071952929991475342) (lf 864777994169139230) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9076798001593970114710) (lf 108861583835156) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3457297)) (node (node (lf 11745353871) (lf 783705503623921680) (lf 11745353871) (lf 11745353871)) (node (lf 516157) (lf 7379562415175108132908) (lf 516157) (lf 516157)) (node (lf 15101305049) (lf 1507384) (lf 15101305049) (lf 15101305049)) (lf 3359067)) (node (node (lf 84628054252196339615170568) (lf 94563637493784) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 46734412161093) (lf 117653516222518) (lf 46734412161093) (lf 46734412161093)) (node (lf 132506789404841) (lf 127555697705016) (lf 132506789404841) (lf 132506789404841)) (lf 86865915133976)) (node (node (lf 1384489) (lf 8855211860285916020764) (lf 1384489) (lf 1384489)) (node (lf 5167947789) (lf 108860778528776) (lf 5167947789) (lf 5167947789)) (lf 7852433461) (lf 963877533244899358)))) (node (node (node (node (lf 1204363) (lf 864786796906020910) (lf 1204363) (lf 1204363)) (node (lf 128105521160329) (lf 864776895462899740) (lf 128105521160329) (lf 128105521160329)) (node (lf 7583932433) (lf 9076689871766028861448) (lf 7583932433) (lf 7583932433)) (lf 7986913337)) (node (node (lf 13624254603) (lf 864770297587499024) (lf 13624254603) (lf 13624254603)) (node (lf 103916265447573) (lf 1008893184392724510) (lf 103916265447573) (lf 103916265447573)) (node (lf 15034163414) (lf 9076680871163843870740) (lf 15034163414) (lf 15034163414)) (lf 3309861)) (node (node (lf 14161207443) (lf 8855301925681393827856) (lf 14161207443) (lf 14161207443)) (node (lf 4094074909) (lf 1080959575597170734) (lf 4094074909) (lf 4094074909)) (node (lf 7315726437) (lf 129755526299716) (lf 7315726437) (lf 7315726437)) (lf 3482023)) (node (node (lf 105014031999119) (lf 131948911968280) (lf 105014031999119) (lf 105014031999119)) (node (lf 15503909063) (lf 1008916274136907848) (lf 15503909063) (lf 15503909063)) (node (lf 7584194605) (lf 134156257230956) (lf 7584194605) (lf 7584194605)) (lf 117658683621400))) (node (node (node (lf 10000343173) (lf 10939433014) (lf 10000343173) (lf 10000343173)) (node (lf 11068316684945203691532) (lf 756691602441043998) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 102762974726248130400632900) (lf 134149814779916) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 208914457788476)) (node (node (lf 86321394720901) (lf 8264843985735028801552) (lf 86321394720901) (lf 86321394720901)) (node (lf 65424633258023) (lf 864783491727278120) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810525) (lf 130851950936086) (lf 1810525) (lf 1810525)) (lf 3375425)) (node (node (lf 98966516703364) (lf 864776894657298456) (lf 98966516703364) (lf 98966516703364)) (node (lf 4228309039) (lf 7379562419573154644020) (lf 4228309039) (lf 4228309039)) (node (lf 16443547845) (lf 134156391448686) (lf 16443547845) (lf 16443547845)) (lf 3359103)) (node (node (lf 29140078338053) (lf 123151745450008) (lf 29140078338053) (lf 29140078338053)) (node (lf 57730333745221) (lf 8559955857719852957704) (lf 57730333745221) (lf 57730333745221)) (node (lf 132507192090799) (lf 8560181070686570725444) (lf 132507192090799) (lf 132507192090799)) (lf 864776894858919964))) (node (node (node (lf 4764917767) (lf 107215269298240) (lf 4764917767) (lf 4764917767)) (node (lf 61026049810471) (lf 7379481342685233922078) (lf 61026049810471) (lf 61026049810471)) (node (lf 119311441748119) (lf 107761669537806) (lf 119311441748119) (lf 119311441748119)) (lf 3416479)) (node (node (lf 96216999387275) (lf 7379454313390888255504) (lf 96216999387275) (lf 96216999387275)) (node (lf 31339638497305) (lf 8855446054063609479208) (lf 31339638497305) (lf 31339638497305)) (node (lf 778327) (lf 127554355527716) (lf 778327) (lf 778327)) (lf 3211601)) (node (node (lf 117658348609670) (lf 1080950779503951896) (lf 117658348609670) (lf 117658348609670)) (node (lf 12953575609) (lf 900825483422728246) (lf 12953575609) (lf 12953575609)) (node (lf 16040911047) (lf 8560262117887677497380) (lf 16040911047) (lf 16040911047)) (lf 864770297789153296)) (node (node (lf 1368103) (lf 756690504942682140) (lf 1368103) (lf 1368103)) (node (lf 128107668906121) (lf 129751499767816) (lf 128107668906121) (lf 128107668906121)) (node (lf 7986913395) (lf 9076897081329353392216) (lf 7986913395) (lf 7986913395)) (lf 878297595452440606))) (node (node (node (lf 79791760605864921497911300) (lf 123151745384515) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3691421747) (lf 963857187447685150) (lf 3691421747) (lf 3691421747)) (node (lf 5973401685) (lf 130851816718356) (lf 5973401685) (lf 5973401685)) (lf 3424537)) (node (node (lf 1140973577) (lf 7379508356586416799760) (lf 1140973577) (lf 1140973577)) (node (lf 516139) (lf 8265006130714777223212) (lf 516139) (lf 516139)) (node (lf 1892581) (lf 1900648) (lf 1892581) (lf 1892581)) (lf 3539291)) (node (node (lf 1279055281468375052) (lf 864786790262095896) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 97926681115943859833552900) (lf 1080981565829988406) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 128108474212521) (lf 135252279214136) (lf 128108474212521) (lf 128108474212521)) (lf 95660598911000)) (node (node (lf 31338833174537) (lf 8264925057125391384604) (lf 31338833174537) (lf 31338833174537)) (node (lf 13624729743) (lf 130851011411976) (lf 13624729743) (lf 13624729743)) (lf 16443654324) (lf 92369915920424)))) (node (node (node (node (lf 1597587) (lf 98966985687092) (lf 1597587) (lf 1597587)) (node (lf 1044936279962468488) (lf 900805692481929244) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1513262256455483408) (lf 9003056017858387312648) (lf 1513262256455483408) (lf 1513262256455483408)) (lf 7852597337)) (node (node (lf 1155085) (lf 963849490866044944) (lf 1155085) (lf 1155085)) (node (lf 134702591025301) (lf 774711499985092648) (lf 134702591025301) (lf 134702591025301)) (node (lf 761939) (lf 8707908119275567382548) (lf 761939) (lf 761939)) (lf 3391789)) (node (node (lf 29139004497941) (lf 79170474967056) (lf 29139004497941) (lf 29139004497941)) (node (lf 499741) (lf 8265006131814288850990) (lf 499741) (lf 499741)) (node (lf 7315693637) (lf 129755660517446) (lf 7315693637) (lf 7315693637)) (lf 3424633)) (node (node (lf 122058542669966) (lf 963875879145439256) (lf 122058542669966) (lf 122058542669966)) (node (lf 4899528773) (lf 131948912214092) (lf 4899528773) (lf 4899528773)) (node (lf 132507057823917) (lf 8781532985775163473976) (lf 132507057823917) (lf 132507057823917)) (lf 123156241842200))) (node (node (node (lf 11074117765) (lf 123151745310774) (lf 11074117765) (lf 11074117765)) (node (lf 130303739125925) (lf 7895963155152276619294) (lf 130303739125925) (lf 130303739125925)) (node (lf 102762974726246480931749908) (lf 129751768203276) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 210014103650366)) (node (node (lf 6346382602072256233604) (lf 6641539514444890226704) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 93696104730989123407855638) (lf 864783493069537320) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321693) (lf 7969822184643240591382) (lf 6510321693) (lf 6510321693)) (lf 3522881)) (node (node (lf 30238650343447) (lf 1008892084880637976) (lf 30238650343447) (lf 30238650343447)) (node (lf 516143) (lf 900818886621462580) (lf 516143) (lf 516143)) (node (lf 7047274567) (lf 7969741127546529169444) (lf 7047274567) (lf 7047274567)) (lf 3473791)) (node (node (lf 88255274414891845003001860) (lf 6346391615862070296604) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973286921) (lf 82472499068936) (lf 5973286921) (lf 5973286921)) (node (lf 16040911023) (lf 8560262135479863541828) (lf 16040911023) (lf 16040911023)) (lf 85767007789084))) (node (node (node (lf 11208302727) (lf 109956263641155) (lf 11208302727) (lf 11208302727)) (node (lf 11142328850567594852366) (lf 8264925058224903012382) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119311441649815) (lf 7231952417295469838350) (lf 119311441649815) (lf 119311441649815)) (lf 3547567)) (node (node (lf 9731956871) (lf 6641602564839673528336) (lf 9731956871) (lf 9731956871)) (node (lf 4362543145) (lf 810742496027377708) (lf 4362543145) (lf 4362543145)) (node (lf 1843423) (lf 1359910) (lf 1843423) (lf 1843423)) (lf 3424597)) (node (node (lf 31337759301641) (lf 900812289282998296) (lf 31337759301641) (lf 31337759301641)) (node (lf 581699) (lf 109956263641142) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 135251071254566) (lf 15503777959) (lf 15503777959)) (lf 79170474893328)) (node (node (lf 96218610196615) (lf 6420241642551826022428) (lf 96218610196615) (lf 96218610196615)) (node (lf 1044953874296258696) (lf 7969732104954111623176) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 16577880275) (lf 864777994370547742))) (node (node (node (lf 92918464454789) (lf 117660831105108) (lf 92918464454789) (lf 92918464454789)) (node (lf 1089970077883973778) (lf 864777995511398430) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 5973401673) (lf 107762072190996) (lf 5973401673) (lf 5973401673)) (lf 3440925)) (node (node (lf 79724123619464) (lf 8855247882485865283600) (lf 79724123619464) (lf 79724123619464)) (node (lf 1548467) (lf 94563637755948) (lf 1548467) (lf 1548467)) (node (lf 1876131) (lf 2015350) (lf 1876131) (lf 1876131)) (lf 3440993)) (node (node (lf 10478164998020038557708) (lf 98959670804504) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1026930679425286276) (lf 7896107289032050409536) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1049465172316979368) (lf 134153572876356) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 4496736280)) (node (node (lf 57728185999397) (lf 810733699934355484) (lf 57728185999397) (lf 57728185999397)) (node (lf 16040845455) (lf 7969822176946659196936) (lf 16040845455) (lf 16040845455)) (lf 974963) (lf 1008913530189774888))))))
set_option maxRecDepth 524288 in
private def p24041 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdca797c03b07a63bfa796c5871bb5193629f864c9e5712cc2374f29835a15740f34e5f835a397a36ec72d0db910ce1ae851908653c9e08984b483b7069412c81da86eb0d741ba41dd834a0772792c0691d8d3c8e2988e4c9def14fc1c4470b889a1bae25386eb0e421bca333c6670e1615aa389c06b1ded1ad61fd84b488130d9c03584630735101620284b108111a7601b808a8b6716cc34e86b50e251abe39c86af05f53c3e2a88f0e9e430c9c15444f389e60e221c3c35f070d3c7e01b808882af06b40ab4f1d806e021a1c0c36507013c4625984b108c91b16362872700b23c421bfc36500820dfa78dc2971e330a441844f179d7e3b2277bc55106ce0f2c77b4f0f8a5a3c3a737c3670a9e0f2c7374f15835a07aa1e3c551078e3c4e296857e9e231b3c3104f0f878e15ea786c46d0b413c2e07281049e1308bc1844f0787fa0412753cea70d8939c62a98e709e0b392c3674f038aaa388c22dc5090b81115e22d8457096911b628485f288d711ac257846c886710cc1ba4f0189360e3c24b46658df2199277fc05d01153bf62ad806107353bee01a80fd0c213be6295857e8cd71c643354ef788be0e6a77ac009000a053a388c00502a119ce38886729de7085c155c3d701190a9e15582ff054d3bc626983410c7a3bbe6f481929ddb138c1c784649c931374278415780da39220a9c1570022054a66bceed1dde335c0fe8d069ddf08041018cce9ddb2f545e681ff178d3bae5d68bd9050a2f1a774c1ab007e073a2fdc2e305be26022fbc5f718e234140ad8ca68bef17dc635816318c117de0b4815d194916a62fd84fb0bed16962d484f90b493b9e26380a51cfa166c772c23b1dc71cc4350c7170d413b862048401013603c276fc53b03a93b7604980be9db70bf476cc4e1033d3b5e07380209dab0aa417341ed868e07b2769c10f02a13b4627b8ecf89f21702387c0a514511c2e35a870e8c9b19343854ecd8bb2388a765c10f02693b2604980f08c23024c06145f98bb217e2307c60f0a061842704ce090969399e1b28e669d8f06b42ae81ec9d8b0d0c7294ec189523b02761c4df09e23b06256840087070d941c14ebf89ce067275ec4cd1d091ace3a182fb0d821aca356c7210d593aee1b2853707053ae6124825104520302728c3471ca13ade27084f09d6b024c0604dd7835e08a40104db586860d6a366c0df0209193632686cd0711189600985128c43152c1c4c35f07110dee1b2837a8c3f1894310861f1b5918966da86251bad3ace1b2803b07053ac630b86151b513abe02281309d5b137c2014eab80b63a02754c5ed0bd623ea753c7270cc53a9639286d48e6f1cdc39c86da9d47089c1354ea18bda17ac5594e9f886e3a7639786df8e421b7a74dc36507a600ec1c045df8a26177c25a4e998a9a15f22eec5dd0be53a5e16882e116ad38f60d18e3d03811cae198834c8caf1cac32b86fd09d53a56303871f8e5e18a432cc6590e3d3a4e25e86309d230d741b9438586be0e12392c7250d993a3e6668cf703ea337a0dec1a303793a3602e80889d1711bc24c4e89863218ca743c35d0a320ecc1b94e8589be13c2741c5db09693a06113809901e103260878130818b031400380c89cff0ce409f81929cdb0cc47364e7d863a166c31b41918e021c0c35e413789b205040c8813388a23904345408f8266002409b408d811e00140464e7b80ba023273cc04506f939de31f8e759bce1bea33bc7210ced39ce296837a9ce306b410681ea9cdf11741cd4e6d86260d42735c045026939a608781549ccf14cc1c14e65844e091a721c53b008e0dfa364c6f90d911a5639386948d33044418446558caa1a62343ce430d0d398e0e280209cab39543434e618b5609c272fc55d03d539760d681ec822b04540a74e5b821e053a72cc4cd1bb9395e07782709cab1ce437d4e53844e09c2728c4e701de067a727c1ad0abe07b2338c7110ce139362ec85f29c971c9c3624e498abe07aa723c67d0df91a7e396869e9c8b37bc37e46e78dce390e39c87288ddb1c0c3764e418cb21baa71fc325031138f636486f90d2d38ee1918e169c731b14393870c9c6f0cd419f8b189c6b17b418c86349c67089c1364e318a9e15ea69cc6051a7138be29585f50a0615ea716c4f70c19160e2c1861f0c4234122c1cd070c46349a2c0c58109ee160a715cd0d1a5618946984e2984ea0a1a713c3550e65389604f85911c2d388e2aa860c9c4301c45e54715868229c232dc65b0e29380618d8e009c3f379c3944e1d9bde384a70dc32306b5384e18b8e129c3306bc0d883089c2f089c1264e158c2a184c69346618cc21aac15f4e13899617b431a4e118d7219f6396867c9c1f37ec1a64e0d85ce33ba705c1c3064e091a704c11703391a9e39686a69c0f0da41b584b49c0b10a42284e038b2e08ea700c4cb0b2e18da6ffc227064e0c226fec4cb02f537ee6f786b89bf306240c28329026937de26586348d371c9434d4df58e861afe1a6865f8cbe1afa383c64d0e0e13d2352c7170d4937ce1a186468d471ce43514df1821e00826f7c72d0e5537b635b8deb8e721a1a6f4c7410d1f1c0c3474de78e721cda6f2c09f0499378e172832106b5378619382489bbf1cdc39c86b69bbb0cac0c4468386620c441a880a10d7a19760be83558cba1a0a1a9c35505de0d4a6edc3e50801) (q (ReplayFast.packedGroup 6 0x415e03281e4a0ab055c2025033a0661cba829c5ad20a30d0426d863ea09f0f9c04e504d8a6a07422e5c4cb0b2e172c31b4fef823a3fba22dc50308b5412e26386368d67181413b86b30c7941260ef82e8a08f12144d250458e3e37da821c6291f9218f2730c0cb1cc1410681c8e2702fd40fe39e872f1f82127431b465b8b5a18ea143c277058e0a1a2e5c2250e521cc435186a10cb6097411c81f50b953a262f68e88a07b1234314503b844a08ea81cc59b098e18e273ec4c71cf940de17a8288a06b16f4072840688a310a423b8450a0671b7c21d502187ce4082818c59f0b3a144a802c4d7200940be19a863ca05b1cd47e7502b8dda1142814c1c304f20a82813c4d31f811cde21484770c0610ec39b863ca04702e481150258b5a18fa811c0b30041408606c809ca03f070c10c501d8d621cca80dce0f0c69406613b85f11ff5405e26d8fc09f77130c3148fbb0c6940561a690139bf618da808c5670c55403e13b8ffaa01b075c15e4ffb86323fea805c55903cd40262668186a0070cac80150078cbe1c8a802c6030c79400e2668fb2a00312145104fff8e5238d27fec53503a53fee14486a91ff31cbc31a4ff7863e132c2c886369feb070c1514ff38bde18a27f8c3970a253fbe2f382a49fdb076415e4feb89563a127f4c065004132b627d8cac9fcf17ac2f68b409fcb37dc2f589a49d273f042f5873b1bde3a4a7f1c2d10c0a3f042f5848d1f953ee61088fb89fc3130c71a4fbf868e3efa7efc3410c7a37a40ca4fdd823e05ea7edc14116ed3f6639d8def1c693f5e1548fd5860e09227e9c35b060a09227e8c4c30bd618d27e7c5eb1bed3f3670f86349f9718a47e4c6590e793f1e36f84369f8b13347aa4fc38c1218f27e0c33b0c0a18f27dfc0e11db13ef62a981e69f7719643974fb98072022a376c6ed0e813ede3978fb58cb218b27d9c0bb03113ec633e86749f5f091c7d6c22b0b4132b628485a0839f010c0e74be5899a38fa5dec4cd03110156656805500b2015c5de4055995a2f9402a8bc2995b0124025804d19593eae297803903a13d261e78f489be3018c6f8443f8dde1b6c21f4fa9821e11a2134c06504d13e9e272819c8d8b105c3624fa5807e041a1bac43506e93dae0328f6a9f4700fc0e846c58d8a3a427d0c4e5033d3e7e0348f149f3b01041be4f9b878a0df229dc53b008e0e0a29fc53f075e009428d86669f3308c4184458d8b1a08c27cbc10f053604d2333c66700ed116622c845509693e5611e83088d6b0fdc35a4f938a5615ea7c8c5271d2138e62938e389f1f157c0f44f8d80be022a7c5c32903053e261eb8039042a3bfa7c3c6df0de11c367b6870c9f0b12a42344f83864e385a7c0c52f079e15442bf4f7f8a5e0742365c3431bc519563658655037d1c9e2a687269efb00e41254f7b8a76074a7bcc32306b63dde182824c9eeb1acc31d4f738a7607427b8c05d010d3dbe27184649edb1a540df426984d23b4e2ac8e5c84a3043c1288ed29ed709a438c45198a32193a04ac2410b160252279c02d07de13ca7b4c4eb0ca21bf2279c4210dae1b54725872509e53d9e25784b3080d3d9628085a09ec7163404ac09504613d8632783ef1ebd1c5e1a287169ebf1b1c2104f5d8a5215f244fc49108fa227a7adc7250c4138ae01a81028c9f00b471543758a460dd21c5c1430715034e32780d29eb316f42024f578a9e15fa7aac325030d3d4e04b80c09ea309e408d47278ba215ea335c7271a85193e335864e9e9f12c427846c78db21b1a7a6c4e103353d2e01d837c9e9301843814f4789ce066a71cc3ef1d2113ce2798e909aab01740aa4d538012055228cce390a3135466a98d55076635427a2c52d07013cce23e8491134d3b9e1f384068a3314642b54eb18aae0e6a743cea5084538ae1f78e869aa70ea41cf8d529c0714cc1c04d4796ca26ac1628b449a7712bc25984028e7302c4010472d899a0612393cd4703f234ea390ce8509be3cea38cc55903d119c633880028e2f139c0cf47098abe0e6a381c55107351c0674284df1e651be62ae860c86e70d741b946f7863a3b9a37ac31d1c05160e2c18e2a8d83184c75841c1834607020ddc1a3037506fe0d181be86e30d741b8437786ba0dda1c5c35f07150e361af838c88670edc21946918d821a42342c6c10d091ac638186b08de71c0c38046e38e061b8a33cc7030cf1194e37c86528da71c5c369466f8e2e19ba354c7210d511946396865085f71cb417d46ef8e721bba355c7390d551b6638c86d88cd31c9c33444f58e1213d2253c6f7094d1bc637984a68ddf1bbc25346b18dea129a328c6f1094d0bee35882fa80071944001464f8c9e000a329c65300053d0e2668eb683db06b40f64edf83563b7a310c0590c4139e61b28e789e830d0c70d4e7386ca39ca118c1af046107a60d681e883cf06b40f341d5835607520e9c1ab03a507460d581d083cb06b40f2437d86ca0df21cdc367073509fe0d8827e88630dac21841cf8356073a6fbc31f1bed3cfe0348e5e8813156c2044e7180d239c2727c06d1c9d390e1b28e429e7b1814456425181aa0082125c24b0602094279dc4ad080d3ce62de85d4886700c42194f3781ca040a77ec3cd06ce117477e4ed586060bf476a4f3589523cce256840286ff14cc1bf4f31841607ae02f81ad0ab207aa1b9c02d014a) (ReplayFast.packedGroup 6 0x3b1e110821b00be3b1a769c05f1da5464601b82a6a31f0d24324518d8b5a43fc6f4cde920a1462e3478741202d462677a8f70a30f089c72b50978b3e425a72bc3471cad461605e8246a3070bac6774e0588f238128c0c49319e945fe26d8e7ea2fb131c1f88636a2f73ca48058e4f03ca415c0348f2aa2f300140f251779a76119a8bac32f05920d3a8b9c6050c7545c609f8ca2a2df0c1c154516d862618d28b5ca4f21fe2b6a72bc5bd1cad45a676b819e8cb7181432d425784ae18ea86dc32721b60a828b3c1c3049508be117858ea2cb446c2335163871e0f6a0c7c0cd031d458689890a8a2bf028461450cb823a05ec0bb84c501422c121a5c34b21960c444f6515d862242a28adcaab019a29028acc38f0809454e8a98aea95af06c488e4acd95ae412c56650c7866a431a730d0511cc242628abce27214945566f7867d0996429431b809f0b223e0a351c5e70c6a37dc24e8fc11421063e6f586a3031e1aba8a9d017149d43fe26d90fea18f1ca439a90c70d7d4446189911106a14546527906f1395453e56d906f13ed45168a28aea9daf03ac76b42f9899618da12bc2f904ae0af28a6c03f0c2137fe13c8dfea297132c18f914902f53eee2f5848d1f75314e629905719c145267138df68d031a8434051479c32144a8a2d06f1421450e50890a916d545060e58eb4a27f3b240028610a27b02f4010513b8be60a8a127c3270b3e073412751398be60a9289bc12b025a008289ac5f3054d44ce17082cb132944c67088350a25f0cc41998a5ea25b41fc0ce512b8b0e0922894c3cd0805449e1838301054544960ce8e0902a9448e13d85e4a2430a8c152911f8086074233cc6790d79163e1f2858ea23b09e401042b5864e37fc70c827b0a25063e12d82b5031d2e3683786850e6a3f3c5c650c380be430a81ec5eb2079446e2598400a23309b48878270a22f01041f05115830e44340c45113807e3dfa888c6b91bde42b272fc0651cbd443e0328f14a21b00f4061510b8312061c01e8610a213076466f5107985203d462851059d023b24705510384f60c22880c36506ce0f6287fc0cd032943f686d82a8a1f70c2470c822b0a2510861b48420a1cf0c9c87350f9959a42a44ed50f7839a092a87ac6711cfd43ce00b8154a1e30764877cbcb19be43b602f81e4a1d70be412e50e9813208c2873c24921cb0a3c18450d98b364362871c33303290bde1898e7d0dee1cd417b865f06a1438619381c321620aa2825c595209541be265906ea1bf38042658e2720dd437616e8352a1b70c1c12750d9814a08ea6b1c1d91ac5435e2da85b90a2543561948186a19f070c11050a189c6101a84bc327039a1b1611382488b770e3c23545b78b6e16ec289464d88361b122a0c39f0c9912862a0909684e712841394e9389a63a4a28cc3b30a31409619f90249feb14948504fdd862e3f7271cc3271fe914fe100853e805700ac71c4f33891e3cca841c31b210542ae26d90ce9f870cec7e150a5863e42aa7c8c0331f210dd60188374a0730c7481c4fb386563eca6d5c3451db1187e30f86130c3618646d541d58a6a07527d5c53721493dce0238f728e1308547d5406d80da1c2276fc0471dbd11a61a08deb1bce136c86781930bfa04e423450838992420a869c4c9069e3844841437f9c860dfc12350d18e6a197c73650cf868218f27f7c31f099619f46f7817b1fde37da866c4c302420c7c0bd4fc389ae3f0a82fc4d7066a180c82f90bca1970c3c1a550c9898a41ba863c4db1bd6379c0c982b30c7942a626490a8a18b134c27550c380b609ba860d0bf0a2609ec6ff50bf83c216ec71950bd85c20d4a099c133032542ee18290b985fa0922094c091005204a285bc4d90282064a38ac33b0e2942d627390b381c6067a73ac4eb1cea18f2858c30705fe070c1244fe984da09c40498fe8a15f0c9c7ea82a2a15b0c4c7e850ab899605f2853d0a7080d42a6051817ca14f3b24033840083ab00fc12281d483db07b40ce50a5808a0e0a734c05d1cd1428e22e860e9e1b14c478650a1850a06fa32ac52700660dd41428654a13f00cc29381bc8c4b005431245cd8b9a170284ed09d11260484455509d824e048c444509b80820e0a47cc03f11f102be29480ae91f314d412281d091bf237c05688f8a133136c0ca50978a2e07ec2b54f8f89960c7c31b46719bda0d3a334c06d1f1d13ce26d90171bd239fa094c671025110861b3840080030fbc00040af8ba615f2016c8a711b202b44674001873e00b421084f30dae000433480ae9fbf136c7ef420d8aa608342be50958a660dea849c5090b4d14fe026853ea123072c123508f8a02169a846cf5f1d213a9e7488ea700ed422e26a9072a113154c0f450878af20f72842c333069d420e056817ca1030e3c0778f58a0ff052c0a68020a0fb134c25f8650a0f7126c2355079845a09c283bc4d3204e39d42755075872a0f62258c4b3096211a2839c1951cab395427550719bce37ac1a09051032a16ac065840a9e57138c795840a9de317f409c8ef0a0df0c6c050817ca0db13dc280906b8b4e1752834c09f0196040a833c07902090fa6033846e84e712941f4843884df09cc182826ea0cb03942de8270a0c714bc0ea4ff38c7a3f2416a8ff2a0c318145ab505f9bbe18f282ec5ab03ae0d0c136505b844a1bda82cc42d0235))) (q (ReplayFast.packedGroup 6 0xd2c35c867d1e522c12340c0af0622453c33e86b906970cd41a8427580c6053a12bc3371bce1aac12b86ae846f016c043418f815e063c5c68af6831f0c841a59195031e0cfc3408225046e09d4112831b0d5e19ec837423781420c6c05782a3054a06cc11b90ca8d0302bc6ad434b815e453c34287351f9e2caa0c7c0af0bce063c3408a1d13ee0cc449f8a2f05c212341a586bb0cb218a43028a10a2a737ec1a851519d92001476e46818bce063c057868115ee2b6c188833106a245266fd8df6a28b0fb47c84f99867e16b412f4be9868a067a5f1c12120591a8e18e90391dc643620c7c321232a063a340d14920dd063e5f485e7015e0cfc8a28d5b031e2f8c4e5418f863a08940c790ff0e521a3c3a086a2846f1a0411b4d5ba2d61a3c3a0915297d3179c0578be883ff07fc6ad4be993ee45248a74be3a292454204dc09b07ca3e625edcbe317b607fc5f44c53a346341c62981fb179945168a28a790cf60cfc8a1cdeb21fd44668d18bcd19c207ec683510592f62cac2468172a1df128c36e843aa01738441a74fe99f6205ca794c4c51e513dd676480051d693d6e26283111e5304840bd4f17819a46ca2dfc5bf1e2a09aa777cde7202d3a5630286288cb70cdc32d462197961884038897a9bff0e0c29d8041048d37f619381cb233937a600781e483af153c7ba860c815f02bc0eb8343231e2d741a38a8309e626826c5c0b50139315e18f90a8975716f41374acd9dae3d1a337c31f1bf9093e1c8840483af1924057835703ad079e58a8a5f09e625ea0ebc645015e093c7278345060a0c9c07981e7038609242e985cf0442075c20241e7815e093c1a290ed03cd093e0578305064e191412781c30492174c10d424f8c8a02bc1a2832d06062eac58a8a79019a43fc344868d0cfa19bc6c591a115760c14079899500e203ec04f824f07062dac1f78bed18ae016c5664d8b94220c7c8a14bab815e0d145d54c5da062163e2c7851297572eac8ad82cf19dd2eae8da91b3234d075e02d9104815f075c8c78de9015e16ac5418bab16b902be0eb918f15062d7419d80af044e09c4065918b213104ce21481329757078c09f89a083c70d0426d8eef20a1075e0f181d71b1606b40578227064e2b5462e85050ab237fc7f482470536060a0f1cde903ae0b946c580af044e03cc62e855903c63b1456680cb148238845d5895498bb02bc0eb82e5044e317488c4de99ca202ba566c32715362b325bac60316e92eae1a090990d121a3c3a08bab202e28426c5c0af1c6631762de864498b30d046f44bab863e4552566d091010d075e7a080afa35e02bc32481d705ca43b40f2905700d2464c5668d8a948329044b284f315752b368778c5122b603340388954903b19dc0b840af8c9246bc17280af103a2b345d58b1512f645c452f4bab98ba016c628915b019a442453c4acd80ba018c566481d864e0b940798c59175620741238e81220d20760798ec9153620746c5caab162a25ec52f8071027e2eea5d5c2e518b203cc0e58087175631763108965157645c45204c5981e63bd40a78087002e03c4566cbab103b18848ad8c50815f02bc3ffc4e7037518868848e21132906ee0ce8063033d02be8d782e50ffe0c9c07980af0376188456a8e190612375c0958183103a2b543ff8acc95ab0c9c09680bd03052b3611480f3064e276c6eb907f0256125c66f8bcb199a31a467a81f302ce25924edc087153600dc0c14621864e46bc11ec29b1f2a060a0ddcebf047a02bc8d782e50ffe0c9c16082330502188470c830913b6002401181bb02a92b163028acc8377337c5e58ccd03e606ec4b2869300e63d6c562838f19e5276e11483271bae41fc08782a90bce337c5e58c69199a07cc4b28abb13b62b540b38e951bed1886119828101e60234043839d0012008c01d8155071e070666f8ccd19e233cc31085270d9e1a540e04c4f99be314412c8cfa97572aac710897a847b03cc8d782e50396021c0578327061208f4596cbcb01f230a2057d1af05ca1ffc19380f303620c1c13d8279051e0924123881d1b1602ba40ecf17033102be3ff80af02a91ffe40e884122121ffa057c2c1015e13dc28083970b42174c2e78e8f0ac225944ed85fd063e2b367dd8ad0815f02bc8188e8f159a276a54dc035010d079e33481d703ce402c79481e520ae154c0348b2d189e2eac0668a791e560b3c54d86071aed313e55d915b189e314c1598c5c97572eac629820318b146e602e814e855b3a04764824c84ab0ab412a51b79576456c8daca41236718147ef51b1871e138c20051afa31e0c9c1ad8b5d064e0d6c4d082d119dd46b601a8088a35716ac6f3863aa2cb138c8b24b2d9e562cb28d4c05b2352021a816c31f1bfa1a1481651a9800e03c28d3d13d14bd469621884b4965b2c545968a5f028f13641a08fc3028e3bba665d1a503fa07dc66551a5979207c45e351a3a34607e40fb8bd4a347339c1018bc8a1f30cfc8024f7589f615f2566c31f02ea43e47138acc84ab0cdc15882551ee944f60ec913ca3430c9c0e5812d0541463619e918ca33f0b444d0519d806a091a8cdc5fd0c8137a6113826b1c66032c2d58de9213146660e690aea32f1b7433a5195868a0d6a0f5c27103d609aa8c9c1e520ae01a40cc513d859e33826c5c0b52279361e1a28de28b8b362c6c385c51b11) (q (ReplayFast.packedGroup 6 0x31f45f88165190526d624289b4a27332cc5f88159190535b6165889498fb35b45f5816718f914e629c9138a3d30b4448050f3801e43ca8f2c32902aa2c7c09581829c23420c7088fa2a36f0cd46fa90049ffb136c8f24ecf849a010c7fe45cb8b5a0c6c2e54e999d32153476742f9863e19f46f790a505f2027c8db51e782821a2c85b51e58632478e8128e1f209542ce27383452165478670f8636a3bf3ba40e78182a36b17b48da51bd85ca09fa312d1bd0c4a144a670cce10576329213ad1db04e946160e29184a3bb00e404351db802e004407846258c4a006c07851d987fa0f62875c0ed04dd3fb60ec82cf21d63fb255dc6051575471e8e38ffe85730ae473e51d79bea3f0a8eacdfb0e55474e32d91d19f9218aa896c4e52259473e18182b69d7f0d1475f437386760dca87fc33f21fd18e61f88638836b06d466646338b2e18ca8e6c3e50969472e1898636a393010430851c78632456a2efc55b0bbd47162638e348c6717b4319468386821a0c80251c3858a0a22704ce091fe1387618b8e1ca383071c10d51bf848e161c29a85a0a37b006400980f0a37716a467e51b78b22092a8dac5eb169d3ec618f8fb09c4b0d0c1918e2495ef0d0457b4f3b89523cea387c3350e1d46be21785e4a34f132c8b851a384fa0c228d0c017001203028cfc017018139866f58de71cc146560778ec4a32717c426181231ff5463e186826286e7135c1b9515b84ee456a8c5c38f07bd45861889160a2ff0c648255177a192389c7f0517185a6402c7ee516b835606b410d5169806a03028afc4f70b81456e30282569aa7132c6a94263866a098a8aac6b7229f379c802500d8c0a0cec163827709b642ac7ef86b30e7a032c11186ad201a09aa8a1c5d90c1944ce22381928d471a8c33f4e1d9c3a1ae4131c2d5069d063e131818ea25f091c882c5352209074e29781d2a21337ac55551058072074a712c2271c4a1cec3448e608d0f1a1c71a4d539aa6384a878c553221d432618b84c5024e05ea84cc32f069d389618f84cb0cfa37bc7124e618682398282ac2770e761cf435386ad0cb20a2415f815d0c513ec662b8e27209538968528e250c6d3e462658fd9202d3c5e0238f7a9ddf14ac2fa4d538e660d547ee4bc9801200440434bc7807e00f41504b758c0a2dd25d5c0f717951a0634086b696bb12340b64b1f95b6354c0614b058c0a3f2a56dc00f000a030a562c4db0682064a555c341213103ee2b6839107b902be07d8e51015d29065ae8b1e8def0e747c840af815e19222c6c58d092612345cb458d936e12244d442b99dde1ca2057cac5058202bc172858d05722bac5bc8abb132a2dc418e856715563f4215cc2b915891636172832101f602bc079858d05722b6c5e586f713b6017c02d8baa8def2b6c5e580f314222c148af42b9815e03ec2c6831d05ca0d0c16082b912aa1bdc54b42b994822f1c4db82b91ab52f1e079813f00e2328c8c48bca96bb44cc8cf4b2b9dea3a3258fd13316b92b16562864895ef0d3c6f6917e958b03ec1908db4955712342f58fb695230e3c541c4e322ed28762d580cb04dd27de82a826e92cb0ae4394470f9bea18fa34fc22d209d19060d781ad04d91886216814e8b7f3b8c31941d1854214e40e8458d92e2293c2798aea86e7182432042b99bce0ae419cc5ab20a10ae619c8deb1bce426412d80cb0d5e088c138425b8676136c85582b90325079e01e803f054d07962df827083832f545e481f5178d03ee07d83210c9103ee07d8648831f02642c640fb84b602bc0c782c105ca03ec1a281e7095206ec0f281c100de18820e0c25b01f602bc0c782e503ce12a46148281068a06ec0f2819d01e62f2c322808d1ee2170c1ce8009004600e401d8155199a33c41c7852703820dcc1f786c70839079e0c48c29058227dc3878a8281f702bc07d8f1703ce029450e869e84b7027c12d8aab0c9212a4057818f058203cc1728345152206ec0f286219796188457b896515760c745624aab95561922582ca9b006a003c05f4aab813e096c55590d5025a04ac1a28e191fe12bde4b8807115412b6e4ca807115752aae05780f301892a4675f805d15352a0e1a28aeb1542464c884425b815e03ec12d912f15222c1212dcb1f15ee2d74541833f044a0c7412d40fb831e0b940f391b70d3e01c407d90f114f11c3e050870e93ef27dc56d897b15562cac038812121923ec48824f179e2e2b6a865c5d91c5a17ca815c6ed08993fc62738e0722d13e8e1878350962b1adc85e468b8d161a8e33b816c8d1b101c20283e51fe10bee26b86091f8611e4214814320550ade29c8fa30541063e0c786a30c920ca48ca425b819a43fc7ef86890d1a0bec35282b704b51a8e3518648952344bc18783510d6e37ac17b8b1522862a4258aca5f12f645fc58a46a3831e0ca4351835a9ab71ca47e846f78c0a3eea351c0af065a356c0f3869f044a1bdc35185eb17393c5e19f8d5a8a730a8429c82a4971b17f42374b0595ee0c4c1a58ded22d504ce26c8479026528a61518535224119b610d822100be397207dc0cd067e450c8db866d00e203ea351c6a3143b2dac2798a908d3f265478b89548d071d0434790b68d03379c855418f8c920c848ca818f13ee0cfc05789ed063a08944e590ff0d121a7c86c8a28831f132c0c786810d06063c05789710622) (ReplayFast.packedGroup 6 0xcdc46042919d1e134c27586fb05221bf2835c28109d20a7c75d90cb21aa0f74255849b08ca128679984a09c1306ac8f948cf9e32233c2678305035e072c7044ff195aa0c9c11e824904962f840d7812b03023fc278cc3270492450412648cf864e45ba0c7c18f013616f42e890fb06420d6c1348345043e446489f8b2d119d0a4683886dd087228f20c7c2910136063c2de90fb06420d5c78c46218936188278cc0cb227e2cb478c906a9f6b14ec1ee4f199e32060a148c0eb01ce026c0c783ff07fa174487d832106ae0b940ce910304d2388c14846218c424482148c4e90522031459682031f690a4688a91e509561194184849b05220f748e48182946f41dc51b4fd58182072c7ea8bc6a24741dc52146219e66257c3108e8ea1fb41dc46041fb979633dc0fd8cdea1a741dc4704bdf8636434a250cbdf09411d6e3ae840d0eb508f6193828f0479423e89b81868137026c89186e29d03423c87e840d1d0148161b5850f0a0a183423751f5862205f28f9c1af049147be19a834ea247397c903434b86260d2a250cbd31a4e0f04250512185022f4c6938ce50782080c0fd84a083cf079c308511b865244dc56b91eea137087c2ea80f11cb941ae25e906b213643f488790011175443e84186850e6a39f287ed001118d426e80088a4a11f106420a9001150941ae90291f3090a1ccc45a891f06aa420a5f3d11b08dd235e5f391f511ad3e7e73e88ba9e47390c1bd8e790a6e0a9a514c649064219241ad83031e461754514846d8a6211b42d34f239dba15fc89085030be53b76295852f05453a06481891b1232130483b4e5f882a10645c884871345188627180651cbe45ec232846b01de1882386d21306f91b8e274849b19e91af602282a68a2f0cd48a944a19a4e2f4c6948ce519aa145c25080250e190ad637186bc8137026c2bc82b507ba43ec172853b04410ad604d857909d20ad487d4e678686393a15ac2e5044214ec78083e0845f011c87e409ba13608bc04d83dd1cce175204dd0fb01360c9c117909b0ba615b42b982b51d020c1475a824c9d0313a4740910f064e0d6c7198e75864e0ab400a80cb09d20e0c75c83db051e0a7423884971aae10ac89185fd097a39d2740c4e701ce0d140ce84211d020e0c0a5849707b5283e3028a0e8c8341dc4e142b58ae615b487d809b045e426c76080cb09d20e0c25e83db08e2125c27191b10842376c25983e721aa04ac74082b5068609d476e846e856b12f419380cb06b60ad4320829f22463b762fe8e749d2719643154e81864e03ac1a28dd7223939d62698e751fbe0cfc19d8a5491b312ec25c8872813708bc84d809b07ba399c2ea809b845e236476e909b0ae60e0c1ed8b2d21f60c8423880cb09d2125c27191b108420f9c74080ef01d60d1456b809a9d03134c25e921491b30ca4117909b1d8218440c4422fa13613a400288d9045e0c9c0e58e9307ba0f7c0208379008a091c1838e810552139c20084b3092e175479185f308de140c7cf8b2d1f6b3a3c4464e93845e072c193909b0ac6174c1258249007a01041838be107b60a842f38471058212f426984eb1f6a1bfa117c4e9213608bc1ee83df06f241ac1f291b1092d08be274909b001600342e9856d0ae63a4c117851304f61924190921907a2011402382a90bb63934776908ea43313a484d85d30ada15cc749822f11b212f4006800b0a2603bc06583db08e23bd424b84e3085611bc06285fd165a134c73a8fdf0676230290bc31f1f75485627586fb0dfa37ac33e8aab0ab93a4e005800d000e139c2008ddb0a2609ec3248321068a026a46ccec1025a4352469c4d31ce91ff63fe87d1028e1fda467c8d9119e236c74988d2a4270ca409680410305424e27d9092a1f713a4324508d87da147c846488d914e22345f188daa1cb0ca456b82a5054606ac89b509b89d23c041c7908f936a33d2749c59b1d2540061a0908a9faf0c4c8424f259e4a11922aecfd7117507b62ae8f2503d934f60d58d3c9faf229484188c69cab2f1c0634d69949a166c5474aa5867a2a920fcccf719be07e46774d6589fe14342d340f189ee423a003c007000a03c26abc32721f5332e6658cee9a9b123c8004d41810a041269fc48515f934f60d68218984b3eac1514be1864e3f5a28cc1fb0a312f7601b82a89753041c84d83da81ef03dc5d449b5892226d207bc0f501ee2e9a5d4cc2501f22ea25d5cbab18a12f6e26a8e55032526d623e89b484070a5487241fd92b60b2c4ae41f783ee080c0fe81f504022f6a101c1f7040607e45ed41fd97ba07ec69e41f783ee2f840f881fd17b52f866b281f3180107de6a68d4103ee2f825f3c419081a23625efcd5717be07d41008be697bf2f7c0fd8d3e9aaf355c60c81f31ad1257e248848f12bd484629b85f2a1fb0c9c020804521f9483e1cd85030861190628986410c4945be75c824b049200f48b7520d83e23332905c4bd22d94826194911d9c324474184489f913e0e3c903c485091e246a902c485123e39f447452038a0613dc2f95201835647fe0d8913aa3fb12442428950a2a70c4c8a9916ca277144427f913aa3f742b41898e0ea3f337bc73e4d45987a08d46a24509865214248749102a3ef0cf484551f5882a2b028f9c48511d147c605d8106a3df062c01084ab023547b6259840aa3d70b7416488d29907)))) (q (q (ReplayFast.packedGroup 6 0xd140ce47fd8a4e1ff247cc05d0d39235e02d80888a8b1514383489f8e4a0e3243fcb070b362e7a3fece3d06ed1fe602f81e88fdf0d148964737899a062a382c313218a234c37e87051bde197c366d16d0c2e0d3a359c71f22d91a7e2b785d48c830d0480246219fc217c4819458f80ca4222284c58f0809140619f88d28137026c87d402f805e3fd2106c52b041911ce074869e87f709f48d742b789b641c2128c4d70e6d090619d86b28463018c12841d1866a3fca04dc24103a2026c2e190b305ca0d5c083810523e202c405b80e501be415c1fd82310ba23d8c1fe8203056e0f741b28ebb070613fc23942b7840613a43104231820e47c405880b7020a037c1fd80e50a120ca427485d5222608c415b8573175217cc1b38e1908e50ade15b84ff0a0e15fa15bc2b709523b0421085511df211ca15bc32921aa423c15b84fd0afd08c624b8f010936138c1188ddb0ae610848a343fb91f2359423683fb08e70ca489b8ad705510ffe78083fe88af0cec586428f86223172120c4e90c92074404d832121660b941ab8107020a037c22b8473048211c40e8809b0ba2174c70485010ada15cc1478249060e309423890231aae10bc4da838f1dda1b8c8a18e5b17c11406704847111ae3ccc14784fb09fa13dc29584e30c1a408c5f0842d1f510906238809b020a039482b80df020e07ec4af87f907be462c1fe83910ffa17548118241234640c2239c09b03a2041c22b84bd020a0394065835721660c84239828f05f211ee37e90c4851f0a3c7ca445788ae11c404d8107020a0364065809f2166031c020847b22c61fbc4a9447ba3fa2aac344867d214a353222bc09b020a041c065809f2166115a239c64123ee227a118c4e3084214045f382311dea447222bc457097a1bf4800867d22460c6c32043ff87ba126a0e8c1d121f509a6071810483a3074404d82690ba216e42de86cd2166433c0f4911907fe11c44af918b13690ffe86781e9223212f408280cb146d09a604d81d123e213a4324809b03a211ec07280df07fe09a42b78e5d203d09a604d81d1064e0ffc2e98e0904d211ec06f887f06b60c1423983271452235a612c36506ce0f6a514c4711bfe458c4da48d788e215fc79985050aa2153c27191652046045c232447383a20ffc2e9809b08f612f406590b32002190426984eb1cea1bf21ffc09b08f6039406590b303a20c9c2ea90cf097a21fc122835b031e415c181911905423eac51b847107c2257a134c52b233107460e885d107fe087c134847a87ff07442de85d1013628a408280e307f20ff41ff8f6b223212f423988d6980b134c73b84ea8c4b117c3124a2983a216f42e8809b2166041406583fd1ed6314c25e8a3708e711c41ef895e83a3074487d43fb89fa142c2d342b78a0a141c89b41d181360c8423d80df01b20fec2e982b706ce041c1ad83031cce2f1c10f81d11aca44dc72a42b787f6174c04d847b01be039415b84e907be11ca267cc0507663062239d09b14510fee04d85d508e615441b3847b01b2037c19083fb0af215cc26781071e7e3954900913692a711f424889528fdf11f424891b313250fee04d85d508e6154423d83fb06ce036406f90b306420adc1cd810706b60c0c76e8e55178e43942f385f30bb612f467a91fd08d2123c39485b51a7d11ce2ea8321056e11cc2bc856d0ae60f6c1b28f73099e3092239c09b1d8211ec06c80df01ca032c8598321056e21fc1ad8303065a2f1c72a90d50256396c90084bd0042459423987ee8b6b0c7431a42b7856e174c2748f010b693cfe1908107239e0d6a51bc4d3146e0d0483945b5893616d41ee42b789d219242ea84e9056e15e424d42b789d23c04190809b08f6036406f80e309d23b0443f835b06060adc5e384971cb6138c9009205211e031a18dc31b02f9235e26984eb0df61c14838865f11ad21fe083809a8ff3440424787f88907431c73e447b820a026a239c47b10d211cc432447b88f6120c43f4c5da01605f23f7c4d309d641cc37d87ef0fae379c87c4be789c615442a78be688af134c0c0c4bd09d5026e62e85bd08ae060404d85ab08e212f45d58f3e984b30941504f3f89a613ac37d8de722813ae631b87330de64312740c333216d39d633e90a5013e0c9c12683071fdd37967f790a5060e379262ec457013613a4780840491af28d47368a38913f41dc4f844578136115c2e88bab19ea481c44f83de88af026c22b48cf8ba21012371c4e308cd1af67d59126895f12bc8f6462580d60e6a2dac5330a760e0c23686bc899f06c4267458fa1420e6a267c30704f6163a250cf3f08c9115e2028cf51756227a117c22f06f9109e289822b18b90a7627b839a8523134c81741cd87ce100a0c7c30305fa0a8a0c0c4e7013613a40cf83450c91005e00b80090185026e0c78327013616d42dc85bd0ba2173c2e190fb030207347bc80931fa908f60898130839b06041ff83fd07f20d5c134823d000e0c9c7ba8eb9165a073473a92070dc508f6172819d01d613a426788cf224a0a7422b83df1d1e235a0c0c32707fa032c25e8181219e3dac1ad8305068a092429d911907ba257c7404181897a0ffc1fe83f9050213a41ab82e5047a2b54134824b20d63fc45f0811d030212d421382911cf2126c29e862508561282148c3df07ba11c41b68290a283414431f9121917a) (q (ReplayFast.packedGroup 6 0xacc1578d5e9be332ec158c2b11955012e01383b500963a9a6f6c093007a00326ebc19f1b8b0bf40c44dc1844e42e471945578b0e155c2894d6f897213aa094c66f02524292626c3131fa237ec3e7400d801a37c23f7c00d0fdd3126006908e969700348724427801a109a56bc00d15ad2bde006911a95c700349044acd801a44da556c00d15991a36006868c91b3003486b489f801a3b5a432c00d2181218600690308b6f00342db4851801a41fa420c00d204508c60068230907b00346eb4513801a144a010c00d004119361da91448a8b0d7c2a2454187523a1c029451b8a96016432685410a3520d625e8eb88c43130c3104825904a2b7c2ca8ae2904b166c2cb8b4a90370b2457b47e7803a04d23ebc0371d95168e29485d30b45062e044803703151f0639283848ee31dc401747a385ca16a23cad1f90d711e1e01a808a8ee3227c349475d806e3a320bed13102f905e609081788eb739b46f690fe8ea3003412682490126398a3a6c3971e551ce618f80ad20810a8618383010541011e0238f731f063dea388c00d016e1ce235fcca5179a0564635469b8d36257416a89588d370b6c1708aac8ad71a6c2b5466b80121c42287c50f07e20fb4624450f989a0fbc6e04505862228a2128c5eb0986094223ec30d05a60d3a210c4e508410dae18891ee86d317ac1284367868638ca0ffc48520ed007e05d8246801b007c282850f0c1a0034420836b08e21e8c23e8eed06cd003600f800d06d219ac35f81ff236220d2335c01f1082236483b41ff8a0a143c306849703fd13f616d862c86cf13f428785f310ca1e542f58d2a83ff20f469641f58cd607c60fa81f103fd0d960638b2c84e7387c73e425f898610a4091862083eb35640fa8d6e803710a409082730ddd005619a82e1051d0036006801f1081003600687871b8a16ac2de80150fce1f5c25d833f180a12443b8401589a616ac1b3836920a20d043a0868f032a032c20184e308fa2364602400d8b56134c00d8dc50eba16f43a8833f0c7e1d0437984bb218a1d6c1b38015001a0d9423883d907b615e4043401b89a637142d5836706d210542de881b067e18fc39f87410e861a94347865f21fe1d3427384030196006c12f8850803710546e285bd103616ac269833f0c7e1d0434790ff0e9a139c39d8def0eb60d9c0068365003623641a2819d1a4a17441ee8f711c6a0b94412401b882a006c3e0475b8eb6105420c8860884303842104e0fa3c24142703c3ef07da30d26e2c01f0c8920f6302883c9acb1dd47988f409a4b0c941ad4b059d0237b484248839e5204847f446bf873a1afa0c8c191069d1e5624884850f291d2605d810282df04e40b746bf89361d2217ac2d50bda0c4c71a8ffb0e6a0bd435f48419082220c28284fd0a1e17cc5824263866a098a582c60d0bd634e2439cd03179a0ebc6834869874a2f5242bc5eb0ff9212e5e68d01074a340a131c30d22aa098a3fec31320351f8e8588e388f9f0c4c8ba47a3891e124c3d147bd868a3e823c5c305048d1dd61a18ea28e931d241d383650eea0d9c688474986ca1d243c5479b831e378a3c5c3671a351d261cf8d788a1700cc3fe44d1960a3f02210c347033d007e00d850b09fa0d9c1b2801f09a2108427784cd0b421f041ed87cf0b2a345c1f78417186a1d2407e8f3489a31e2c3de84cd08430da41b584df0969007e00d86430842215c00f44218f360d9c1b283d90ba2108200fc79b0f160d9c1b4836b0f7a212c2668f43066a12d43f184d109ba4144434801f0e82180c3478d2d2266349242bc5ab0843137c210478b8f160da41b587750ff713b427784b48eeb0d9c3ba478b86ce0d9468883a70f36344a3bac3b1073e346a00dc01b06ce1dd41cf8cf28eeb0d94678447b9aca19ba00fc5050a1e182a00dc78b003e11ec00d877511061e6e27784ed1c0d1e1e1b3836909ce1e1a3bac4fd0a1e17cc3ba478f8cfe1b7c21c477586ca17ac68c447b803611c426587751c7a11ea3c3c0e308051dd600d84cb0f0e1bf43ba47879bde389a3bac4712189006e00d801f9c1e1e3c5f1887280370d9c1b283d90036007c28784fd0be615e472a86b9063e174c32187750f2a1fec8f788568eeb132c1b285eb17c637143c787750f0e0fc419a82df051d007e3cd888317c61e8a00dc36506ce0f641ed850509fa15f410b8085042a05d428584fd003e0034287801b026217cc15385a10182399c43991771049399e70783651cce39d61f88d169ccf0d94616479b89a61e6c37e8e559bde38f4713cdf70bd621ca3fdc2e30ff51e6e71384cb09d611f623e84910f3538f618f867d1bde45f48524e2786d2143c1b58eed1c4646c23a6c74d082a1f9a707c3ef07da10d26b2ce271f1d355e2f3811d22951e2e3c58be310c92ace04f8435a2ae3e3a1bbc43506ed274601a91168b17161c2c582708d37048c08f89d68ad72acc4e8812112b10e2e02f869c83bb1a6c392838b03b9146e28d856a9a9b161c8af85a09a7f0c7c7078f8e98bb13a43224ac381fa2a6a029c0531ded2abe56185f1155d314e5e48134984b010c7cb4be787460dd25d4ce97131e0b2c4cc45df86ce177a41ec603107928de2f385910c61248e2cb859b12451c1619281828ab315342ac821c8d4704843518f2885e70cd425e870484bf0d44179825e94530b2c84c495389c2) (ReplayFast.packedGroup 6 0x1fde40b8805109a089418e859b1dca39f22f9c2db0bda36ca27ec4ff0016004c28880190be62d2c27e47b18fee18343cbc60519fd1df616f88568ef3182c3a1c60319fd1cae3cb83130efa39447e187790e861ec439547918f221ec43be84c30bd61fd619787fc84bf13342388783001606bc009801910621ee442988590986097c410832915c60cb43fa48318f06141c27f800b00261444044884700e617cc42988310c1a17ac3028c2295db42b457687289a7b3f343204d39899a002c00c81871e661cb25c6c139171932be16a87fc98f706b40d58f971a8531260e386c49883058c0af8bd2963f077c87544a182ae1282552c603200a12048e84a1d9cde185c67f402b873e00aa069c04f0122034a509cf0500a5248e1f691450b8e3d7a437c03b00c20f24044463385b617b47db86328333066c0cc84a91b892196004800502a91ce601c8f8c8b970cfc2e54179898a05e21bbc4c90e7100c60188376906f00dc7b8438b84160e2a029c3a900a517e629585f8905f05cc509482b858e415212ac25904a9209e84b8864866f0cdc7f64823a1e62c7a346c4e30d1908be84a822e903f0ca4624442791b2109a319c3150c65204e18e90d883230644275480f86662a92405c2fd216920262e9835722d5200e24888349003028c21a47f5899a3adc0c3849510a604741b488588fd30be435c401f8656007a3d5c7ab2109143617e8647017e143427f8f2a8097149c02547d5906213cc3c147d181fa091a147c4c9051d1f267ca80be8f87026c05747b9892a3a12120c2df236d06c60d884fd04811ec617082cb0ef913f627f800b003a14440d581312269090612084fc836313f419a82c106220d3c3b486b90bce19f46f7866f023a09040d88fcf1016443c43742419d4e09048a541b1836206ac79047af81c61c82395c65f0e551eae35b8deb1bce1d3a27ec7b105960cbc27e47a99dae30d475c8c288ee709dc8c94769a2920d3a121c31104851d3e5558a1d20a1197662687e88b4747ec41b44fda3f61f0a1b2c481192503860d681af068e0382161c4871add09061208f790f2109067138f3f104d08d61a790070c550766161881f10620b4c3be40bf8a2202fc283860d048208d41a18345002600741b282e5029e13f430281ad1abe32ec0ec87d5027e1de227ec7d10ee60aee302813f19750abe27e82af1be232ba157c2bb055e356227ecd77055e32ea1b2c1ab017e0bf48ff8234848308d405f82fd036206ac12087f705ca44ea120c357124508d605f8235103e3a9c27f85110bea0d5c6ba82db0ef908d6753850709fe144430685f51a7104be2f6881e817f02fc1ac8e18817f168c1ad80bf025e204c2ca8808825f0c8440083250f56190c4078e130e52379c8138802817f0d6c49183650b4613fc28881ab06160c8419280bf0f521fd426585f51dee384c32e8234817f165c288916b1dde04bc28384ff001606ac00c882f0af608d404280be825f14448b58eef0ac606b40d785790c861744136812f0f5e1f243dc85ed091e12f42da872f0cb213f43b4412f8356132c097882b1046123c2698eb909d6391c852412f8016007409782411ef61e7c16d811f192109063a784d30ef20894120877c846b310411a8d488e9f047c6344365835e06c4184832506ca0d6419081ad0a2206ac3a781f51dde06ac0d68ea717f11d3e1ac8d3d064a0c8418587a90fea1d3c26581071c26197604f865d0e652fe66a48d5d03e62fe2070c0e104d5168e70c85a318f53e5e5f581f31ab1168e0d581ad1d1e14342d14c7b864213fc2888f970fea17d42f68cfc8507323c650828318f53e5e1ac850d22d6168e2d18cf886cb002c00c83649f2b06bc0d88323061120be2f6882e9ef717b44154f798ef6049c3b44f3f823e1f0a799c32b01853cc628684ff06563cae2d08e089bf70cd47f08dfb08f9389e09081230f5d324e26c81411c4d2ece5d983ab076a324a5d9cbb5073e2eca794c31722e10b0e79482c505861e0a794c77b05922082753c5ed1d4d248e4918cee9def17b43fa4edd82c62f4a76bccf91d7308d46664ea78bd6209a491c1ad0356483466f48ed8c0a242a473c92311ce16544764ea3815e2472060c00f000a0302338c67103253a3626480a3051d398e26186509a1f343c68286191a0d38461988e109b6b038c7a34ce58b360d425bcc3471c65078e5418405027216ac0f14b17a15a1cd432f90bc82e705cc3234aed866a453a421c52b1c991bfe2428d6e82e705cc266864482e7265c4218a7b064a061c08e8aed16f2398c5b684bb02e62c5c19e849121162f6c065813911a630142fe85ab04b23f6c7958e4f1e0233920b9cdb50582124425d890d09aa13ac37d86ff1bd619dc0b9806f1556032c0824e6395da3a345bc4aed932e210c53d8aed121a1a0c5bb84dd09e212545b2841116d92bb64218a7b06820c940c3811d20062db457684c71cfa1ca43978de70dbe40145bb8b731d0a17ac24684951cc61102746c41516d9210e42186451d0f0c942668bbd030e3a064a98ded1b550d46189901306a1195e26984b90cae3f8273bc38f0dc5399e11380b501d2413a33cc1730cf20d3a731c36f16c9395619a830d234d38ce2708ed9001a0672713c3330d171a2c0c94b0585c20c4c5824e1f86220b84121d00b1e5104ce0a08132847f08fc1218308855f))) (q (q (ReplayFast.packedGroup 6 0x1d1c3588be3002a028c43846b1889a10fc17091fb0d611d1e21f84cb09861ac63e28f430fd5127e3af844d0e8e1d82226c49f089a1ac43af87830e8f12343a2444d8e8e42cc22647478d6210fc3f58783091a1dba358c43f089a127c1ae83610d621d2c3d384cd200638fc3e9809f0fca131c73e859b0e621b4c1f946b1889a127c2868345216a1d1a24fc44d093e0c7c358876b0f223adc32184ab095a1e7c26b87a5082e21d477691b11ca23c0a3d2c783091a1e923c8c4710f07132c1ae83631f9e17ac74f476b90e2105c32188848d6310fc3f28643082e1fca24fc43f0d621e9c26687b90fda127c3f546b186be14343e285eb0d621bc426b87c70f2212543dc8dc91d8212ac7668eec8d6312343b5449f89ae130c23b849e889b1ac442d84d7087e1f7c1b18361089a1edc26586ef0e523f3c42a444d8c06135c1b1835f1e8611c4728844d1032390439e90f88d6310fc3ef84951e861edc42a8be30f09114e1b1835f0c06114a348c2e106d5129e1b18361094e1a440c9462183c60ce606581951fbe1a3c2fe87410672113e1c78f11236110fe26d86b1089e3af431087d7087e1f12310c36306c21f543108ac50d12398c42a831306660b8433846218faa04743eb8fc5158a1a243c186208fab113c3ea47d7889e0d8c1b084cb0dde194433d86890cde2b143eac35d06be05740ac8d131a360f245e947c9899a13c23dac2e123f51ec6263859506a11ba62f591528d631ac437487b10c86136c42a836306c2130c23b86ef10b61ca43dc8fcf099a1eda21fc35d06c60d8426185eb087d1ec626f84db089e0d8c1b084f1096e133437787b10e521ed418f876a8f6b1e7c82588848f6321c43df831f0f3f0d8c1b084c30dde356a3ccc31306c60d8437786b70e524214311916c8dd31ac4374844f1d0a12dc25684ab0692191c3cc838f23623bb438085d10b7247641ef803b070613ec306479986c60d8443e90ad09b64072374c44f1d0a12dc199831306c60d8426c86ef0d6e1ca48b68623069d1ac6374844f06be1ac43b0887d071e346a3c8c38f0f8d1e0e26387be8d631db41b183610ec6215432187b9110a12dc26684db0d6221c43e287330ef716547c7476d90fa1d8e26d86f08ec30d741b185eb09863a7c85641e3871e078a366c31306661b32227c471092a113c37487988de3130c24f46e989b20d8c1af86030ec21132227c4950dd21b74378847109b2113c3b0ce410e7a1902378c47106ba0d8c43e85eb098610da374c49508e21ba4378849d089e130c43e46f1892a136c3748471089e21f424fc35d06c60d842f58fc70de1113e1b1835f0282113a21ec43d093e1102379c9ff144a37ec50b462186c20d8c3284177a01605da161c4871fc2188439984a30de60b0a3aac32b0176385a3a8c2cb05a20b1c4c047399a02341c1d18d028e07019c381472b900a211a388c03d233e04c2346c4bd1fb2409a32ec2810bda16a4686464b866a0c4c17984bd069e18743118fcd052111268348aaa888b11242228cbc8beb3a8c5a145df997a33042228cbe8b6f31ac2d1c5a30b6e24e409389a48b6f047c0918a208b4727f44c181211681081e10387388a6314c42c480208017002c6f645578016155a2bec00b16f1144e0058e328a23002c740450d80163a1a283c00b0ea113fe0058710801b002c00644fd80161fba213c00b103d0f56005842685b3002c57b425f80162b32118c00b0bbd07660058aac8363002c34641af801623620d6c00b113d06ae005882682df002c4304167801616da097c00b10a103860058840817f002c11840218016144a00cc00b0041004e2e385c91b25002e005812f01c1002e0d68019035607d428381ef09fe15f42e981af00160b7c16c82e30ef602fc3c1400b8016004c00c81ef18f6021c07981ad035607d428384ff0afe0f541ce857d0ba2174c6a18d711ae6248c6b540bf9bc202fa097c3570f91038600c81ef05d500760ae8167177d00663d881b10032143487d4019825e1ec40d8850d035a002c009801d0356076426684e10b4603840b78187023a192c1608019043a022403787b91aaa0674196825f0eaa1d8418991b684bf3d0c238825f062619e43954019836200642e98e09222905be0d8832902de1f9c27f8511065217d47538c8882df06c4070811d1a710386097880b0f6206c409784cd035606b40c4818701c2086427e87d701fa3d32070c7b10362143409784cd01e6205c0d781ab003e03840c4809f0fee0c4c160834d0d7619dc0c3811d1e8611c432e806f01fa3d340b787908cbb09a4097464b835a004c0d5821b043215e478f45a38f6206c4286864683b3143432584ff035a14440d581d90af208740428763015e17d47bd8cfc83b3126c3cf918110d504be3d881b10a1a141c288812f0c1a33fc0ec87dd0eda19743ec41d989fa0b041a086050b461f52097c7b10362143427f85110bea07640978cfc83b3141c288860d19fe06b4009801d03b2053c1738ce08a1b02fc79880bf0646382440487c883631ec40d681ab036202fc1918e090f920d5c10d85d30a1906c60d887830f6a2f8c42946078c0e33fa40bc3350eaa0d0419f87dd01c2205a42cc60d19fd1ec628385110f6121361128f98908f381c6164831863a208682588210e511f9e00587e69043379c82948059c0e39d23fec2d90bf5) (ReplayFast.packedGroup 6 0x5ca3abc4f3082e2da23a9c361153a105c547474b8de22a042798b5a8e8b274406186111dcd1c2e7ce8e790e591bc624b850d0de22bd418e850d0e162e2c7dd860516b51c2e28682d116b51bc628684cd0656061c5c2811d16b6131c7a184710c0a2e2c16885eb207a1344877871c8ddf132c7ee46eb865e2c4a36dc3e71b15125e36d89bb06c22e8424b848d0bd602bc2d48d2a8dcb41bc62b8b008dc32f8c5d146db86c2105425e89b520ee2da2358c2c921e9194656c875b15e919064da849719e918fe1e684048c73181453b46298bda17ac28546158bda32ba260c329177a133488588231e990646170819089733f4472286fe83031adc37d8729069e0604311920a84b70d046f58de704b61aba21cc3131f82377c51443639cc23ffa1b0c90906bf183c3cb435d88e2129a0bfc35d06be05fc1b1836120fa1cec813877e86bb05fc269835f097e0d8c1b084911ed105fe1af817f06ba21743d08881091a1e3a1aec17f110205fc1af835d06c613143d0812109721d94057882d219219fc36f843889730d7c0bf87a1024213141ae836309721b6c21cc48d087112e60bf86e521661fc2258c6150c69113604b801886bf11340bf87a1089a05fc1af848d11010686272812f0341129e25890a0893f010475d444d86be124422644538e76113e31e863f0bfa16ac227444d86be12143c9435f86be12f4269836306c23da21afc453089a05fc443835f02fe1e84168883e86bf05fc1af87f109b605fc378888086bf05fc272835f023a127c42e83450f42067444081390c72465c0b6449f866a0d7c08e817f06260d3c35c86dd0c7222021afc17f06be2174440883f0626130c3ef9099105a1ae419480af1bde060c3b28637017621dc2cd881086bf13941ae835f0f7a0d143828093033a13f40208d1308be344215ac30d0bde0ad41a7447f95aa06b223ad1d51cf9118e216814b02563d42229c17f0f96114c0bf87cb20ee1eca229c4b90f891136226817f097a131c43b41998332036e06d80d5003110fe30184c082ff114c261846308a605fc21f847510ce12243b0876d093d11d622984770899118e229817f08c610fc1b1835f1092216c23a84d710660cec30486b088a705fc43e8453087e218c3f583410ddd114e23f8629094e05fc4a9850d02721f1c2298e410e7a394487c87ac8c53118c42a44c185b618a2253c17f09ae136c24fc7c70a1a1fb223fc46310aa10fc24f84a709ae0d8c1b084cb089a194423f873b0981129e24f89530272132c25344c18c821f82253c36306c2135c3758452893f05fc43e444d86c60d7c1b084d70c061c2a0bfc17f093e42cc22643778bd60dda24fc4c1093e11c43c184c10dc213243c987eb09b60d04253813f10711b961b183610fb1113626086e10992113424f847106ba0d8c1b0875f0e8a1b94090874b08721f6436d46e5893e11343af84c10e8a04840ba817f06ba0d7c4a9845f08c2052c3a986051b7a3abc64d46e190e213043c8849e898313043df817f0982127c238850d0fca1d8c43844c1889a05fc21f876702fe127c238843f0dca13345f28f552006027c08e86430982218c207888489830d741b18361098210e437086df0da61cbc1f985951cfa2052372c17f093e11c43e290b30ec61e9a31cc35d06c6130c21c444d81e610fc31c86e510be113443646e58822106c43c46398c8605fe231843f109205fc3ab8411109d05fe231849f10aa130c238836306ba17ac21b86df0e5e1b943428785109e40e440390030f6e048418f863902fd1e261cc80888edf118467f449f893e13742788463087e2124266876f0f6d127e24f84cd1c91127e24f843f0f121e6420790b30f76218c3f0831f09b61e7a3c4c49f087e11343c484110c8621b23c4c49f087e1d9e22686430ecd127e32188790c8610fc42f8565093e10fc3c4885e893f0d741af849e8f3310fc32188850f9a1f743c1476f90aa1d86244878288c71dbc2318760856b0ad421e476190e212243b04789891221c23b7c43f08c6217a3b5c12f1e991bbe23f876a88c710fc3c487db0dde1e243b7879908221d7c3d2887d107218140718db50e02118c696457d8656396405a8187017a15f23efc35d06c63f842f88e9e8f331d843c4c7df087e1e22377c6ef0f321f7e21f886309261e4a3c4c489091a1e223ccc43f0f3212243f047998982136c3cc47dd891221b2377c76f0ec21fac3778ebd0f891bbe26d836306c2132418886ef0cf61ca48be91f48fb71d8443147d989b61bba3d7c60f19fd0a761be837b000a0a723b7c43f066a11c426383130ec21e4c170834f0d7237bc73e916d1c6a20342f38829045e0d741af8d1121461e5c41c47599f0e10e224fcd131a4e3c3c68d444d881e105c3ac443f893e113421f876e893f127c07187af0faf12543eac38f0e011ebe2268335093e36d409c87d510fa20ec3b090ad0c0a11c439491ab0f5d1f5626b90050dda114a3e9c4cd0656396400581868f4b0cd43b5478f86ba0d8c26281210f1e3d6a303c60f0c0d1dae1b1835f0ed51ac68159004893f11341b1835f093e11c424a83350d6221f43b5c603200a135c81546b1889a11c43b0449f893e1ac422683350ed51dbe19a87eb23f60b2c3ed476b889a1e4c3bf8747859647ea1bcc38f0dc64594541842b085a17448ec81af06f206b2358c44d066a)) (q (ReplayFast.packedGroup 6 0x11c425e85fd082a3014280834114b117e620a8ab10632134c25c8ac8855b14ec35e41d3855a43ec19181cd09d2023432287c3095e2cb4764806300ce01940038419082a41ec2fe865703f6074c2fc8bf90bda2cfa32bc4bd12be140455344af868a0ba41ad446989f638b2215d17903410ab60e6808d175509d620a8960839b09d487d8323039a0d6c1a2830509c60e3c62e8579055a476c40385070b9e3b82156d0fb071e138c191835b068a441c5d5855908060de403e868d07ce061c0db84fb084e396c25e85a90f2620343b84275a1f60c8c0e6835b068a0c1418184e3095e317413a805b055a3b242cf85cf0ba6382c770839707aa10ac2d485e508ba160a13ad0fb064607341ad8345095e09d462e84e90f862cb4764806500ce11a48b28415083211c432b44afa1f60c8c0e6835b060a2eac4028c5d04ea13a43f5849b00c2138c3c4842b095d20160e2919c84eb43ec19181cd06b60d1413a90fb064607341ad834516562eaa3f5c089038a00d412585d3100a3b1c727907a8fbb10ac3064771897a17f420a90770a022c3a346c4051da61fac0d74559871e3cd210fc21f0fba0862234c21f043214bc39343ff80b21dc21fac60516610b0e10e85591cb9073687d84e9039a126c62e857906ae0c8c161846910220ffc03e821107e90ffe24d8579165a0ffc76480650a760872234c49b01062cb402083fe858743ec27481cd09360e3c27182e518ba16a42bc832308e21ef48838bab080a3cd403e808304220f4c1bc84bd0b9e061c0db853d1d961e4c2fe84690a020b0a1facec91d56091a1bcc4e308060f9c8b441cda1f631740e6835709c643ec17283f50af220241c783df07b2020c1bc43f587ea124420c89830d1a263a0a7cef50182053a408c4e3033a052c0d64809864613943de819d029620243de8b2d012613f402091629013020c1088767025e024c12341cda1f60b943b68c5d101615e4172838f1cee0f7c04181cd1d96202479a8f54901712f4405480d88d247f2405c4150832397c83b8b5e901309d473b414fa33e053a403c06500b6087a402c1c5043505a66418c7d02d605a45d747f789ee3d920b1cbf102c62efa3f9cfaf04951fc60e191271c15070603881c085870b0c52d4657967e195c5c847ef94ca195c54347eda3b6001c09a424d849a14d412347899cee1e2437142c394a60b0c4a247eb8aea47023f3c277023e470a3f2c14b04fd14de1ec803b07bd08be1bd8537045d1f8609790588fbf12144d647dd8a5e15ea3e6c5750ba90de629d83830b3e3ce41258f750f9907361c784e306f204bc07381cc890f2a1c243894c87eb023c63884190b450ebe1fa845887470ebc3ee83a310d11f7668e83bb17a10ebe6888d15075e2f3a3edce4304951f6617e8f768e7321cc01d87388f9b3d4c20147cba13a22d444e811f11f51f1e1ef83db0f8b14b41c147bf9d5234323ddcd6d112d1ede17091e880870934125804310791eb619581868ea339e47ce818284fb09f482c42d58f5a1d4417082d512fd1ece2f58b468f5b1d444c682db165d1e9e2f685eb16751e961688ab68f4312ac7c2479f890a124444e44af893641ec2338e23095d1e662f5843a88af0cd419f84568f2302d43c84793885a0fec3c184b508de0fd40d842c382460b0a3c8c0bd025d0276256809c8ee7089c3b9478f885617923c2cf01094d1e0e35a846e8eff02f40e2824a8ee70cac8c241b7816a06da234c4e306821354274876d0ee613ac4698bdb0df617f409c84691e0211ba3b9c4710ee60e3c72f477389c61b8c77884648edb0cac255842d1bba061c05e81348ecf0c140dd883c866f181419b4765848e092c2948fac88ff11fc3de42c5858a1dca36dc46315aa07640d6814d025e20f436d447f88c611fa3b1c3431a4919ce00880050269146e01b8c52806700cc293851a856b17bc31641b985a6123409182b482fb0c440be41b7817a00620a4c1b7037213d2001c1490ce6000a3afc60516ed1d2e3028ab88e0f136c21c46f58986131c5cd46f18bda17ac5a646159c023b8c37a44f58c2a13d2375c67d1bc91b963028ae88dc30d146924651a36a46ea2bec60516d107de04681f682ff05fc1afc35f132513060e18de082ff1b840bf83350ebe0c4c40d82e123f62dba0bfce5102fd125e266857c82ff1b841b084970dd61304372867d0d7205fc7368b2682ff39b432840d382fe034a094c17f0251000e0bf800289eb05fc27a465382fe1c1a30ac17f0ca5130624b86e10dd60d8426086150de1194617b8ad88c2b131c3a5834906a20bdc3288d6889831bac3b18361098e0bdc4f58ad9066218542608ae08dd71bac1b087610ec72c9c19882e123f62e6a3b0d15d0d2319f435c86908dd71bac3a5876105c247ec59447618dd61d2c1b0875b0ebf0b848fd8a948dd71d84375875f144d1bae37587618c1e1e5c58946eb898e1bac8a9875f0bd628b23afce6d0d7619dc1a484cd06563d0c72c818708e202f408e82e102da04e40ec812b1c191d2e199833114b91bae19886ea8de32c9c3ad8a8e8dc31b841b08497133e1bc432189bc8de3105c4d746e18de21d2c24b86430dc11d5e2798b688dc31d5c3708be317351b861b08fb10dc11d5e24b864314660d8420b8a268ea70894409474b8de2286c5f18b8a8de3125c378874b0c861d4c1b0875709e6) (ReplayFast.packedGroup 6 0xe2c0ff86fb09d616f43f787e68137026c1a0826f082a114a137c415111d09862cd8a50832309bc2ae81910dfa37bc137809b082a3e7a0c8c6fb1bd609bc04d84bb09aa39fc1308415068223840c8890084c30984137832503fe0d0c37d8deb1bce026c2748ac52156398409c85fd045a0adc78087a122291d3e45680a513c1098613782610abb134c25d84eb082a1e7a130c26f01361bf433e8261082a1572130c4d504c20ccc25d881884c309bc130809b10290986137809b03fe0d0c37d8e611bce37ac3a7826109aa39fc416883c8eab03947ac401f844e007a2fdc3e7084d035e06b80dd003112e637d838b9bce42ac2fe90510b5637ac56281391556032c3c282b684df09bc87d42d78d360b5c2fd426f98ba07fc1a184b91a4a03942de8f3b22b20414137838b1ea90b6611387df05b20d0c69283250eaa1e4c2e783668fdf03948ac47df8176080a27ec0e50b7a456225cc4e90c8a07fc253834301ca16f483c8103020a00d406344a78686089c8324487a166251204ec34509ca06740a581bb17d20c9404e80db09fe12bc03f8106867342cc4ab42d9864a02ec00f8ecf0e0907fe25e82d903fe026c19c87df090e25b219cc2d903fe0ce42488487863a134c83b84b916cd0ce604d849120ee2b9a0ffc2d903fe0ce44bc41ffa1f60b640ff447f935a3f844c241ff897a11fc4c881ff135911fe25e90b308fe1216248907714e511fe25e833f094d0ce625e849120ee2c3a16cc33905b2105423f8803112111fe19c82d9082a0cfc229c4d3063a39f42cd8729106a379c238844f240d0ce623f90fb05b242cc25d845306820ce223fd0fb05b242cc19f833989a612ec18e8e7d0b361ca46f788351bce0d74238844f090d0b6620a84bb05b2026c447809b0922434a16cd0fb067242cc25d82d908a720cc83b8a5485b342cc20684bb06820d7471e847f05b2114a23fc34113ea205c4984339867243ea16ccfb3017612b416c43398672103425d833f08a742cc41f907715ca11fc5214339881a12ec19f84531f6602ec25687050206041c01b82d901aa13f216cc4d305b20ce43f342d98e0a041c01b810300b6032c602908b0b5646c406c87ef001a0b62229c841216611c419f84d309221214423848708a624aa423c8471279114e71e8452908f12ec71e835c9083134c20684bb09d61bf471e90b30976134c27586fb1bce409c4e184d309d61bec6f5833f180a16ac55580cb22b2282241fc491090a25ba41ec8ad221e238241dc38f056d20e62cf90f6890f123c24348379cfa25ca19cc47123fa078c1a08338856f379c6f584e3056e2b1485584b3171920ce2488944905b031488347e78922123c82345578826105445141dd897226b2025c1f30095015e02b81dc88b7116c2ab47cd8b3e1f3218bc3170fcd20a619390288c0f110c303482780b62b0a018c5230061208e10a8f8084073d0411383430646080a3b4c3110ed119c6199867083bb152c0ee481f86620ccc5304191861e064240cc313032312440c8435d89aa1cec34486fd215641445628aab09d617f42d5813901960d7240ac41511c6200e18e859b1005204e50b8be3170514061a08814894f13a4248881321162f6c28085ab019604e42fe84a6902f124423f4815871e138c6f58de7032a064c065813922b234ec2d5919b08dd11fe8458c05019611fa409c4911809129e253915909351bfe37f89ac901b0424069480b859647ec4a8442b864e0be421581c305d51fae0908b3a88eb0c4c23a419b8206041c06f808a83330384081409d89ca118c04e80b70162036c097819a813b139423187eb033204bc06d809c8fd70ca409681828fbb233c29b47c38c0a26322fcc99b20b625da04ec19f060a02746eb45579da2155a0e6c2110a79026e0e690fb18ba12f404d85bd230e17e476284d3240e032c27586fb221243f2375ce4f0fba1b8a215cdef0dd50de682b842a813707343f584bd09d21e7c409880d06f2134c27586fb1bce1f0c4058501013616ac2fe808d231220542dd447f8b5645621bcc80d102643ec3f581cd064613941a287bd033a06ec1ad9057029611fc44683790ba6439c3b381cb01362a6c125437986f207ea403c039100d205624d84e31e023b848d891591d82018c2598782902743ec3f58323101a0b940e18de3060a063c12492030ba619b2406c1cd0b523aa467e480b980a414489048098c3e374a403c037054237f23f5c1cd0f3e12f483b87eb08262412375cff70dd510ae6f4842a8fd741dc48647dd9c9e3c923e1c8bd11de13cc448437f9c860dfc1244793a17e089c10281df1cca1b140db91a302dd11ae3ee846a8f1315d401045cd8b0e15342e64771868a2042115c54d04261704115912a8d7b0174548468d80c6045232bcec51aca2eaa0e6c1cd1ca243ec274880b0c8a17e61c784e30686089c19185bd1d8246c47628367096603b418481150bf217843c145f9822a1be423743958bd6299a101c203048d0de68ee8e8e84eb0e542a7846a83a70c1c08d883c839b073487d832306f2415c62e81d300b62b0c4ed91dd0496174c7478275082a15665648be313a9074e87d8c5d039a0de482b81d3071e0c8c27487c3165a12bc00391db1eea17e40fd85d11d8204d47aa437983a60e3c27181cd21f615642028d3b0f7a16ac8838bab06f23d5441b8a9108de))))) (q (q (q (ReplayFast.packedGroup 6 0xb54116828e8407459c1018591058234fa116c2d507e234fa101c1c31c161fc46ab82a083130cd48018935059647ec49e4109887224d2055d0f90211000e09480a9000606244b6899b066a02ac7d14189831225ac101910f1cfa24dc39484cd1bce0ae4180822d22290ae672b835d129506260a281891ca2250a12dca291129080e1018fbf05e508ee21c89908407080c4b58fbf1296136c73e87291bce3f044c64203828a3efc4a1818989b610e44b44145898e166c18d410b8652435409584ff0311000e00180d1021625dc4b382f71121042e085896b0bf2225a085c4c7090e0512001c00301a3266c4bc8e6d01570f8c35c40038252000c26380ab12ee259c189859b0c6e1cd432f8a2912e902ae0558487067e39f48878729126e379c7a19005133e36d43e1876e8007000c4bb8967128a120c4ba4003800602ae4b590d1215a25ba001c31d0b360894243878112960cf473e87290e6237ac6f3825b0d5e1a845628aab200a08ec08580d1019e02ac001414586621ba44b7412981520ae409491870152123c15c81291362131c25388a1015e2624113834306c62552094c48f057226c44bd8129216622840578989068a131c19f8e350e521cbc3998de70d520d54273900518ae26ec49f819d132a1e4410141299362131c4bd89550252228405789890d0e43fa094c97b13620ae41c58955132a1e7480b86050e761d047ef867d1bde1a3c06580d1158a05143a4893f1f9e04a21c5c9550bda0c642638d3d1c6a26ec1c587288573123c4d88971057212144c480af114226542488955084211fa248c31d0686259473e4485891e0ae4728895512e20c541a1900d13290ae624782b912aa12144c480af21662282242c2b912aa25c424789b112f617b481c87290e621ccc6f386a106aa1d4c84188a1127e027424242b992e226c415c899489070c3c241448f936202a424884b1230e26844aa8333091d12c64d08971061e39f439a865f14522652254cdf5205d121e1988486892326844bd8331091f268452091fb136d121e2638ce4890b43e44dd447f8c0e26ea229c407080a0f9c1c9825e889313248fa4109958a2aac855810901a21814001441981c6040a20ad00502fd104e24a916286730b7c165895a851724dc4ce8127130109363fe869a84570b5470640a981521912101c27706320c8c0c1811d136e17c4807828b058206cc3c58d24819b16a469940a98c8e02a42d280cd136625b42cb8cf8819b191c05480cd12e620dc88787291282379c286841912ad033605485a50b2a33e2054c0a9019a26cc101894f068a09344bc85ad06460d6c67d8d4d19f2172467b822b1d3109361018e51129d080e44d89b3231a25e41a182271c4a398449d87291f8a399c32b80ed04be11fa066c0a9049a228c26382030a1a255c19c897d019a3f7c3028996867314344ab8fc50686089c7308f410e5238d478d898a8407228c4a08c570d0a1cd4101424d81520ce4126850d082e222a126c0a9049a104c20b88890ef61ca46f3865b1129104e4488fb112610ce612680a9082e1654263889120a61cec6f786310bd62272126c4c706723d04160824d0826125c7e2811d082a251c2f6900f129110567a0822706863c6a209ce51125509362ca8435013e093219cc227068616542638e610e5245fc31884151f8a17ac4c383431a4a089c78d40a9a00602a44d9893b067225e420990b3129d104e829873b0e8219f4347844921490ce6801893b1f7e38944a740a981520ce420c8de70825106680b89968827400c4a0872904073f3c4dc40a9a006080c0548413216624aa209c77b0e52379c24390b30cb62522054c2030b2a131c80180f309b602a449890250e7637bc31885eb127902a626d8595063e1dec21a91e30e521ccc05487771bd60d545628aab101a19ba101c59520060c8c1a182271f7e3d04160841512560c7c3bd84350e5e027c3548e3b0406091c2098946882b089c1a1832318b23984712872922fe24cc88189350df21e5a209c1b3047e17b4714440d9aca3b121f5c10902510f8e6f783131fa226b21aec7c321550c6e19a835085e7266c4c88707129d0b660a1814114e50a4613789ff02462892137c11f02422d1a129c90501422b9a0ffc3ef07d61d6200dc67b003619fa0f1c1430c12381200dc6df0035077645a908311d106460a181411181029e0c0817e8137026c05340d5868a02ec7d9870509522fa40ce80d5001a00dc08341818c1e1d0a086c0df03c5029e27486408137026c0c884bd014e266c189833509a60bcc32581810d72379c6f784b10521034e19986b0814f317404d81ff0322029c4a784211136420420c89a2814f026c0c884d3014e226c20c89a30a021bec269809b0dfd029e04d81ff0322134c053893b05b225b418e81dc814f026c0ff819101e60d043c6834304a612fc07284e30b7a40d43f7835d1ca60f8c4d1867d12da41f4247831b21162f6c053810d01a506460ff8e5109a6026c27484bd0922121425c84ea813707fc72881910136104c04d819103fe09bc2064413882a222a206c41312ad09be20684fd129909367a08323044e080c1268e3b0fe60ba42d082050b0e0d9a0f1c07b0209026e04d81910aae13540f186fb081a104c28089aa83c7135425d81ff082613ac2068471135603940f1409b8322026c26a84bb09d2) (q (ReplayFast.packedGroup 6 0x1d3e04d8a6a8e93026c465474381362e1a3a0c09b17011cce04d89888e3f026c5aa4707813624fa37fc09b13511bf604d88ea8df7026c57546f38136293a376c09b15411ba604d89ec8dcf026c51146cd8136280a360c09b145d1ac604d88b68d3f026c568441d8136107234dc09b11411a3e04d8ba48d0f026c5c9468181362472333c09b1685198604d8b248cab195432b8a048cab262c32a868316a51956323809b0caa2d542668be51f8a00f404d88ff13162d543dc8b510ce616a45a280890bd601cc5ec465581362d542668fb30caa169441280cc8caf2d445f1898a8cab17ac5a8462188d238c2271c4db0c410d76271835c8ca30bb434d856b18d5192e6918d110caa31ba137c26f0de5190663983a918dd00ce6798cdf19e233340198cf689b3191c7e28644898b024c07e916883ff089c8df8e1682f318142b291d28037048426284790852136400d81ff02f10b368f582cd1201028605089cf014a2752050c0a101462a7a129c0f304a518f6030839a8c6f3ad4705406d80da188e1fb84588c3f133486a40e181c2041a1cac5ed0729186630c88090c3e36bc30e8dd88c33179c360861f1baa188c6d8435d9a560d7469845f98c0a241a2f1c09b0ca10d7630c8cfe86ab0d741aa83c1076a36fa2edcbeb01f230ea2dfcbeb076a35aa2dac09b1575130604d88fd121613044924203917e080c47d458d8b7a03b458f89f68b0f110c3d74273813609ca254c335095102be04d80ae8ae3026c492455d81362d3a2abc87f0b2e165457f4513858e456a253c597094d140623b818889fb176c21844eb887e1c6c38e8de70d4e40dc31e44e9865606dc70b44e7822604d2271ce1519fd12f63018a0e82a301740a8425384a612f20c2cee9039e061226ac28b0fd6134e08f81231431133e74183fa84e302cc138444189861102129c0f304a50ad616d82b48313130c0c444c18986406213fc7e70b1906a608c827e816702cc0d444bf89c61e0a210c4e3084112f63a78a0a897735146c444b98ba6462a258c3bb0402199a220c5f11fc23a74220426384c605fa253c59515e112462f5848f8e3e16d2027cdeb032a069c02741dd83ba247a129c0a304a5119e522831d1fa229fa1afc46706bd07ae0f581048357089c260859d035512161d58dc688ff00e45ee446b83924642233c443030110e62b88577004101a6034821c885714dc11b442188d6119a1f9c25f03050fae9018f9282f70e3c8b187c507bd013e02783eb02f509fe2f1827e87c7028c0508ade87ab17ac500438b859e4042152c2e505490dce1688e9486d742cc32443698c1e33fc1b2c6030ebd0d8e19291de847316fc11c435d86aa133a032c66903d20194202435587620ef41df8c0680d701ac0a8433d810201ec00c4339821e3aba0f1c1e30dda0dca00ed139003a318c0b08bae866f184c67f431b8aa210120d7c3d5035e1a7a054c0a90cb5078e26b81e282670d04301813286031a041b542b5891a0ad217cc82b0c790a8624082a085eb33ec7818d7685e30bc433042f385c20d920d0c3e703410ae62648f288543180c7e590f884e7183c5ba8cfe84e3037c00c4229866a475a0bec4c902f906a61149020834f069c0d486ae84b70b1c8e3423b89ae180c22886e71fa1080e1a08250815316b40544199871e3b043dc418988521e620a3c273200904be0708f7d020d03466da80e304d2017406840b1899a138485a8db501c60bf46eb8187016e02c4087812f1aaa09a2094c49507b104960e182e51bc642ec51b818e8213027c1f940d182960662055c0df20cd02a639f86a50e7a1ab419b4003800604a432180a8800704a40548003015603444cd8109230e252a084c109112e131c4c687c3202e051c7ef873b02fe032c33e8def09ba315c71a85bd1e761014203893713020e642fd41099f7e400c4a58937131a405c7c8873b08562602068c0d10212461c4a7410989b608ea068d18701a2252419a880a81a316f411384c701a20c4c084833913ee09943d541099cc209c435b872901961b347ef40d189b60c4c2de82270f9a034416a8fd70f561adc35c81e11bce39846f783d5205e0c0c132916d0bfa3d9c10140d18b7a2c7c26d82270982382c2c8809f239610d439a81090cbe399c0db8fd704be0b0441440ab81a204a400181890156225c4bb833f024a225c263825b0822266212dc937099a0cac0c387b9023a26741b4817e824b315c34287351f9e2672055c25b0156252c4ae897704d243b44c682eb227902ae4bb9003126e1e044ce831f205a3f4409287291bd6379c55580cf0155096e26389770542252c19f9003126e096c39d9005133e038c1348db5020601fc059812e8543400c49b84c704b61cec1ae425b9bde0be471a81c31301062609480030312096c19c918284b70ae419a84c704b60a841a8859105e61ba44a842f38efe0cac2668ddd030e02d42898305098208aa12dc313066a222c17988891c3a224c0e182f90d72096a179c4cd0656061c44a811d0c0e0bd40bf86db11250ae626d82b9087225d215cc75b21a242b444e42a1898e4584374893c831304a40c48002845b0cd469f42038bce17920c4c1892006080c19c83351a7e0fc41474203925a0b7c8c141898626131c19a81890406027c2248435051e1a142c882c10e6a18d42f387e305a9080e19a81890406) (ReplayFast.packedGroup 6 0x282a1bac90305e2246a149c919143e437c57d4245899a1f4c88a41a5814a3b64272819d1022066485a8e510612000c22181a51d86118432385c306ea0a4c74b8cff1a16340c6808543070a1b3c36886950db210741f783ed1856342406284c5048a174c1198ccf19ae427a1bac37b1e4613ec3f2429380060dd401f803905250dd6323837519de023416a846b0bba480c295866c86eb000c1d185d304920314149cb2d0f6e16fa0d2c1a5061101662b78788806300c41d4839f1b8500c66de83b31b9d00ae01580590062184c64c402b8a9200aa018c0590c26312c6db83ef006101666e683b31b7500ae1c68059075230e40158d6684e33974738820b09ee0dec1d141a5814a3b644088023033213940dd819d1ca2110c3238ec105d60b9c74281ef03920a0478d829308c233fc0d18e5d1ce2082c27b837b07460dd20d1c1ef0d86068c6908ceb1a6e336c2a483fe834707bc2a181a319c6348c66981a50bae149401786930ca616143098d1f0ba634720d1c1ef199a150c0d18ced00b20e343678695037e14541bd82708347068c2a185d70a4a00bc34987250a8a0e342c2861300b233a42e98ce68d8731dc6378c7918ce31942a18059071a14947b686ce8d831044039826f191a2ec41cf803b1915192e2d4808f0f963aa4648452399fe181438d43758a46192c6688cd319ba15241c2872518ca1b0c1ba464b8c9606fc2a487c10d251ac6208841b05a507de0f781f684a70b84168825312010c5e2f68666814b029404c8648814b029435886c0814b000c05286cd0dde19fc35485ed062d1b3600180a51aa61e2a358c0a522ee1c1c162878a8abb00ec596436b986e03e477540a586d61b343998be30ab9028e05180a502f10dae1b580af0e3e1a6c04c86b1068a0c7c190835b05821f0c7dd85708e970c3c3ca834e8e3f02bc38f869b091a15c238fc0af0ae21f0c3c987a105fd1c6e5b286fd96be105c48144e3921e103c4884193863e20840c943318662138a0c9c4db03251bb637583a918311bae24283bd074e3042242c3c1077e1212374cbbb194e05ac65246a785da1a9a370c2e10f491a9e16b86be888b11146d34651811e1942348cca90d222f5a34fc39907261262348c15918e9148e1388cdd0a463342138c5270a4a3462080cad5064e02ec0c1812b04e20402347cbe3157d1a2e307860999fe180c3a545b59b3a0fbc623450d88b2483a12fc2d9027e2a3a080c25f0201138e1998a3489832e6c3048b6684bf0c9c0598fb30306097c0308f34896f130c3be44b1901e444206dc0db1e9912ae2568f4e8943123417842d385a62e240018b6d09422a4c04c8a2b063e0b443028fbb173d12865b684f300050b4e001833505c247ec5cf42b58d223d6a146c09b024628c2114c28d15da20bc51882c903a2400c583830f04510a36576868e83a3249c45181d1122e42b439786590bd60b842468e951219074649384a1119a228c3cb895302721234178890c8373123409185ef05a60ccc18684db231e074434586b90d7606e433c8601027a1a9c32c8027051a0ad429384b08943243427988a2891742cc2284479a12a1f6a1bbc12106ed11462e1864685e30b4417841938b2a064a21fc479087d0bfe2f584c30d6505e60bc89e3062627a44f082cb0c0a12820bcc9e10dd20bfc4df817913d6180c26b895302723f0c39e8e4108a227a20bcc9e9095627944f08179125d0bc6302833b0bd60dcc7dd82f10e3505e624582ff137e1ba432189ef05a205e472889de89570bfc4df86e913c2279c32189ef0b4a18142ca8d351ca23c0c0cc44a19f7624ba248c49509c510fe169812319250bfe49784f313c10a1e240843e84c3165c4f341438b2a165c52440d584c22a4a053c9ef0b3628aa04ec141028629ea04cc50d00060a1c04c809d0f1a15c437e84c70f3a1f0c1688490813b0274053409981aa0c941a280a709ca06743c8818303761ef43708099095d03561928345014e13940ce879103060474143850d1bc61b8416080d509810a1e05387bd050e11ec3b84287814e1ef427283450376143437082870bc6026612f80991e350a1e192850d050e02bc2574287814e1ef438f80f30e0a1844020834509ca067437084a1050e117c17f850d210e126a250c345014e13940ce87bd184a4534382428785fe1b8428684a1050e0b943d185790f5609fc6954287864a0a1c25744a18e3e0c9405380f30f7a442c25586e1058212dc001834509ca067428686eb094216d40e0869e8dd70c9405380f30f7a1c7c88584ab09ca1baa2dac4a1038216d43768491891a1242375c21d1ca21baa38fc0a7068a13940ce8791165911ee01b80350e090bfe2868644850f143405740a7a166029a0d3cd0917ae059463a41958f020a1c3334193863e1dec23d84350e5200a46f581a7032620340ca41d3885a41640e982ff0491195e18990148cab0ed4846409b8e3e19545368657140a143432340038136000a2fac09b0be91f0e04d88ec8a83026c2a047ab813646d23d0c09b14811e7e04d89548f3b026c48547998136297a20fc09b083d1e5e04d89288f27026c48a478d81362482212c09b0849108e04d84228f17026c508478581362cd23c1c09b16d51e0604d8b628eff026c5cb477781362e723b7c09b152d1d7e04d8b708eb7026c54447598136272a3a9c09b14f1))) (q (ReplayFast.packedGroup 6 0x12820e4c335039206fa0e5c4d70c060b8425441c98e8e28820e0d11115f906fe0e081bf16ad07063c0864316be07043c080f316ca122c53887150b2a064c5049003038b169467c41c183822d5c3c086fd0c862d920e0c349037f0cd45d491fb16c106ee4cc8b5709e629f20d7c48d122506b619a874a835325348668a86834b123448f41a38c0a0cec16382771bce1aac28986af0c760af43cc822320b90686266872d030e46b402d8eda823317b404d40eb863e1fa41a640dd890236b206bcc850b92321a05cc64306860c8c1138f4101d602e4123820503fe09b205cc3430c860c8c07586cb1e82400c04780b9034a13ec1138309237a00447858085034102e67a080eb000602e480186cb011e089c1918fbf06860924108820504da09ac1fc80dd01ae0c2408a8119034506960018fbf0b42162c2c48f090d1a03f40d481a38ff60072075c22701d506867a08227064610347dc87d0832f2d942798a8a82e3085c2c0416d8dd612143768c0e829b01fc7d2411f8c061b92075c34301ca07aa073c25f05b22da204ac66b0115015e02b85970b2a2a7a02bc2d30b362a8a02ac55120d9010e458891b1c3e243a011c54703b5005620280430046001400a8345068e0cb418282fd0606029400184e50886038c0cb819901ce03ac7608401030e12cc23781ed08d20dec02a8e97023e07bc04a8c6b18c231bc6368c6705ce015c14081c90d26319429381be812b02542d1411f811a0bac35f40958392432c15440559d82061c23880e30006047c0018ec1030e1ac4865846906f60014004841100aa0e8c320847f04dd0156234837b0006174c7ab8507018a025410b8054823f17f43db8293023e05344568c4d1169053670f8bdf05720a3c47488fb013e424208fc8af242e244a075c015032e4592073c015032e459400a8043007a011401b819701c600141a2834709ca110c20084b308de07b402a4043802a0c0c07580e7008503ae05284e508160f9c3b540e7802a0d140d680e708c608aa073c4e5002a065c0d6842d08de029437180eb068e07b40cc8e7901c602241a284431d6a015602a85fd08e2000c32380e7023e0e8a073c00301ce047e2e98b2d0e560a4a073c5c301ce338c6908d1d17a2344461785470a31039e1c386d10db2170c5968422802b0054408801509ca0684205404381ce1f840d6403389aa134c4fd4015802a029427284431ca242d40ce81991d861184019864300860ca438585a905ce0b546868d031a020e7c7f3404388e204e401180050616000c0218327023e1edc1c682f10d46244c47a8e1111d1047e193828108e204e4185800319fe047c1758299052e0a540d18e5d0aa641b208fc0c51e4602548308e97066a0d3c61586bb01f2207204ac0c519de094c617839f1859010e001808f05ce0b542db86c10c9500ce23881390006191c04c832106460d642d280330d6202540e84033811e168c6358c7718ea171c6a340318136047c146402b923628845c88fb1173100567d3814d029604e40d280a50006139420284011bb6038c07380ef035a12cc25590e9048a06642388461002a00ac0468379006200cc1d18e791c8608bc0fb856b0c8100ce1ad8e9719dd00c617582e9045e0702015c0a5034a3e9c0a5814d09ca376c2028401096612ac0cc8461002a03bc874823301c6039c12281ad060e071402181af0066378c3d1808f0f1e00ac2d18cff18f2184c639402b83de029420284e5080212ac230814b035a008c0cc80ef01c6376c0a6844304e2158410e8021235a00ec28a8d51006206f434986970e4a1b240154095881e0e32019c4e51bb6101407790e9014a1004255814b035a0714238819901c6039c1228139060e0b9c117816d0baa025401983a300de11fc2f3800302e219d46f781bb082237dc1c241bb9bee0bc2019c1ef00060dd4596820b006505b6052840503320b9c117814b035a071427284010956118423880e301ce09140a681bb1e1a0aa423f816c837706ec1d18522835f0714110875d100e1ce42db4043838a0b041ad8221100e0b5200ace73080a038c073824501de43a40d683070006005404685810c86174c1758043035e16a416b864b19fa2f344258071155d06be5e381cb21b50056238840501de43a40d681c51ce6038c073824502720c1c0018cff07fe190c2e9856f0f9a092c02181bb035e397404f82190bca0b042f3801508d612bc8308bb3082204845c144af942e104450a446b866a1da48fd841d8c0a283200ac375071a2ecc17881210992005448942f1916a0bc445643ff880a03bc87481ad038a038c073824507fd05b609c8003023a1c440b68b2d0cee074435d835309c50ffe73986470eca378c28884c507fe2ecc35887ca87ff168c63442938f6e244417f891e80871c4402141bba35a3df20d2c0a509ca0c2485a8ed9033a06ec0cc80e7102204e40a58245034a0a4c3218ddb1d860dfc238835b0382141c8de84fb0b41070605286431ca2000c257808d22f616040e583a306ea0704563841715810a4e05290b51db213940ce80e7048a069409c81990c860ffc169829300063b0c238841b07190ffe05290b51db213940ce80e7048a069432181390332000c1ff81d11d8611c4207837487ff029485a8ed909ca067407382450c86169406288110aba1caa1c6c90505e2247a1c2ca2505e2) (q (ReplayFast.packedGroup 6 0x16b418e8225109a097412a82f487170d240a2864681530e344e4876f0152292c51e8145153238042e587290e5e296c6f3865912a229d43028fc307162a5407284710faa0c021c6c76f028a2a64266810b151a04340e240a9828a1dbc0548a5b01720e2453f40a9947a051454c80a914e905163b781451496400c4e4817d0c8629fa0a2c76f0c8629fc0a28a8c86a30a54315417d89960cd4546817d07e20d421c4c33515321ec45464333866644421c3c31f063a05e21c2c28b03a10de6182912f0fb10dd617782971a2501de1ce807686e30e7420f436f873a10921acc39d08450d561ce8370869b0e74748434b873a0e2200fc3b9003d0c6e1dd801e862f0edc00f407580ea007a186c411003d0c1e244801e8603124c00f42f98836007a178c3b5003d0bbe1d9801e85bf0efc00f42d9875a007a167c3ab003d0b361d4801e857b0e9c00f42bb874a007a15cc3a1003d0ade1cf801e853f0f0c00f42998782007a14bc3bd003d0a562b4801e8517159400f414388ee050a019c03305150a361d98f6084eb3e7423c427186520fca013c0270ca9008e028802284df133439680371bf109b61d8801e84c7018c1f441a38a5e447a027c04f093a18d40d1872884a3181c0bf41898c1e02640a982ba80e701cc00f414384a206242f584c305de1b7c7fc40d58286035212fc00b02d1095e2a882058c460e6a051c2050145094e1708910848b01fc03c8018812b017404a423984ea41d20b1c16302d705ac0af8cb28457157c2a980ce843b212c00f420b80060b5435f41fd86aa0f8400f41eb8d6a188c27e41c98c46483a0e2c40f003d070651c8133157d06fe1a091e6837708542c041b38e560b4c0d4ccf90b9233da0cbccf90b8e33ea009c01319f10656311849882db0fb416941498e4e0c6c2bd406980d20b0a0a3c60306c104f609e82e305be0b3c4c6413d8dc207f209dc7b70f7503fe1ef816d003d03462da83ed1885033e1ee83a3003d02ee1b7801e812315c4048879d1fc61a6a048c4db014a1d22027c33b05f1010e16d84810c06135c275402b867608aa00fc02b00862df400f81c917c62662015c04f012200ac00f81c9000643345c88c571236122c3218b988123024400f81c9017626940e08fce817707ac048c02b003e06a40e4402b8056024400f81c917c6094a015c04f0122254c09c867f0cee007c0e48643037e0b4405d848b005604845ae40bb803e07245f18b9881231a1439a801f1fca0722027c01f03921bfc5f1877e803f010c00f8b7b009e02ec487800301222c6471b804320b62bbc19584cd1d0a061c2388b7d023a17ac11581be8177007c021809116322dec422804f099a400c57782251c6e39f4263831d0b36051c3948b7f1bd6379c5be8003016217ac53e8e0f056e2b1455590ab0b6216bc11c8399027a04ec06785ff0292042c59b40919ca2007c02181ba803f007c0488099032e26aa048c643009f126c13f8cf4803f013c021874101321d6c00f82810bea0c940df8091017602cc37f870507e604fc06f80ff00f223e465140918d0e16542e181c4803f013c33386870b86165474487290e5e1aa418b831901221a0406881950366007c12240d180861d046f380990eb6414c3304091809e105c343404f809e087404880d1041639f48bf88f720062b72122c5a5048903463948091043a114404c804f0b8603444628a65200617b42d280cc8123114404c8003012207ac542409188a2000c10e80990122400c0f588c481231144048800317ca027c04c8fc5009e170c2d282570e621a840f58a87148e17ac18e8d3320760a7c3b18a5684af39f431885eb15f909162d48fe71a65087620b804f08a2026454281c10417024431885eb1721070639480d19bce0872027c591009e400c19580d101323f142ca8919150a46345908343044e3d0434c8c5909d23c6c82440d1808616545bd404f8b2a165c57d40438086034417b804e8087010c19a81c081a3010c06888e5048a23141058918848b034402188e51ca223c42438918839716ac00a4043808606fa048c4c3098e2e42021c0910086072400180d10f9e1adc6f38fc302fe1b6c12240918006072c59f84c7037e0b247f387f48087010c0df85050d7219f404841cb866a072c001847d0d7237bc12b91c51509095e18684db01a606fa0e5c0d104c60c34140833504be072c0e484cd092e06fc72c876d00061f3c1648277058a1e4435b8b231e9a095c2fe84be8397132c79491771349010e0688043113237ec48d404381a223dc44c81cb048a034419a83490db6010a0e5c0d10626072c0bf418d85363a3a068c18d04da000c19a82e123f62a1c5c8874b01a22bf20c6c18d048909b619a826d134e1ed45ca426d8626072c57689a484bf06fc165832f23f61dfa122c335048a47ec4d28253837e13cc543424586922ea2115c2d10c0a0dcc821871d093a43ba111c49d09a1087680b81be81234574027c34b0d7237bc8568b9080530c4c19a834f0d6e379c82884db1bd6438c33886b91bde19f48fd866f09963e3c6fb8e1d214a14742f480290602013c09e813b012218042c284f48417120c0df40a39156028c4ff420587c6237a0ffc01d000507de16688d483db22e446d88d1087e23520f5c4f3037d07260e489c7037e13cc49c41c9837e24e451081c9142a1b9c4a981db8272) (ReplayFast.packedGroup 6 0xb4430281891f821ee439e830105163a4a130c261058507de8f581f68587026409e8cee85733a84686428385da0ef2130c09905d5095e07e83fd0baa06ca129c2f9061a0b4a112c72b0221087e15c801f05b234420f8cd05179a007c68040ab9b56191a049c11904c101b6294852b0aea15dc27b80930c8a0b4c18681d103e209b41f682f1056e347c0368217183613bc08280ab04ad01b6322830d03a209b41f682b71a3e02ec0368003044a36cc1688b7280db0bc41368c1b043e13bc0368104844b01e46948a1d1a1107c62968cf0835b2f3c1678d1081d70bc45eb40d386822a92058c5c70161024e2bb81c501260bd404980d30aee0714297852d0a5203ac0d68111000607142b183010c6607c41708d7b1ae20bc410b8bf483e32ce405583b7142e07c476b822483e3285c58d8ab31e6d06b60758577038a14bc29685290a5608cc66c8d330c52345a075c09301a615dc0e2852f0a5a165c6668111200603ac50b80031aa62f8c2858cf081d7000c80182e1066a03ac8888a2482230b1c578409381a615dc0e2852f0a5a14a429585752166044432281ad0126171c2ab83070bd636346bf8d9909de0adc1d78d848127137404984cd0f9218840018d3503e2085c082862300f507c63cd85f307e9024e049879b0006023c1488ca105061eca049c21705ca041c082808f0006024c3488ef5018d06b606985290aea13e427b80b90b82065a088c0d3216615dc0e28111151e1d5c001411189ee13ec3bc40d38aee071417c856301a60444459891f060e17ac7e7872f0cb2189c30289048223026406dc8c709b6247c0018fe31209034e0e282f91222247c18385eb215a1cbc32c862d04a6000a05bc07b0b8e35f41788bf6816335f415b8d8280f701ec15b82cf181101ee6dc82f11825004606982c901b602c485984cd1f6600445808ae1149a3ff456c401181a6036c2668fb30162170c2d28ebd09be38fc05b90b31eaa16a400880fd01be13fc24c8113022206b403d860f07f606d40f891cd087107c61618012836b3b7c83186b5019d06b60f78363036904465a48a6910622c2a03dca3f15962ad455483151041004626680b10b86034c7aa810502220044055807b00c239ac1d8411181a613347aa8ebd020a000c06d8fb30162170c2d28325216638fc27f8499022235041eb83630026333438c8f6306120d5c0f88a3f03122ae206dcebd0ec6039424c810d1a820edc17440d388a202c605881ad0006034c3218b8b09422d6a069c4cd01a64354095812d016206b4001813901b6190c540813f16b50a26821849d091d034e0d680b101a6000c24680b1035a190c1d68b3d024600ac5ad40d38c862e2a058c003062602c40dc8b291ca202a426d80d316dd06e658b800281630b242668fb300060b8419a80f305122b8458181b901622932164c3b707823af2144c6f508ea0cb20d6c289153a02645c784cd1f662c240018b77059206b2144cba3099a3ecc584800305122e3c0c481728513136c079830f03720b8404d870f076e16ac75e80df051106b60d682d28783043424c43b987722f3c1778bd487730a641dc43bf976e0b345da43bd877a0bc41778c0087770eec5e643bd97f60a646cd43bb85e234021dcc2f11a290ede266810a876b37ac58a43b3824a28e45768a3e876316041d243ad967a17bc5c543ab8c0640147e48626865b215c5cd426184c236ec1678c0a84c30bc419640d18b6a0fc40684179813e1caa053c0a702f2166413043a9894e2be42cb859b05a50c5e5ea831717a50e9e7ce8f4b020d097e07e825e84b309641bacd7905e22fc2149c37505250e961d28d15056e34721d2c2ef059a34421d1c0a507450d46180835087471e2c38384f30eb10e863c2874f09e61cca027c6050bda0c64027439f891a00aa1cec08f0b5231e21cdc06704ad0896112861485eb0bd43a1438d866a47ea1c5c11723710e2668182cf17990c5e18b8bce85732f4415c8bce86ef33fc687861d0c36349a1b8cc0d056e305a196c2b718290c760798b2d22a22eaa12cc2df04da2fb2011c5850046151c12c85b285ef3a941b842939a2a09b469341a5834a181414942f58f060b2c19791fb0eed0b1e0018b1715fd0afe60f82cf1b990a2634f840484ff177c13f8da3089636b213fc447088905de188817684ef2f3468281611949097647a88a911e60ddc46e425b824a231c4528377117505f613f87ab0b52126c695415d82421402092c145024a29fa094c38f02510516546876f0152232419a895105c23a344e484cd20be2a543dc830c80b7016c05488c9147a049453f895100e20b741758bea80b7057454684c7028a02a451e812514fe254416e833502fa145c1ca865713920ca42c889db0baa018402d88ce82bb2a340928a7f0626051451e80a911921dbc2d5815d12a2023416e870f05ee135c5258a950b7a0cac24a91a90d7a276a12ac495011a2f2a0aec12514fe05f44e441458c8e049605488c9028a049454c41458c861dba092c417151902a60548a6714ea09dc19d8145153204945258597062a0e5481f82c70c0a1aa43568659057e0a2474a815d12a104963b79003139205141c48a7f0172296c26580a914ce096c53a40a9828a2a643b780a9071629fc6f182e50d960cb453a8a5b0c0a196c39d873f1bde1a9412a8a4b2006049426589c884ab)))) (q (q (ReplayFast.packedGroup 6 0x95c083400d84d6037c0e4400b81be0aec135800b0966044c2868400801739e406c82bb04d60714005803701fa003435a820b0365002e73c810700161ad424c80cf0c4212fa08bc0d901be09ac0e2812f0032045c0c3811b02261ad473c82bb0226033c105c6211d15046e0e280df030e04bc08b80d900320aec13581d30a76065420080cf0966160408d81c304260c0c70d820a83a7074c24c418781fa092c29d81bb036504be004812e822f037c06c826b038a003400c81170d6a0b1c17785811e8a061c05b8092830f061c41440939c5e024a177c275019d0b1e07e824b1f1214ec1d241c5a12a07142e98cf705de33c2148cf47072e019a0e2d0950389081676a819c838b07143fb8109074907163fb81c50b49019e0338204838b191c08483e9057609ac656816b01720fcc184845b07fe04142038efd07ea14c400182c7011e071463982ef192e184c64a41c58062071414843ff81be08121fac0610c7a022c3118e2a87d342541f48292803f0c5c693801f1a290de617e837887e70a8c70143e98ba61fdc08442659e921c0c08240ab84ca02aa1ecc2bd07460f641c1846908c9044612581108097012c67883ed19f10f8e1b786c70ded069612581a481770f6c05d4333915e0ccc45a43e1865e1d1a1efc217052502ae68982b71a35013e055804e8023004402743b7876e013a094c129009d060e0c1804e87871f5c027425584aa013a1e0c7d5009d09be137804e877b3b0c02740b98172013a1ddcead009d06860d0804e8763124402743ad8f92013a1d1cfeb009d0e86255804e86ff187c02741998332013a1b3c413009d0d8e385804e86bf1ee4027434b8a22013a1a1cfc5009d0cb65f2804e8613400c02742f78e42013a179c72d009d0b7e380804e85ab3d0c02742bd89ba013a15dc4ed009d0a2624a804e84ff137c027427789c2013a139c643009d09b6278804e84d713bc0274267899a013a132c2bd04da3442118c2df1ba108ae78380ce841308c4267404b81e633346788bcb0096337a0fac1f505e20bbc61041f59b860a6460641e1809e00f40878d550f72133406441df8e560a420dbcc8f01a20a420c3c2e50c8d059e27384b48087013c0b39003030e0cac4ed8043044e3c5427b832b1bfe08aa0c3c673043d059e021832b044e059c37c85e10612099c1328225214610120b3c04f04d6010c0ef87730656059c2d483fb036e04d439b41699d0a013a0b3c1e102de1b141048c4902ce1752021c00300860b9c16a818703ea09ac13b8169009e125c2c68e5a84d7010c3234253a012013a0c3c04f065613340c3804f2006010c17382d5092e0474129849502fe16a40018d0d072a0bcc3d3425380860b9c16a81f50656089c1bf83ba83eb013c801832b099a07d428d818683eb013c11280432006094c24a817f05ce0b540fa4253809e1dcc801822711ae0224135858d1be5089675e804e843f013c195900883eb183c3018d7683c705fc0a9860f04fd06463018191198105ae129822501b501be037816a82fb39640274043809e0d0c5f280b51e823f14195822705d205f402784971f8a04740fa900300061dd41b383f9043e05fc0f1804314c5078e02784970eea0d9c1fc821f200605fc2d581f50006078c092421f809e133426e876d096907d67a082e9068631640278be5016a0d0c7e2832b044e05f634c82f682131604036857a8203164c2cb81bc8177087c5e98d1b0576344a057c7f71eb9029602f8718812307d48829118809f192405d80a50f3e1d4c027874f067618141688125014a02bc04885eb17c612341d1828902021bca05dc00306960e8c279875f0c9202bc04884f30f06131c13983250bd612340be81010df60cb42cd87290e5e1cc441d86df0da602ec084417d84e602941d0817d238a20ec394434b89e62f8c3af432d8df639f43c143159f7a0c5218ccf45054700ec15143159c9e43b407f430f8cd2163c2024307856e2f0a0b5cbbb1dba09da057c0af0bc5058607c8c3d02c2309a021c3190bda010a037c06f02d609da17bc77303be006217ac2f706950b6661b83ef1a310b0e2998eb285530dec0674225838a094c0e841a58f520892088c4bb0a1e04420c9c14703a2190c0484147828e036c264831f0b2a383c825872f0dbe1ca46f3819323c6128c32d8003120e17ac24681210875064e0c9833b22e5064e4778e511181051e06d831f20961ca46f385c30b5616b40c981a506c2051c3078fc3058623bc8ca88c0834b16ac06d8091033207120c9c0db0682064a06dc0db034a244404889050006254c09c84a1123d06960018349034a2412151c041020d05de8b3809f214a1a1439a81c3064e1b148588fcf1bee179c15482a3023a0b0422b81771225076e47481db11c60cd43a388e083b723a40ed88bb11c2136c16c41db8122254c47081db111d0b667f1888e8593183c0a38cfe839b3d2c0e6418ba35a062a0c1c49506bd042621e8437023a129408481828587239c2d28d348313024404c8fc5023a000c0c482c30bd60e7c46042c38122000c0c4864303a23f140958be501321334190813306c21ee4386828b058606dc1cc82c7011a160406742c786420b946f181c3031e3c347e942c3812213343dc910b0b4a2b6c4738e5b1a5e16040368e310af615343a641898122000c32181d10132232448384db099a) (q (ReplayFast.packedGroup 6 0x10a40908123026e2702097c9131caa23ea08cc24b0231046e06d859b03b5046625d81da814344444eb402d814200b2022c38f01fe0f6c02287c4822f0d1c11381ab1f063c6406081e480ef01dc16782991a39044e18f8882821304844e0409d813a2ddc09f8a9c80470fb46b08d9f0046317a080c11d04a503ae020804505e502c605882cf05e2330a06ac26701a9037e1a2815281ab0d0c19286730315034e1f68cc4817f0c8c0428215042e07147e9405780ae0b3c14c8da4812b0efc04a82cf193102de13f8400812b0a641df4075812a0df4069845f017e02dc04a8f2f1c8611c477a909500f601d41758273165a092c4734075808a390c1b68f2301aa09cc03a85a91d520e1415f40758b52098403a8cd71d4215ac1b5895880eb0efc039807512c611044ac40d5827a0e22069c09510ca0df205fcf9d012902de04a8f2f1f3a041a04ac095019e117c05b826902a5025605b8eff006a106404a845f074902de73d80cf08be05fc204860303e902c61838bc0811f034c45c407797aa0b345e8405797fa0b34600404f820a040c0308786809b2af45658b05147501262c485a6805f3ac40e285d4804f06b415b82f117dd009603083af1d610046144804f002202141eb80250b52009c2e48d94804f3a84001856705c6170c32390b3072a034c378402580220f4c042804f0512060c012826b04e616a4176824d004e35d43d38ea10bd62d343178240804f093417685a901e6009c09185ef1922368404783ed07c60c240c28d4e804f16a42f680f31b42147c1f6836f0d8e0d52012c18301360b6c0088085023216a41e9804f05d205b46d04011816e000c0278289020e0414012802f004e023c01e80bf04ce00441848261030a0124666805701aa07cc0a08cab1ed6171c65b4049811e09842d4811901aa050465c4027805e009405b8003009e0a24079804d009200c401380f318fe0f141e88f1719e6321429f8ccc809b009408280b7009e17240cb80b119ed00be01280b70006013c1448077009a03341a18105032e02c401740cd85da033206bc5a902322ee203bc025020a041c05b8003009e0a24047803d017e099c008830904c201dc2d4811901aa05045e240778b8e037c5fb4025804a2f2a026c04900622eb2017cbaf17e617240184025804a05340178105011e04d40898267061206d2017c025016e000c027828918d20594677821303520124018402583de02dc001804f051233340178025009200c463440258a42009408280f3032e0ff4679804d00ee198c7258695037a16641a681a907a233c2025cca302b231a2017c02f020a041c05b8003051200f405f80d701d6057c6778cfd0352083424f804a81d70a2405f85a91971037e15d80ea81af023c1848289002205d4001804f01e608a42d483a9069602741b2860f19910126079817500220d0c1848229075100be0f78105020e02dc0278289009202dc0278ccd005e026c1428c68805f009408280f3032e0ff4679804d00ee198c7258695005e035c32683d118fd01260f780f3011e00f405f81350226099c08c8ccd004a040434b866500ee012402686b5196103361268bcc816f2f2c13985c3009e03cc05b83d10af20bb412680271ad502de05b808f020a041c15d803d04ce03ac2ea40b78b86013c07980b7175e009c63f83c507a23204642853f1f6a333205bcbcb030609cc0b28e0c809f033405b804f01be191a05bc04f020e00f40828273021217542bc82ed016d042615d808f04ce03ae1fc8166819b060c066804f051242cc07540cd809e0b9c0d340b7849a3422027c3d707a602dc1e983d7079a0a240798d911b02316c2a085c3009d02de2d4808501fa365c75080f31af6364461f85670519013e0668003009e0424734808f002202dc1ca4109823235ec6c88d8101ae316c5098be681bf16a40018289216634cc1ca80df01d7054c34840df820e00f40478ecb002202de0a08cb48163039474c407b816e02c4739807a816f02c405b8c13059a307205bc299059e372a058c0eb1a2e0a7405b80b1072e037c3128e79000639cc64f8159198d037e7398230816f02c46048e73183902c614c8c0901620a5c60d40b1853a117c73c86910005029e01a8eb5043e3bea04bc37105e20b3c6de408b874e0a4c055808b01271544084408b8526000c18085d306ea0e8413985d1077a01842a888230a120894262811080db274c8668abe80cf1534084401f838a092a009c317003e0c6c14f8d12801b0934141400b801604140818405006a3e6c006858100da0522006c00b020a0aec2038103012e00d40e2800d018e101408280610576101c0818097006a0064045801300ce071c24c845f04fa06c2033c2bb2176074c0cf845f02a5004e0828103006a1014030808b002642ec3238de3011d004e0e1808e801b0714009800b080a041403082bb080e040c04b803500323bf41db84d90b521a7408783fb093206c429e81cd040e0abc0b9400b801a002c01fc3a70749002e18c800b09b204242a9858101b2039408b800d01c6071403380a70162027c07e80c7016e024c01f82d304320b0417283a9103e0a3a058c72b01620b4a033c00b0c42136408b800d0006071403d8d3501fa1c240b883eb054e077c0db86171941003613586b50016045c06c826b038a0e6c03384f7001a00241c084d9018e) (ReplayFast.packedGroup 6 0xfc13580a90682002413380030ba2009476080cb079e06140088aab1bd61adc189834e8023041c00182c11882097c374400980f2016400581990ba204a2000c05904fe09b40058001079600fc001835f04e604342e98011076e061419a8029001200642b9856d0ba2376c010856308e200bc16e804b0bce0fec2fe804d862608d2025c00305ba18b4391865f21b900be005810d04fe09b401480090032016400085730ada17441e58ddb0042174c00883b707ae041c04f8105019615e42b1847104e60d7c001803f009a0ecc1a08fdf155617f434483fb0cfa179c036844907562762004c00b04fe09b400083d7020e0d7c0018865007a012a000c27f04da00a402c800b06be01e4086800100120204070822b00fe00bc8d2402984fe002c06c83e722520412000c05904fe09b4005802900fe02141e68755000200942e780a500b2170c00580f306b21b54392807900a631546978d1519ce34741f6805080a731440298cf280030164005827f04da00a403f83cd00f20fe407e85d50122022c000846c8123016401483f90baa09fc03f80fd001609b41e68755010a09cc1af8079000600fc0488149209a03c467f87f91d1e01343098196812301e4000c23319e201642e1800b01e60d6436b8e4b185200043278d1c811701642e1800b01e609fc13683cd00f2022c1198d191a46000461b408b80b209fc136800b079a1d54042827306be01e4001803f209a03c43fc8e8f05b2013203fc079001604141fb83dc8053002c086801900b209fc139826d000640d401480b70baa0f341c8810700fe031c236810b011607a416b82ed01220ae2045c27f04da002c05b83cd01ea016203fc16f0b3e1674104402984fe0164005810d003209cc136835f00f2000c01f85cf00220edc56b822b010a01fc06383870e56013440982e304820e34014407f84e609fc19384b5047a10bc175853880f30164005827f021a0a8c29d8ebb070614b429985d500f209b41e98011020a041c1db80d907f200640638f2717c101e6151800b070614b41358079071e0f6203cc2a3070613ec27b860b04d614b475d835c80b301640058289071e06641e083a31ede039478140598c8e00fc0a9807f0116016404e83690c1e02cc65d8079097a02bc04f80ad0496047a059c003007e039c3d78079097a180c05c809f015a064c372409d8c1e0164001803f0a7602740598cff017300fc00180e702f201e2059c53b0c1e32ec03c809f0e5602be301857c813b183c169809d06ca034c69a408b801601fc042827f0b4a3c343fb8cad015e02e405987f90c16353419e802501fa022c13c819f047e14d41ab85a11e5a0f3430c408b80160214174816480ff01641b48107013e183c67f8079897a000c21a859517c6130202cc00b021a09fc1338309075a042c2d28010807f42cc02c84ad04ee002c07982691b6a038c85a83c3080602141e783c91cd2037c01f83cd0c8e31ac2e183590dae392c67a8d070866340202cc00b06be09a46da80e3216a021406f803f19dd013e0148ace807f04f438b8152805f424c2ea4025820a002c31f82f68017022c027803f033601e4135802500b20994017800a80b3066c02781a101160714001826b007e065408180251dfa01fc22f8059018e002c2ea820f1046370405f813508ae33fc6278171161a2c4470f89f0826b022c0cd804f038a00fc13580250016175410b8cee80b3066c02781a1048a022c0a681c504d604d425a83e5007e009477e8079021616a400583fb00b217520d0c19b011609ac01f813501b20f9c01284068337068401f81050352022a01fc08b033600fc033800a83370e9c1d2819b035a066c027821504e6174c1d381a483370e9c013404f834e160402781ab033606b607e88ce8337069c2c081ab04e6174c1d3819b007206920d5c3a7004e013e04581a7009e06a6135839a834f022c1358499074e0e94311804e83430e9c1dc4135857a04d20cfc60f1d1e18220cbcd1507de30ca0c9c53b0586092a028c54b00a20bd201ac009006a09ba0c5c45f0521061e0c988ac82bb126405d41278246049c49540a984e6061c054833b14dd056e301823b0286056c7dd40a984e6061c0ae8a81057a0eb44e284cb0116252c0c587290e5e379c36f80a90bd61234090843b0946113a0c5c273030e057454082bd075a27147e78a7e82bb09cc0c390050e761b744a5818b138a057453f418b84e6061c802873b1bde0c242334187837202a20abcccb03de055c66b81ef1996061c8788404819b07bc12680cd00e2192a0c3c5d119ad012e0258bca82670e34099402981522e2c516887b05ba00a2048c1ef05da02420c2c13301521a0c5c5413397c6286c09989c481bf037c17541838c06300a02bc0ff0512015a0bac55905ca05d44ff8a0b058a28920bacd5317c62d1a0b9c077053a0ee20b8c2b3056105b601380930771059e301863882cb0c8c1bc835a82bf17b41ea412f825e22d20acc1a1006e1d7446b8f468087109c021414d885a126209ac499011503d6139810701ea0b9c11040f583aa004429d81fc80670f341e983d7051211c42e1824d029a05fc28d8bc902a204fc0c18c2b1a060bcc6358ca501ea112c0198135028205120a6c3d307ae170c079813e829303c4849860a827f30ac683828d1a0104de48980db03b6097470888b4826b))) (q (q (ReplayFast.packedGroup 6 0x9ac2e98427018a1ea4023872a807f000413980030036006406d800501de00a4135804f0ba600fa027ce730736087201fc00100360064014856305120f440bf80d1011e444c0ab402f851219aa014c0010555008e00085f88043000479e401b800a39440008273003600142de8021044e008c86191dd010e2a6c6fe824b05da174c0b785830bb20dda011c023005212e40e240298046001401085bd1e720ef41398005027a006c1e3838f0afe07c484b82ec8047000c13982eb02a601ba010c001004600a40fe80050b7a09fc001802f00421d147ce402f80020c04240918b02fd00860028473000600a4011802104e600bc1c78399007e09c4027403f85da0b5c6d4829917fd00be00284730006008c01481fd1ee609cc01780ed009e09c416b803e809f00040fe8f7317a630c46938cd5040200b201fc00102fe0bb46d48bff1a96311410080f903d900be00285bd05ed00a6000808d00460084001838f02fe001479c81490902180c6c74021800200142de8020804700142de83bd0002008c1e7808c80470f1c12c80010ba60f1c0018273071e05fc240803f000604447bf81a30cd6007200dc0050b7a006c2a883bc8037000400285bd0036156c010c0ff080a10ac046401b800209cc00d80050b7a09fc01084011e220bac09e81e2804300041398503072202340fe921105d6186200dce51000b09cc001800500361a3c170918280370b8c8c140058042001417083530d76196435b8de704c20cd400d82eb004602840149111083900a61a8863b071e072a011c00102fe183c25e80dc804300141308a19000a09844e982e300361234002826113e6274c17583151ac6281a00dc001000a09840118021126e274c00d807105c628644f985eb054209540bf402380060004010801b17c62c7419f831f170642a433d830d1bce0a2420a40218006000400d802102fe0a2403982548043417c001401b8002000c0028261004200040028261066a008c00d88a6804700041888003066a00641a786b91c7a036a010c8af122604842f5839f1201006e25b88b4803300040fb400584e60012003c289075e1d4406740058036008400180190046013c0248007005200142e881e9005d012600080cd0ca100be00080230032000c00d802103f600bc0248650809f00040118019000e00a4001801b00420bb400281e90ba207ec017804982fe0a2411783b8800b0004002869f01822cb441c80db0706033c2e6872a8047000400c8471000e000c00d802104fe099c0be87ad017a02d408e85d100460b04176842702561a7c067807707060a2427d817f086212d40df83f91756013a011c0070b9e174400d817d016a099c3d6832b0032000c0108023084e1a7c067853b055a0922011c001004216a416b87ed17561efa00cc0070042174400d81fd04ea000400380210ba203fc3348003231605fc0fd802e800f00040108023009206640b483bd05ee099c00391db02620062025c00105d604f43078153030601c40c84049800209cc0118003051205fc024802f83820cd401783b5216d01260108049005201940fd40498002008c144817f04e6000c13f83cb080a3b8403180490096013e000805b15da230a024c00100460f2c202827f1dc2018c1448273009200bc000817f0006012e0a08ca28093000c0108e208047000401180490052006c13f857f038a14bc12583a1214d008e0008049061e00a4001801b0042170c77c84990afe3c4c297859f00f6012c389845508ba09cc13584bf05d6055c85782d71756008c06d404b805201247898021004d012600d802100920ee403a8273000639e411786a6809300840fe837d0002001c17b4029804213dc2dc804900520aa41cb8172809300042dc84f70042093c07d8007070500a6000827f0a9e154420084051dc212cc00382631e8a057200dc0010042006c2dc80f100aa1754202856d000e3d14013401b84e60004010827f005207142e985cf003607f429980490706001c203401b8002000c010826b00a20a240bf804b063a04dc12d80db00360cca025c00104fe0dfc194910b08a500a60008021000609fc025826b009e2b6c062913f03d2014421383e7214e17445d581fb005101461768024809f000459680db19f20fc4614404b8002000c010804b00a6013c18e811b19f1013e00080031f160144096812b009e05fc3e3806b02c633bc14d848100022fc40b0811880a7000417685a905ae35d42ed8ea880a33e2c096817b009f39e412c404b800200fe11280c4805f016c51c8331222100a600088b911aa12c446d4025800216a416b8d7517d63a840388ea8804300048d4808d004a0084139817f00520f3420280a5000600bc01f905f038100fe000808d07ae07e2017c001011a46a401483cd04e60094010817f00060f5c20283bb07ce0294017916919460504176837f031a0eca017c0012352023401483cd07a6000420285cf0e56441c06d4029800200a40468393153646a48838001011a00a44378393153646a417b800101b6173c3954029800246a416f402580022f24046805d02a2021c1c782890fb900861448a90803301ac0ff40118002005c020844c80170004097889c80130d041d8400180120164000826700f2002c001803f04e609ac054801103fa02140c2800305c21a0c099804e8023002c02c82730002) (ReplayFast.packedGroup 6 0x46e414485ba800b00140124009801200a41a18007024a12340108010800b002401480330686001c092848d00420004144800500230e540088c9c800b01340038029004246e41908001000a00ec23f827b004e1832002c005000e01348dc8001051200cc0238061084215540048007024a12340148343003e01942e24033800e000401b805d0786003a010c0210002009442185d9242204a2012c60f0043001c0078001051216ec003800107160082007c7af0012059a000c043005200941a1832d08f600046f1806d05ca003c02f80330436070c01e403380e601a40c740258012001c092802d003f00240038be30065001e00f80290132001a00fc0290e2e02642628025006a01c401c804b003e00fa025cd87005100d60128029068a020c6f1802503de00a438b8099098a0d1401a803f06460d6c0ba804b140227e4108802906463afc123805502960bec029403f8052026401f805100d630d2012c0290e2e010c75f805d007621947288129004a066200ac07700ce005200dc26706bd0026017800300121a0c0294007800e006a03bc0070125000600080d480eb001c06b4067800e019a039c007037501c600088d6805b0be4016406f80e600b2036c0011e3d01ae00080a28063001c0184069800e0faa032c0070fed0176000823680b700040a740598002468202ac27f0ecd014e000817e80a3001c412404f965a00b2026c0011791012e7d8802c8093000475a40478002021a021c001011900fe00385a4807b00040614035800e026a019c007139900b6000802f000600cc24083610012001c0008035005207440a38033114a099c0164035800e000401481d1028e000c019848d013222d2019c007000200a400180db03a2131c2ca8147006622d42f586310e5e19641b981868067001c00080db03a2165401484c7005e000c13380990686062408e8ea90c621cbc32c816905120d841438202805f001c000816a805b11c40b4402b800e05b2014c0070c8d001600281d6804f0a2411c4025800a3a62011c2891ced00861448eec803300144ee400d800a2b4a005c0050b01001e00080030046099c0068273000e2d64010817f06be002c01a88d70112018446783630749002e13f800104e6008c1338003001a001c00c8b59004205fc1af80730bd609b40058bd908b21a7c2fd85a88043056c0108142804700341398023000e2632011c00d04e6001c5038be316b100861858100801b001c006800300422c5c50640218032000c00382b50ec22d9a006c00300020b84189800d04fe0064133826d08e2001c1448073066a0c4c170834923f619e408e837f05ce197459940198002001c44a82730f6e240419a91fb120d00368db817e800f09cc003400b80ee00340134007800209443028029000e000c67f82cb000a11a40058019071e0c04039837b1a0a0f7c5e940198042006429b83d880430dec055400b805233fc23482cb065e11c414490a30016158c026400b80ee3a6c1d2400780060004164802905960cbc003800b091a0bfc12180208017000418982cb000a22d40058a29045a1ae42c8867d02ee0772003c27f000200a4189826704da11c40158023103605140168ea906520dfc231812d04fe0004133835f02b209b40c581d9002a0094003402d8596088c359402b87c200a60008029112e04ec0d789130bd618140158fbb208a04741858253115d00a60018605000200140168cff0c1e11a472684f3024a00bc144801905aa160c5c18a1905ce443c4008af30b22070c014916721c2045c2ea81e100d100be1868b82805b000424682d10b0e05fc67f90cb0bd634346958289214601cc6918bd9059a3bcc6984029800209fc0ce830505fa0c0c7a38005038618dc71c8805165a00f41024025827200643898f45093202c423080968037354c00d8a31144a1654140815f0b5234cc3fb8cad083a216200dc5f102460a041ce40198af2001200bc321054900460938108801b03ac3e24005800a16f44fb8001000a003411382730006006c07480ed002200a400b85d31e32006200bc00504ce010a008c00501da003413991870006006c79c81c50512004400b401985da012200bc00102fe012c345401180020014113800317923c740438dfd014e09bc1768016801b09cc1758001000a0044077802504e600340628003003600bc00c802d006630cc5d38289053100662e18cd71ee62cb400c813e806700040bf8683076500be000801b000600142de802504e60044077800d018a005c07691dd1e3a0a9c23685d4802f00040248033011900360008005002203b407480ef0b7a0094139801b005e003413882f31e3a073c2ea800100060b5c0e282890bb6335c0f6817e801b00040178267000a004407480ef004a09cc001801b104e18448e4910d019e0034000801703d6079a017c267000a004407680e904e6109c1764011800a16f400d8405002200041e6808c80230004002801b1ca216f4202869f04fe101c1f3802504e6000c01f910d018a030c008837f001b003401786a6807f001400d85bd080a009400080f701b6046c01f8289078a065c395846d02920cdc16c403f838a01ea012c0050b7a27dc00d800501d203b4139803f008e0004014800304d62cb401284270189011e13982ea807f000400d800504e603b407481db01b600fc1768001000a)) (q (ReplayFast.packedGroup 3 0x11840038343000200c40058cff001e186c00282e500ad002e014800d068a378c005400f80de00045ea400d8012003c144802e801300a400383430012000400e805b009d002601483450ffe1c5c0008007003a0d0c0278059009201040aa80bb03fa0d9c03b4007800e000473c802a800f0004004800f00523afc087871700c60554003800100130a24022400780523afc087871700c60264000833902aa0054067845f00250016037830105160a5400c8113001900060008025003600140038001004a020c064823d0045001e00080250512001c002807d00520084004801705ca04542fb4005809a00040038005001e) (ReplayFast.packedGroup 1 0x6002400082890302014a000c009093201bc014800d1d7e0024003800108be00b4002807500160252002c02d0052003475f800908be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24041 : (runProg 6 (evenMask 217) (s24041,get4 s24041 0) p24041).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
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
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h16 h24 h40 h60 h62 h63 h64 h76 h80 h88 h91 h102 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have u125 := (R (R (R (R Z6304 u16 16) u24 24) u80 80) u88 88)
  have u128 := (R (R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80) u88 88)
  have good : Claims4 f s24041 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4318,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1005,(R Z5120 u106 106),Z1005,Z1005⟩,⟨(R (R u103 Z2024 103) u104 104),Z6833,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,(R u63 (R u60 Z3004 60) 63)⟩,⟨⟨Z180,(R Z4655 u106 106),Z180,Z180⟩,⟨Z1307,Z5262,Z1307,Z1307⟩,⟨(R u60 Z2252 60),(R (R Z7229 u24 24) u88 88),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3455⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4838 u91 91),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u93 Z1486 93),(R Z5475 u102 102),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2511 113),(R (R Z7434 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3762⟩,⟨⟨Z715,(R Z4980 u76 76),Z715,Z715⟩,⟨(R Z1762 u106 106),Z5712,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2679 u124 124),(R (R Z7655 u24 24) u88 88),(R Z2679 u124 124),(R Z2679 u124 124)⟩,(R Z4077 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4426,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1041 u88 88),(R Z5150 u106 106),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u40 (R Z2053 u39 39) 40),Z6872,(R u40 (R Z2053 u39 39) 40),(R u40 (R Z2053 u39 39) 40)⟩,(R u60 Z3067 60)⟩,⟨⟨Z261,(R Z4746 u76 76),Z261,Z261⟩,⟨Z1354,Z5322,Z1354,Z1354⟩,⟨(R u45 Z2299 45),Z7284,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3531⟩,⟨⟨Z472,(R Z4871 u102 102),Z472,Z472⟩,⟨(R u93 Z1527 93),(R Z5542 u102 102),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2529 49),(R (R Z7457 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3861⟩,⟨⟨(R Z776 u77 77),(R Z5007 u76 76),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1820,(R Z5838 u106 106),Z1820,Z1820⟩,⟨(R (R Z2781 u102 102) u126 126),Z7694,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩,(R Z4103 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4496 u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1131,Z5203,Z1131,Z1131⟩,⟨Z2162,(R (R Z6979 u24 24) u88 88),Z2162,Z2162⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R Z295 u102 102),(R Z4772 u91 91),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1413,(R Z5373 u102 102),Z1413,Z1413⟩,⟨(R u45 Z2334 45),Z7351,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3620⟩,⟨⟨Z519,(R Z4917 u76 76),Z519,Z519⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5610 u106 106),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2579 49),Z7495,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3885⟩,⟨⟨Z908,Z5060,Z908,Z908⟩,⟨(R u40 Z1837 40),Z6769,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R Z2835 u127 127),Z7749,(R Z2835 u127 127),(R Z2835 u127 127)⟩,(R Z4156 u102 102)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4556 u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1186,Z5231,Z1186,Z1186⟩,⟨Z2225,(R (R Z7173 u16 16) u80 80),Z2225,Z2225⟩,Z3341⟩,⟨⟨Z334,(R Z4801 u91 91),Z334,Z334⟩,⟨(R u60 Z1432 60),Z5437,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2412 109),(R (R Z7412 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3712⟩,⟨⟨Z574,(R (R Z4943 u76 76) u102 102),Z574,Z574⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5665 u91 91) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2626,Z7578,Z2626,Z2626⟩,Z4026⟩,⟨⟨Z969,(R Z5090 u91 91),Z969,Z969⟩,⟨(R Z1870 u104 104),Z6800,(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R u113 Z2934 113),Z4215⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4334 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1019,(R Z5128 u91 91),Z1019,Z1019⟩,⟨(R (R u103 Z2028 103) u104 104),Z6843,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,(R u63 Z3018 63)⟩,⟨⟨(R Z189 u76 76),(R Z4733 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1330,Z5272,Z1330,Z1330⟩,⟨(R u60 Z2256 60),(R (R Z7235 u24 24) u88 88),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3462⟩,⟨⟨(R u1 Z408 1),(R Z4843 u91 91),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5495,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u113 Z2515 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3773⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R Z4986 u76 76),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R Z1788 u39 39),(R Z5721 u102 102),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2713 113),(R (R Z7668 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R Z4083 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4443 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1076 93),(R Z5160 u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z2084 45),(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z265,Z4754,Z265,Z265⟩,⟨Z1358,Z5334,Z1358,Z1358⟩,⟨(R u109 Z2313 109),(R (R Z7302 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3566⟩,⟨⟨Z483,Z4894,Z483,Z483⟩,⟨(R u93 Z1532 93),(R Z5566 u106 106),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2549 113),(R (R Z7469 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3873⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5016 u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u40 Z1824 40),(R (R Z6733 u16 16) u80 80),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R (R Z2786 u102 102) u126 126),Z7712,(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩,Z4126⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4515,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1143 u88 88),(R Z5213 u102 102),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2199,Z6994,Z2199,Z2199⟩,(R u128 (R (R (R Z3313 u124 124) u126 126) u127 127) 128)⟩,⟨⟨(R Z299 u102 102),(R Z4777 u106 106),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1419,(R (R Z5383 u102 102) u106 106),Z1419,Z1419⟩,⟨(R u45 Z2338 45),Z7395,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3639⟩,⟨⟨Z536,(R (R Z4925 u76 76) u91 91),Z536,Z536⟩,⟨Z1606,(R Z5619 u102 102),Z1606,Z1606⟩,⟨(R u49 Z2589 49),(R (R Z7509 u24 24) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3980⟩,⟨⟨Z923,(R Z5066 u106 106),Z923,Z923⟩,⟨Z1848,(R (R Z6780 u16 16) u80 80),Z1848,Z1848⟩,⟨(R u40 Z2852 40),Z7779,(R u40 Z2852 40),(R u40 Z2852 40)⟩,Z4170⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4568,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1193,Z5241,Z1193,Z1193⟩,⟨Z2238,(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),Z2238,Z2238⟩,Z3373⟩,⟨⟨(R u103 Z342 103),(R Z4806 u106 106),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R (R (R Z1463 u76 76) u91 91) u124 124),(R Z5448 u91 91),(R (R (R Z1463 u76 76) u91 91) u124 124),(R (R (R Z1463 u76 76) u91 91) u124 124)⟩,⟨Z2435,(R (R Z7418 u16 16) u80 80),Z2435,Z2435⟩,Z3718⟩,⟨⟨Z581,(R (R Z4954 u76 76) u91 91),Z581,Z581⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5674 u91 91) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u60 Z2648 60),Z7612,(R u60 Z2648 60),(R u60 Z2648 60)⟩,(R Z4050 u76 76)⟩,⟨⟨Z985,(R Z5095 u106 106),Z985,Z985⟩,⟨(R u40 Z1925 40),Z6812,(R u40 Z1925 40),(R u40 Z1925 40)⟩,(R u62 (R u60 Z2947 60) 62),(R Z4226 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4351,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1029,(R Z5133 u91 91),Z1029,Z1029⟩,⟨(R u40 Z2043 40),Z6850,(R u40 Z2043 40),(R u40 Z2043 40)⟩,(R (R (R Z3050 u91 91) u124 124) u127 127)⟩,⟨⟨(R u1 Z195 1),(R Z4737 u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1336,(R Z5280 u102 102),Z1336,Z1336⟩,⟨(R u60 Z2261 60),Z7245,(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3467⟩,⟨⟨(R u65 Z440 65),(R Z4850 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1503 29),(R (R Z5525 u91 91) u106 106),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2519 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3823⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R (R Z4993 u76 76) u91 91) u102 102),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u103 Z1797 103),(R (R Z5754 u102 102) u106 106),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2734,(R (R Z7673 u24 24) u88 88),Z2734,Z2734⟩,(R (R Z4094 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4470 u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1091,(R Z5174 u106 106),Z1091,Z1091⟩,⟨(R Z2133 u106 106),(R (R Z6939 u16 16) u80 80),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩,⟨⟨Z275,Z4758,Z275,Z275⟩,⟨Z1369,(R Z5343 u102 102),Z1369,Z1369⟩,⟨(R u109 Z2319 109),(R (R Z7334 u24 24) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3591⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4907 u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u29 Z1555 29),(R (R Z5589 u91 91) u102 102),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2553 113),(R (R Z7476 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3877⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5024 u76 76) u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u40 Z1829 40),Z6753,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u63 Z2805 63),Z7721,(R u63 Z2805 63),(R u63 Z2805 63)⟩,(R Z4142 u91 91)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4520 u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1147 u88 88),Z5218,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2212,(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),Z2212,Z2212⟩,Z3323⟩,⟨⟨Z317,Z4786,Z317,Z317⟩,⟨(R u60 Z1423 60),(R Z5398 u106 106),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2382,(R (R Z7401 u16 16) u80 80),Z2382,Z2382⟩,Z3645⟩,⟨⟨(R Z560 u76 76),(R (R Z4930 u76 76) u106 106),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5634 u106 106),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2604 113),Z7522,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3996⟩,⟨⟨Z932,Z5075,Z932,Z932⟩,⟨Z1858,(R (R Z6784 u16 16) u80 80),Z1858,Z1858⟩,⟨(R u128 Z2871 128),Z7818,(R u128 Z2871 128),(R u128 Z2871 128)⟩,Z4190⟩⟩,⟨⟨⟨Z158,(R (R Z4595 u102 102) u106 106),Z158,Z158⟩,⟨(R Z1198 u88 88),(R Z5248 u91 91),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2242,(R (R Z7195 u16 16) u80 80),Z2242,Z2242⟩,Z3417⟩,⟨⟨Z347,Z4816,Z347,Z347⟩,⟨(R u29 Z1469 29),(R Z5455 u102 102),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3735⟩,⟨⟨(R Z590 u16 16),(R Z4961 u76 76),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1733,(R (R Z5688 u91 91) u106 106),Z1733,Z1733⟩,⟨Z2664,(R (R Z7638 u24 24) u88 88),Z2664,Z2664⟩,(R Z4056 u76 76)⟩,⟨⟨Z991,(R Z5103 u91 91),Z991,Z991⟩,⟨(R u40 Z1940 40),(R (R Z6822 u24 24) u88 88),(R u40 Z1940 40),(R u40 Z1940 40)⟩,(R u62 Z2965 62),Z4235⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4379,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1036 u88 88),(R Z5141 u106 106),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u40 Z2048 40),Z6863,(R u40 Z2048 40),(R u40 Z2048 40)⟩,(R u60 Z3060 60)⟩,⟨⟨(R u65 Z232 65),(R Z4741 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1346,(R Z5294 u106 106),Z1346,Z1346⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z7259,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,Z3496⟩,⟨⟨(R u65 Z452 65),(R Z4859 u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5532,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2525 49),(R (R Z7450 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3854⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R Z5002 u76 76),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u103 Z1809 103),(R Z5770 u106 106),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2750,(R (R Z7682 u24 24) u88 88),Z2750,Z2750⟩,(R Z4099 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4487 u91 91) u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1117 u24 24),Z5197,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2158,Z6965,Z2158,Z2158⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨Z285,Z4768,Z285,Z285⟩,⟨Z1376,(R Z5357 u91 91),Z1376,Z1376⟩,⟨(R u45 Z2330 45),(R (R Z7340 u24 24) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3615⟩,⟨⟨Z512,(R Z4911 u76 76),Z512,Z512⟩,⟨(R u29 Z1565 29),(R Z5599 u102 102),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2557 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3881⟩,⟨⟨Z901,(R (R Z5038 u76 76) u106 106),Z901,Z901⟩,⟨Z1833,Z6761,Z1833,Z1833⟩,⟨(R u103 Z2819 103),Z7736,(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z4150⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4530,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1167,(R Z5226 u102 102),Z1167,Z1167⟩,⟨Z2220,(R (R Z7112 u24 24) u88 88),Z2220,Z2220⟩,Z3333⟩,⟨⟨(R u103 Z330 103),(R Z4790 u102 102),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u60 Z1428 60),Z5425,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2395 45),(R (R Z7406 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3691⟩,⟨⟨Z567,(R Z4939 u76 76),Z567,Z567⟩,⟨(R u128 Z1645 128),(R (R Z5656 u91 91) u106 106),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u113 Z2614 113),(R (R Z7567 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4011⟩,⟨⟨Z941,Z5082,Z941,Z941⟩,⟨(R Z1865 u104 104),(R (R Z6790 u16 16) u80 80),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2921 113),Z7840,(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4206 u91 91)⟩⟩,⟨⟨⟨Z173,(R Z4607 u102 102),Z173,Z173⟩,⟨(R u93 Z1286 93),(R Z5253 u91 91),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2246,(R (R Z7199 u16 16) u80 80),Z2246,Z2246⟩,Z3437⟩,⟨⟨(R u40 Z366 40),(R Z4829 u102 102),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u29 Z1477 29),Z5460,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2507 113),(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3756⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R (R Z4970 u76 76) u102 102),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨Z1754,(R Z5698 u91 91),Z1754,Z1754⟩,⟨Z2673,(R (R Z7645 u24 24) u88 88),Z2673,Z2673⟩,(R Z4066 u76 76)⟩,⟨⟨Z998,(R Z5115 u91 91),Z998,Z998⟩,⟨(R u103 Z2019 103),(R (R Z6826 u24 24) u88 88),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R (R Z2996 u106 106) u124 124),Z4276⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4322 u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1009,Z5122,Z1009,Z1009⟩,⟨(R (R u103 Z2025 103) u104 104),Z6837,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨Z183,(R Z4656 u106 106),Z183,Z183⟩,⟨Z1322,Z5263,Z1322,Z1322⟩,⟨Z2253,(R (R Z7231 u24 24) u88 88),Z2253,Z2253⟩,Z3456⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4839 u91 91),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1489 93),(R Z5488 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2512 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3763⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R Z4981 u76 76),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5718 u102 102) u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2680 u124 124),(R (R Z7656 u24 24) u88 88),(R Z2680 u124 124),(R Z2680 u124 124)⟩,(R Z4078 u76 76)⟩⟩,⟨⟨⟨Z35,Z4430,Z35,Z35⟩,⟨Z1042,Z5152,Z1042,Z1042⟩,⟨(R u40 (R Z2055 u39 39) 40),Z6881,(R u40 (R Z2055 u39 39) 40),(R u40 (R Z2055 u39 39) 40)⟩,(R u60 Z3068 60)⟩,⟨⟨Z262,(R Z4747 u76 76),Z262,Z262⟩,⟨Z1355,Z5323,Z1355,Z1355⟩,⟨(R u45 Z2302 45),(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3536⟩,⟨⟨Z475,(R Z4872 u102 102),Z475,Z475⟩,⟨(R u93 Z1528 93),(R Z5544 u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2530 49),(R (R Z7458 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3864⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5012 u76 76) u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1821,(R Z5839 u106 106),Z1821,Z1821⟩,⟨(R Z2782 u126 126),Z7698,(R Z2782 u126 126),(R Z2782 u126 126)⟩,(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4498 u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1139,(R Z5210 u91 91),Z1139,Z1139⟩,⟨Z2189,Z6982,Z2189,Z2189⟩,(R u128 Z3310 128)⟩,⟨⟨(R Z296 u102 102),Z4773,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1414,(R Z5375 u106 106),Z1414,Z1414⟩,⟨(R u62 (R u45 Z2335 45) 62),Z7353,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3632⟩,⟨⟨Z522,(R Z4922 u76 76),Z522,Z522⟩,⟨(R u93 Z1581 93),Z5612,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2586 49),(R (R Z7501 u24 24) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3886⟩,⟨⟨Z920,(R Z5061 u91 91),Z920,Z920⟩,⟨Z1838,Z6770,Z1838,Z1838⟩,⟨Z2840,Z7757,Z2840,Z2840⟩,(R Z4162 u106 106)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4563 u106 106),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1190,(R Z5235 u91 91),Z1190,Z1190⟩,⟨Z2235,(R (R Z7176 u24 24) u88 88),Z2235,Z2235⟩,Z3352⟩,⟨⟨(R u103 Z335 103),Z4802,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u60 Z1433 60),Z5439,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7414 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3713⟩,⟨⟨Z575,(R (R Z4945 u76 76) u106 106),Z575,Z575⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5667 u91 91),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2628,Z7581,Z2628,Z2628⟩,Z4030⟩,⟨⟨Z981,Z5091,Z981,Z981⟩,⟨Z1871,Z6807,Z1871,Z1871⟩,(R u113 Z2939 113),Z4216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4342 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R (R Z5129 u91 91) u102 102),Z1023,Z1023⟩,⟨(R u103 Z2029 103),Z6845,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R Z191 u76 76),(R Z4734 u76 76),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1332,Z5273,Z1332,Z1332⟩,⟨Z2257,Z7238,Z2257,Z2257⟩,Z3463⟩,⟨⟨(R u1 Z420 1),(R Z4844 u91 91),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1500,Z5515,Z1500,Z1500⟩,⟨(R u113 Z2516 113),(R (R Z7440 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3793⟩,⟨⟨(R Z722 u77 77),(R Z4987 u76 76),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1789,(R Z5732 u106 106),Z1789,Z1789⟩,⟨(R u113 Z2714 113),(R (R Z7669 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R Z4084 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4450,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1077 93),(R Z5161 u102 102),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2121 109),(R (R Z6935 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z266,Z4755,Z266,Z266⟩,⟨Z1359,Z5335,Z1359,Z1359⟩,⟨(R u109 Z2314 109),(R (R Z7320 u24 24) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3572⟩,⟨⟨Z491,(R Z4904 u76 76),Z491,Z491⟩,⟨(R u93 Z1534 93),(R Z5567 u106 106),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2550 113),(R (R Z7471 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3874⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5017 u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u40 Z1825 40),(R (R Z6736 u24 24) u88 88),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2787,Z7715,Z2787,Z2787⟩,Z4130⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4516,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1144 u88 88),(R Z5215 u106 106),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2209,Z7003,Z2209,Z2209⟩,(R u128 (R (R Z3316 u124 124) u126 126) 128)⟩,⟨⟨Z300,Z4779,Z300,Z300⟩,⟨(R u60 Z1420 60),(R Z5384 u102 102),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z7398 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3641⟩,⟨⟨Z551,(R Z4926 u76 76),Z551,Z551⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5621 u102 102),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2591 49),Z7515,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3983⟩,⟨⟨Z926,Z5068,Z926,Z926⟩,⟨Z1852,(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),Z1852,Z1852⟩,⟨(R (R Z2862 u24 24) u64 64),Z7782,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩,Z4171⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4570,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1195 u88 88),Z5242,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2239,(R (R Z7191 u16 16) u80 80),Z2239,Z2239⟩,Z3385⟩,⟨⟨(R u103 Z344 103),Z4808,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R (R (R Z1464 u76 76) u91 91) u124 124),(R Z5449 u91 91),(R (R (R Z1464 u76 76) u91 91) u124 124),(R (R (R Z1464 u76 76) u91 91) u124 124)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7419 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3719⟩,⟨⟨Z585,(R Z4955 u76 76),Z585,Z585⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5675 u91 91) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2651,(R (R Z7633 u24 24) u88 88),Z2651,Z2651⟩,(R Z4051 u76 76)⟩,⟨⟨(R Z986 u91 91),Z5096,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u40 Z1928 40),(R (R Z6818 u24 24) u88 88),(R u40 Z1928 40),(R u40 Z1928 40)⟩,(R u62 (R u60 Z2958 60) 62),(R Z4227 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4354,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1030,(R Z5134 u91 91),Z1030,Z1030⟩,⟨(R u40 Z2044 40),Z6851,(R u40 Z2044 40),(R u40 Z2044 40)⟩,(R u60 Z3054 60)⟩,⟨⟨(R u65 Z221 65),(R Z4738 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1337,(R Z5281 u102 102),Z1337,Z1337⟩,⟨(R u60 Z2262 60),Z7248,(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3488⟩,⟨⟨(R u65 Z441 65),(R Z4852 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5526 u91 91),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2521 113),(R (R Z7446 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3825⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4996 u76 76) u91 91),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u103 Z1798 103),(R Z5756 u102 102),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u62 Z2745 62),(R (R Z7674 u24 24) u88 88),(R u62 Z2745 62),(R u62 Z2745 62)⟩,(R (R Z4095 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4471 u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1095,Z5179,Z1095,Z1095⟩,⟨Z2151,(R (R Z6940 u16 16) u80 80),Z2151,Z2151⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨Z276,(R Z4759 u102 102),Z276,Z276⟩,⟨Z1370,(R Z5345 u106 106),Z1370,Z1370⟩,⟨(R u109 Z2322 109),(R (R Z7336 u24 24) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3596⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4908 u76 76),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u29 Z1556 29),(R (R Z5591 u91 91) u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2554 113),(R (R Z7480 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3878⟩,⟨⟨Z883,(R (R Z5025 u76 76) u102 102),Z883,Z883⟩,⟨(R u40 Z1830 40),Z6754,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R Z2810 u39 39),Z7724,(R Z2810 u39 39),(R Z2810 u39 39)⟩,(R Z4143 u91 91)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4526 u106 106),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1148,Z5222,Z1148,Z1148⟩,⟨Z2215,(R (R Z7071 u16 16) u80 80),Z2215,Z2215⟩,Z3325⟩,⟨⟨(R Z323 u39 39),(R Z4787 u91 91),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1425,(R Z5399 u106 106),Z1425,Z1425⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z7402 u16 16) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3675⟩,⟨⟨(R (R Z561 u76 76) u91 91),(R Z4931 u76 76),(R (R Z561 u76 76) u91 91),(R (R Z561 u76 76) u91 91)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5639,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2605 113),Z7525,(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R Z4003 u91 91)⟩,⟨⟨Z933,Z5077,Z933,Z933⟩,⟨Z1859,(R (R Z6786 u16 16) u80 80),Z1859,Z1859⟩,⟨(R u128 Z2877 128),Z7820,(R u128 Z2877 128),(R u128 Z2877 128)⟩,Z4195⟩⟩,⟨⟨⟨Z159,(R (R Z4596 u102 102) u106 106),Z159,Z159⟩,⟨(R Z1199 u88 88),(R (R Z5249 u91 91) u102 102),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2243,(R (R Z7196 u16 16) u80 80),Z2243,Z2243⟩,Z3427⟩,⟨⟨Z353,(R Z4817 u102 102),Z353,Z353⟩,⟨(R u29 Z1470 29),(R Z5457 u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2490 49),(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3737⟩,⟨⟨(R Z591 u16 16),(R Z4962 u76 76),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1735,(R (R Z5689 u91 91) u106 106),Z1735,Z1735⟩,⟨Z2666,(R (R Z7639 u24 24) u88 88),Z2666,Z2666⟩,(R Z4058 u76 76)⟩,⟨⟨Z992,Z5104,Z992,Z992⟩,⟨Z1949,(R (R Z6823 u24 24) u88 88),Z1949,Z1949⟩,(R (R (R Z2993 u106 106) u124 124) u126 126),Z4239⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4388 u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1037 u88 88),Z5142,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u40 Z2049 40),Z6864,(R u40 Z2049 40),(R u40 Z2049 40)⟩,(R u60 Z3061 60)⟩,⟨⟨(R u65 Z233 65),(R (R Z4742 u76 76) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1347,Z5298,Z1347,Z1347⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z7263,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,Z3498⟩,⟨⟨(R Z455 u77 77),(R Z4861 u106 106),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1508 29),(R Z5533 u102 102),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2526 49),(R (R Z7454 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3858⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z5003 u76 76) u102 102),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1815,(R (R Z5796 u102 102) u106 106),Z1815,Z1815⟩,⟨(R u62 Z2754 62),Z7691,(R u62 Z2754 62),(R u62 Z2754 62)⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4491 u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1119 u24 24),(R Z5199 u102 102),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2159,(R (R Z6971 u24 24) u88 88),Z2159,Z2159⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z287,Z4769,Z287,Z287⟩,⟨Z1380,(R Z5358 u91 91),Z1380,Z1380⟩,⟨(R u45 Z2331 45),(R (R Z7341 u24 24) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3616⟩,⟨⟨Z513,(R (R Z4912 u76 76) u102 102),Z513,Z513⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5601 u106 106),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2558 113),(R (R Z7489 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3882⟩,⟨⟨Z904,(R Z5042 u76 76),Z904,Z904⟩,⟨Z1834,(R (R Z6764 u16 16) u80 80),Z1834,Z1834⟩,⟨Z2820,Z7738,Z2820,Z2820⟩,Z4151⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4531,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1169 u24 24),(R Z5228 u106 106),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2222,(R (R Z7113 u24 24) u88 88),Z2222,Z2222⟩,Z3335⟩,⟨⟨Z331,(R Z4792 u106 106),Z331,Z331⟩,⟨(R u60 Z1429 60),Z5426,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z7407 u16 16) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3707⟩,⟨⟨Z568,(R (R Z4940 u76 76) u91 91),Z568,Z568⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5657 u91 91),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2615 113),(R (R Z7572 u24 24) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4012⟩,⟨⟨Z959,Z5083,Z959,Z959⟩,⟨(R Z1866 u104 104),Z6793,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u113 Z2927 113),(R Z4207 u91 91)⟩⟩,⟨⟨⟨Z174,(R Z4649 u106 106),Z174,Z174⟩,⟨(R u93 Z1287 93),(R Z5254 u91 91),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2247,Z7210,Z2247,Z2247⟩,Z3451⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4831 u106 106),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5464 u102 102),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u113 Z2508 113),(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3758⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R Z4974 u76 76),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5708 u102 102),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R Z2675 u124 124),(R (R Z7647 u24 24) u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩,(R Z4070 u76 76)⟩,⟨⟨Z999,Z5116,Z999,Z999⟩,⟨(R u103 Z2021 103),Z6829,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z4288 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4326,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1017,Z5123,Z1017,Z1017⟩,⟨(R (R u103 Z2026 103) u104 104),Z6841,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨Z186,(R Z4659 u106 106),Z186,Z186⟩,⟨Z1327,(R Z5268 u102 102),Z1327,Z1327⟩,⟨(R u60 Z2254 60),(R (R Z7232 u24 24) u88 88),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3458⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4840 u91 91) u102 102),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1490 93),(R Z5489 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2513 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3764⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R (R Z4982 u76 76) u102 102),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R Z1786 u39 39),(R Z5719 u102 102),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2682 49),(R (R Z7657 u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R Z4079 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4436 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1044 29),(R (R Z5158 u102 102) u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u40 Z2056 40),(R (R Z6886 u16 16) u80 80),(R u40 Z2056 40),(R u40 Z2056 40)⟩,(R u60 Z3072 60)⟩,⟨⟨Z263,Z4751,Z263,Z263⟩,⟨Z1356,Z5329,Z1356,Z1356⟩,⟨(R u45 Z2306 45),(R (R Z7296 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3540⟩,⟨⟨Z477,(R Z4884 u106 106),Z477,Z477⟩,⟨(R u93 Z1529 93),Z5546,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2531 49),(R (R Z7459 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3866⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5014 u76 76) u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1822,(R Z5843 u106 106),Z1822,Z1822⟩,⟨(R (R Z2784 u102 102) u126 126),Z7699,(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩,(R Z4107 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4513,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1140,Z5211,Z1140,Z1140⟩,⟨Z2197,Z6985,Z2197,Z2197⟩,(R u128 (R (R (R Z3311 u124 124) u126 126) u127 127) 128)⟩,⟨⟨(R Z297 u102 102),Z4774,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1416,Z5377,Z1416,Z1416⟩,⟨(R u45 Z2336 45),Z7360,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3633⟩,⟨⟨Z524,(R Z4923 u76 76),Z524,Z524⟩,⟨(R u93 Z1582 93),Z5613,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2587 49),(R (R Z7505 u24 24) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,(R Z3975 u76 76)⟩,⟨⟨Z921,Z5062,Z921,Z921⟩,⟨Z1846,Z6776,Z1846,Z1846⟩,⟨Z2841,Z7760,Z2841,Z2841⟩,(R Z4163 u106 106)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4564 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1191,Z5237,Z1191,Z1191⟩,⟨Z2236,(R (R Z7188 u16 16) u80 80),Z2236,Z2236⟩,Z3357⟩,⟨⟨(R u103 Z336 103),Z4803,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1450,(R Z5444 u91 91),Z1450,Z1450⟩,⟨(R u109 Z2421 109),(R (R Z7416 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3715⟩,⟨⟨Z579,(R Z4947 u76 76),Z579,Z579⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5668 u91 91),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u60 Z2645 60),Z7582,(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z4031⟩,⟨⟨(R Z983 u91 91),Z5092,(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6809,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R Z2942 u125 125),(R Z4219 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4343 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1024,(R (R Z5131 u91 91) u106 106),Z1024,Z1024⟩,⟨(R u40 Z2041 40),Z6846,(R u40 Z2041 40),(R u40 Z2041 40)⟩,(R (R (R Z3047 u91 91) u124 124) u127 127)⟩,⟨⟨(R Z192 u76 76),(R Z4735 u76 76),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1333,(R (R Z5278 u102 102) u106 106),Z1333,Z1333⟩,⟨(R u60 Z2258 60),Z7239,(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3464⟩,⟨⟨(R u1 Z421 1),(R Z4845 u91 91),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u29 Z1501 29),(R Z5521 u91 91),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2517 113),(R (R Z7441 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3794⟩,⟨⟨Z724,(R (R Z4991 u76 76) u91 91),Z724,Z724⟩,⟨(R Z1791 u39 39),(R Z5733 u106 106),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2720 113),(R (R Z7670 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R (R Z4085 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4451,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1082 93),(R Z5172 u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2122 109),(R (R Z6936 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z267,(R Z4756 u91 91),Z267,Z267⟩,⟨Z1362,Z5341,Z1362,Z1362⟩,⟨(R u109 Z2315 109),Z7323,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3575⟩,⟨⟨Z502,(R Z4905 u76 76),Z502,Z502⟩,⟨Z1553,Z5572,Z1553,Z1553⟩,⟨(R u113 Z2551 113),(R (R Z7472 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3875⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5022 u76 76) u102 102) u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1827,(R (R Z6749 u16 16) u80 80),Z1827,Z1827⟩,⟨(R u63 Z2796 63),Z7716,(R u63 Z2796 63),(R u63 Z2796 63)⟩,Z4135⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4518 u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1145 u88 88),Z5216,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2210,Z7017,Z2210,Z2210⟩,Z3318⟩,⟨⟨Z308,Z4780,Z308,Z308⟩,⟨Z1421,(R Z5385 u102 102),Z1421,Z1421⟩,⟨(R u109 Z2359 109),(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3642⟩,⟨⟨Z556,(R Z4927 u76 76),Z556,Z556⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5632 u106 106),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2602 113),Z7516,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3984⟩,⟨⟨Z927,Z5069,Z927,Z927⟩,⟨Z1853,(R (R Z6782 u16 16) u80 80),Z1853,Z1853⟩,⟨Z2867,Z7784,Z2867,Z2867⟩,Z4175⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4575,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1196 u88 88),Z5243,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2240,(R (R Z7192 u16 16) u80 80),Z2240,Z2240⟩,Z3392⟩,⟨⟨(R u103 Z345 103),Z4809,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R (R Z1465 u76 76) u124 124),(R Z5450 u91 91),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u128 Z2467 128),(R (R Z7420 u16 16) u80 80),(R u128 Z2467 128),(R u128 Z2467 128)⟩,Z3722⟩,⟨⟨(R Z588 u16 16),(R (R Z4957 u76 76) u102 102),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1712,(R (R Z5676 u91 91) u102 102),Z1712,Z1712⟩,⟨Z2660,(R (R Z7636 u24 24) u88 88),Z2660,Z2660⟩,(R Z4054 u76 76)⟩,⟨⟨(R Z988 u91 91),Z5097,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u40 Z1936 40),(R (R Z6819 u24 24) u88 88),(R u40 Z1936 40),(R u40 Z1936 40)⟩,(R u62 (R u60 Z2959 60) 62),Z4231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4355,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1031,Z5138,Z1031,Z1031⟩,⟨(R u40 Z2045 40),Z6853,(R u40 Z2045 40),(R u40 Z2045 40)⟩,(R u60 Z3055 60)⟩,⟨⟨(R u65 Z226 65),(R (R Z4739 u76 76) u91 91),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1344,(R Z5292 u106 106),Z1344,Z1344⟩,⟨Z2273,Z7254,Z2273,Z2273⟩,Z3489⟩,⟨⟨(R u65 Z446 65),Z4854,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1505 29),(R Z5527 u91 91),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2522,(R (R Z7447 u16 16) u80 80),Z2522,Z2522⟩,Z3829⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z4997 u76 76) u91 91),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1799,(R Z5768 u106 106),Z1799,Z1799⟩,⟨(R u62 Z2748 62),(R (R Z7675 u24 24) u88 88),(R u62 Z2748 62),(R u62 Z2748 62)⟩,(R (R Z4096 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4476 u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1114,Z5194,Z1114,Z1114⟩,⟨Z2156,(R (R Z6941 u16 16) u80 80),Z2156,Z2156⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨Z281,(R Z4761 u106 106),Z281,Z281⟩,⟨Z1374,Z5346,Z1374,Z1374⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z7338 u24 24) u88 88),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3613⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4909 u76 76) u91 91),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5593 u91 91),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2555 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3879⟩,⟨⟨Z894,(R (R Z5036 u76 76) u106 106),Z894,Z894⟩,⟨(R u40 Z1831 40),Z6755,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u103 Z2816 103),Z7730,(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z4146⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4527 u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1160,(R Z5223 u91 91),Z1160,Z1160⟩,⟨Z2217,(R (R Z7076 u16 16) u80 80),Z2217,Z2217⟩,Z3328⟩,⟨⟨Z328,Z4788,Z328,Z328⟩,⟨(R u60 Z1426 60),Z5403,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2386 45),(R (R Z7404 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3689⟩,⟨⟨(R (R Z562 u76 76) u91 91),(R Z4932 u76 76),(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5643,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2612 113),Z7533,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z4006⟩,⟨⟨Z934,(R Z5079 u102 102),Z934,Z934⟩,⟨Z1860,(R (R Z6787 u16 16) u80 80),Z1860,Z1860⟩,⟨(R (R Z2889 u88 88) u104 104),Z7821,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩,Z4198⟩⟩,⟨⟨⟨Z160,(R Z4599 u102 102),Z160,Z160⟩,⟨Z1254,(R (R Z5251 u91 91) u106 106),Z1254,Z1254⟩,⟨Z2244,(R (R Z7197 u16 16) u80 80),Z2244,Z2244⟩,Z3433⟩,⟨⟨(R u40 Z357 40),(R Z4819 u106 106),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u29 Z1473 29),Z5458,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2505 49),(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3739⟩,⟨⟨Z671,(R (R Z4967 u76 76) u91 91),Z671,Z671⟩,⟨Z1736,(R Z5693 u91 91),Z1736,Z1736⟩,⟨Z2667,(R (R Z7640 u24 24) u88 88),Z2667,Z2667⟩,(R Z4060 u76 76)⟩,⟨⟨Z993,Z5105,Z993,Z993⟩,⟨(R u103 Z2015 103),(R (R Z6824 u24 24) u88 88),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R (R Z2994 u124 124) u126 126),Z4262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4404,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1038 u88 88),Z5143,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u40 (R Z2051 u39 39) 40),Z6869,(R u40 (R Z2051 u39 39) 40),(R u40 (R Z2051 u39 39) 40)⟩,(R u60 Z3062 60)⟩,⟨⟨(R Z244 u77 77),(R (R Z4744 u76 76) u106 106),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1348,Z5299,Z1348,Z1348⟩,⟨(R u45 Z2297 45),Z7275,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3506⟩,⟨⟨Z459,Z4863,Z459,Z459⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5535 u106 106),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2527 49),(R (R Z7455 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3859⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R Z5005 u76 76) u106 106),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1818,(R (R Z5797 u102 102) u106 106),Z1818,Z1818⟩,⟨Z2764,Z7692,Z2764,Z2764⟩,(R Z4101 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4492 u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1127,(R Z5201 u106 106),Z1127,Z1127⟩,⟨Z2160,(R (R Z6975 u24 24) u88 88),Z2160,Z2160⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z290,Z4770,Z290,Z290⟩,⟨Z1382,(R Z5364 u102 102),Z1382,Z1382⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7344,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3618⟩,⟨⟨Z517,(R (R Z4914 u76 76) u106 106),Z517,Z517⟩,⟨(R u29 Z1567 29),Z5602,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2574,Z7490,Z2574,Z2574⟩,Z3883⟩,⟨⟨Z906,(R Z5043 u76 76),Z906,Z906⟩,⟨(R u40 Z1835 40),Z6766,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u103 Z2823 103),Z7739,(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z4152⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4535,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1170 u24 24),Z5229,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2223,(R (R Z7116 u24 24) u88 88),Z2223,Z2223⟩,Z3337⟩,⟨⟨Z332,Z4799,Z332,Z332⟩,⟨Z1430,Z5433,Z1430,Z1430⟩,⟨(R u109 Z2409 109),(R (R Z7408 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3708⟩,⟨⟨Z569,(R Z4941 u76 76),Z569,Z569⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5658 u91 91),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2616 113),(R (R Z7575 u24 24) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R Z4016 u102 102)⟩,⟨⟨Z960,Z5084,Z960,Z960⟩,⟨(R Z1867 u104 104),Z6795,(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u113 Z2928 113),Z4210⟩⟩,⟨⟨⟨Z177,(R Z4651 u106 106),Z177,Z177⟩,⟨(R u93 Z1299 93),Z5258,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u60 Z2248 60),(R (R Z7227 u24 24) u88 88),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3452⟩,⟨⟨Z380,Z4833,Z380,Z380⟩,⟨(R u93 Z1484 93),(R Z5466 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2509 113),(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3759⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R Z4975 u76 76),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5710 u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R Z2676 u124 124),(R (R Z7648 u24 24) u88 88),(R Z2676 u124 124),(R Z2676 u124 124)⟩,(R (R Z4074 u76 76) u91 91)⟩,⟨⟨Z1003,Z5117,Z1003,Z1003⟩,⟨(R u103 Z2022 103),Z6830,(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2999,Z4290⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4327,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1018,(R Z5127 u91 91),Z1018,Z1018⟩,⟨(R (R u103 Z2027 103) u104 104),Z6842,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R u60 Z3009 60)⟩,⟨⟨(R Z188 u76 76),Z4675,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1329,(R Z5270 u106 106),Z1329,Z1329⟩,⟨Z2255,(R (R Z7233 u24 24) u88 88),Z2255,Z2255⟩,Z3460⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z4842 u91 91) u106 106),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1493 93),(R Z5490 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2514 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3765⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R (R Z4984 u76 76) u106 106),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R Z1787 u39 39),(R Z5720 u102 102),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2708 113),(R (R Z7667 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z4080 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4442 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1070 93),(R Z5159 u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2083,(R (R Z6920 u24 24) u88 88),Z2083,Z2083⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z264,Z4752,Z264,Z264⟩,⟨Z1357,Z5330,Z1357,Z1357⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z7300 u16 16) u80 80),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3564⟩,⟨⟨Z478,(R Z4885 u106 106),Z478,Z478⟩,⟨(R u93 Z1531 93),(R Z5553 u102 102),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2532 49),(R (R Z7468 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3868⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5015 u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u40 Z1823 40),(R (R Z6716 u16 16) u80 80),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R (R Z2785 u102 102) u126 126),Z7703,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩,Z4123⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4514,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1142 u88 88),Z5212,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2198,Z6987,Z2198,Z2198⟩,(R u128 (R (R (R Z3312 u124 124) u126 126) u127 127) 128)⟩,⟨⟨(R Z298 u102 102),(R Z4775 u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u60 Z1417 60),Z5378,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7383,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3635⟩,⟨⟨Z531,(R Z4924 u76 76),Z531,Z531⟩,⟨(R u93 Z1593 93),(R (R Z5618 u102 102) u106 106),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2588 49),(R (R Z7506 u24 24) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3979⟩,⟨⟨Z922,Z5063,Z922,Z922⟩,⟨Z1847,(R (R Z6779 u16 16) u80 80),Z1847,Z1847⟩,⟨(R u40 Z2843 40),Z7776,(R u40 Z2843 40),(R u40 Z2843 40)⟩,Z4167⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4567,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1192,(R Z5240 u106 106),Z1192,Z1192⟩,⟨Z2237,(R (R Z7189 u16 16) u80 80),Z2237,Z2237⟩,Z3359⟩,⟨⟨(R u103 Z341 103),(R Z4804 u102 102),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R (R (R Z1462 u76 76) u91 91) u124 124),(R (R Z5445 u91 91) u102 102),(R (R (R Z1462 u76 76) u91 91) u124 124),(R (R (R Z1462 u76 76) u91 91) u124 124)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7417 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3716⟩,⟨⟨Z580,(R Z4952 u76 76),Z580,Z580⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5673 u91 91) u102 102) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u60 Z2646 60),Z7591,(R u60 Z2646 60),(R u60 Z2646 60)⟩,Z4035⟩,⟨⟨(R Z984 u91 91),(R Z5093 u102 102),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6811,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2946,(R Z4220 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4350,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1025,(R Z5132 u91 91),Z1025,Z1025⟩,⟨(R u40 Z2042 40),Z6849,(R u40 Z2042 40),(R u40 Z2042 40)⟩,(R (R (R Z3048 u91 91) u124 124) u127 127)⟩,⟨⟨(R Z193 u76 76),(R Z4736 u76 76),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1335,(R Z5279 u102 102),Z1335,Z1335⟩,⟨(R u60 Z2259 60),Z7243,(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3465⟩,⟨⟨(R u65 Z434 65),Z4849,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1502 29),(R (R Z5523 u91 91) u102 102),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2518 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3800⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z4992 u76 76) u91 91),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u103 Z1796 103),Z5739,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2731 u125 125),(R (R Z7671 u24 24) u88 88),(R Z2731 u125 125),(R Z2731 u125 125)⟩,(R (R Z4088 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4454,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1083 93),(R Z5173 u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2128 109),(R (R Z6937 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u62 Z3176 62)⟩,⟨⟨Z270,Z4757,Z270,Z270⟩,⟨Z1368,Z5342,Z1368,Z1368⟩,⟨(R u109 Z2318 109),(R (R Z7332 u24 24) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3589⟩,⟨⟨(R Z506 u76 76),(R Z4906 u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1554 29),(R Z5587 u91 91),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2552 113),(R (R Z7474 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3876⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5023 u76 76) u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1828,(R (R Z6752 u24 24) u88 88),Z1828,Z1828⟩,⟨(R u63 Z2802 63),Z7720,(R u63 Z2802 63),(R u63 Z2802 63)⟩,Z4138⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4519 u102 102),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1146,Z5217,Z1146,Z1146⟩,⟨Z2211,(R (R Z7056 u24 24) u88 88),Z2211,Z2211⟩,Z3321⟩,⟨⟨Z314,Z4784,Z314,Z314⟩,⟨(R u60 Z1422 60),(R Z5397 u106 106),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R (R (R Z2381 u102 102) u106 106) u126 126),(R (R Z7400 u16 16) u80 80),(R (R (R Z2381 u102 102) u106 106) u126 126),(R (R (R Z2381 u102 102) u106 106) u126 126)⟩,Z3644⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R (R Z4928 u76 76) u102 102),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5633 u106 106),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2603 113),Z7519,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3986⟩,⟨⟨Z930,Z5073,Z930,Z930⟩,⟨Z1854,(R (R Z6783 u16 16) u80 80),Z1854,Z1854⟩,⟨(R u128 Z2868 128),Z7785,(R u128 Z2868 128),(R u128 Z2868 128)⟩,Z4176⟩⟩,⟨⟨⟨Z141,(R (R Z4594 u102 102) u106 106),Z141,Z141⟩,⟨(R Z1197 u88 88),(R Z5247 u91 91),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2241,(R (R Z7193 u16 16) u80 80),Z2241,Z2241⟩,Z3395⟩,⟨⟨(R u103 Z346 103),(R Z4814 u91 91),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u29 Z1468 29),Z5454,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u128 Z2473 128),(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),(R u128 Z2473 128),(R u128 Z2473 128)⟩,Z3733⟩,⟨⟨Z589,(R (R Z4959 u76 76) u106 106),Z589,Z589⟩,⟨Z1723,(R (R Z5687 u91 91) u106 106),Z1723,Z1723⟩,⟨Z2661,(R (R Z7637 u24 24) u88 88),Z2661,Z2661⟩,(R Z4055 u76 76)⟩,⟨⟨Z989,Z5098,Z989,Z989⟩,⟨(R u40 Z1937 40),(R (R Z6820 u24 24) u88 88),(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R u60 Z2962 60),Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4378,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1035,(R Z5139 u102 102),Z1035,Z1035⟩,⟨(R u40 Z2046 40),Z6854,(R u40 Z2046 40),(R u40 Z2046 40)⟩,(R u60 Z3056 60)⟩,⟨⟨(R u65 Z227 65),(R Z4740 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1345,(R Z5293 u106 106),Z1345,Z1345⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z7255,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,Z3495⟩,⟨⟨(R u65 Z447 65),Z4855,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1506 29),(R Z5528 u91 91),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2523 49),(R (R Z7448 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3830⟩,⟨⟨Z767,(R (R Z4998 u76 76) u91 91),Z767,Z767⟩,⟨(R u103 Z1808 103),(R Z5769 u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u62 Z2749 62),(R (R Z7679 u24 24) u88 88),(R u62 Z2749 62),(R u62 Z2749 62)⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4486 u91 91) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1116 u24 24),(R Z5196 u91 91),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2157,(R (R Z6943 u16 16) u80 80),Z2157,Z2157⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨Z284,Z4763,Z284,Z284⟩,⟨Z1375,(R Z5352 u91 91),Z1375,Z1375⟩,⟨Z2329,(R (R Z7339 u24 24) u88 88),Z2329,Z2329⟩,Z3614⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4910 u76 76),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u29 Z1564 29),Z5598,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2556 113),(R (R Z7483 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3880⟩,⟨⟨Z900,(R (R Z5037 u76 76) u106 106),Z900,Z900⟩,⟨Z1832,Z6758,Z1832,Z1832⟩,⟨Z2817,Z7735,Z2817,Z2817⟩,Z4147⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4528 u106 106),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1161,Z5225,Z1161,Z1161⟩,⟨Z2219,(R (R Z7108 u24 24) u88 88),Z2219,Z2219⟩,Z3331⟩,⟨⟨Z329,Z4789,Z329,Z329⟩,⟨Z1427,Z5408,Z1427,Z1427⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z7405 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3690⟩,⟨⟨(R (R Z563 u76 76) u91 91),(R Z4933 u76 76),(R (R Z563 u76 76) u91 91),(R (R Z563 u76 76) u91 91)⟩,⟨(R u128 Z1639 128),(R Z5653 u91 91),(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u113 Z2613 113),Z7546,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4007⟩,⟨⟨Z936,(R Z5081 u106 106),Z936,Z936⟩,⟨Z1864,(R (R Z6788 u16 16) u80 80),Z1864,Z1864⟩,⟨(R u49 Z2895 49),Z7830,(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4200⟩⟩,⟨⟨⟨Z164,(R Z4603 u102 102),Z164,Z164⟩,⟨(R u29 Z1255 29),(R Z5252 u91 91),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u60 Z2245 60),(R (R Z7198 u16 16) u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3434⟩,⟨⟨(R u40 Z360 40),Z4828,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u29 Z1474 29),Z5459,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2506 113),(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3741⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R Z4968 u76 76),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨Z1737,(R Z5694 u91 91),Z1737,Z1737⟩,⟨Z2670,(R (R Z7641 u24 24) u88 88),Z2670,Z2670⟩,(R Z4065 u76 76)⟩,⟨⟨Z997,Z5110,Z997,Z997⟩,⟨(R u103 Z2016 103),(R (R Z6825 u24 24) u88 88),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R (R (R Z2995 u106 106) u124 124) u126 126),(R Z4266 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4422 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1040 u88 88),(R Z5148 u102 102),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u40 (R Z2052 u39 39) 40),Z6871,(R u40 (R Z2052 u39 39) 40),(R u40 (R Z2052 u39 39) 40)⟩,(R u60 Z3066 60)⟩,⟨⟨Z247,(R Z4745 u76 76),Z247,Z247⟩,⟨Z1349,(R Z5318 u102 102),Z1349,Z1349⟩,⟨(R u45 Z2298 45),Z7278,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3528⟩,⟨⟨Z471,(R (R Z4869 u102 102) u106 106),Z471,Z471⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5537,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2528 49),(R (R Z7456 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3860⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R Z5006 u76 76),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u40 Z1819 40),(R (R Z5798 u102 102) u106 106),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2773,Z7693,Z2773,Z2773⟩,(R Z4102 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4495 u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1128,Z5202,Z1128,Z1128⟩,⟨Z2161,(R (R Z6977 u24 24) u88 88),Z2161,Z2161⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z294,Z4771,Z294,Z294⟩,⟨Z1383,(R Z5366 u106 106),Z1383,Z1383⟩,⟨(R u45 Z2333 45),Z7346,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3619⟩,⟨⟨Z518,(R Z4916 u76 76),Z518,Z518⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5608 u102 102),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2578 49),Z7494,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3884⟩,⟨⟨Z907,Z5058,Z907,Z907⟩,⟨(R u40 Z1836 40),(R (R Z6767 u24 24) u88 88),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u103 Z2832 103),Z7748,(R u103 Z2832 103),(R u103 Z2832 103)⟩,(R Z4155 u102 102)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4555 u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1172 u24 24),Z5230,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2224,Z7118,Z2224,Z2224⟩,Z3339⟩,⟨⟨(R u103 Z333 103),Z4800,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u60 Z1431 60),(R Z5434 u102 102),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3710⟩,⟨⟨Z573,(R Z4942 u76 76),Z573,Z573⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5663 u91 91) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2617 113),(R (R Z7576 u24 24) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R Z4023 u106 106)⟩,⟨⟨Z968,Z5088,Z968,Z968⟩,⟨(R Z1869 u104 104),Z6799,(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u113 Z2933 113),Z4211⟩⟩,⟨⟨⟨Z179,(R Z4652 u106 106),Z179,Z179⟩,⟨(R Z1304 u91 91),(R Z5261 u106 106),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u60 Z2250 60),(R (R Z7228 u24 24) u88 88),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3454⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4834,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1485 93),(R (R Z5474 u102 102) u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2510 113),(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3760⟩,⟨⟨(R Z696 u13 13),(R (R Z4979 u76 76) u91 91),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R Z1761 u102 102),Z5711,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2678 u124 124),(R (R Z7649 u24 24) u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩,(R (R Z4075 u76 76) u91 91)⟩,⟨⟨Z1004,(R Z5118 u102 102),Z1004,Z1004⟩,⟨(R u103 Z2023 103),Z6832,(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u63 (R u60 Z3000 60) 63),Z4296⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24041 ok24041)
