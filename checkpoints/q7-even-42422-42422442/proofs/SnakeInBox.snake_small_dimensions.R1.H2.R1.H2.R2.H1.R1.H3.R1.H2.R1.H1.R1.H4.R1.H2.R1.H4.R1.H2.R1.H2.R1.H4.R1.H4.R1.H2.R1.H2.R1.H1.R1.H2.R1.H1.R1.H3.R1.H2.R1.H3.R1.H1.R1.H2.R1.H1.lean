import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s32424 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211625) (lf 8560172037099036901396) (lf 57349)) (node (lf 10773348923200854310916) (lf 83568655319064) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15436669122) (lf 1008901980485697582) (lf 15436669122) (lf 15436669122)) (node (lf 15638249700) (lf 1130522264866586662) (lf 15638249700) (lf 15638249700))) (node (node (lf 9739988966106397196292) (lf 107214597963806) (lf 891802890870849572) (lf 9739988966106397196292)) (node (lf 61026049777679) (lf 9298167903037351002136) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510190665) (lf 1135012667535769664) (lf 6510190665) (lf 6510190665)) (node (lf 141303419363565) (lf 1130533262130511942) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 26939175854089) (lf 107214598225974) (lf 1044943972181000240) (lf 26939175854089)) (node (lf 31339772796967) (lf 5772001310) (lf 31339772796967) (lf 31339772796967)) (node (lf 103971162662587912732344344) (lf 140747891343368) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1711436585126035516) (lf 1044909887320358920) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 819738705199775878) (lf 79170071937040) (lf 9076870048736472842308) (lf 819738705199775878)) (node (lf 499765) (lf 704590) (lf 499765) (lf 499765)) (node (lf 1925349) (lf 1130504671472320532) (lf 1925349) (lf 1925349)) (node (lf 3309863) (lf 675618012652552206) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335443) (lf 3449251) (lf 9076870022348193775636) (lf 1335443)) (node (lf 100617059360903) (lf 774702704026288152) (lf 100617059360903) (lf 100617059360903)) (node (lf 7047028805) (lf 954862082686779444) (lf 7047028805) (lf 7047028805)) (node (lf 139104396091627) (lf 118757658394672) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9597722763) (lf 138546787147806) (lf 8707745998485074772004) (lf 9597722763)) (node (lf 26941189365777) (lf 810742494416699422) (lf 26941189365777) (lf 26941189365777)) (node (lf 16309182611) (lf 1135023662652096584) (lf 16309182611) (lf 16309182611)) (node (lf 8389566517) (lf 1130538760896692312) (lf 8389566517) (lf 8389566517))) (node (node (lf 79724123619464) (lf 112163272884296) (lf 1108015258624950320) (lf 79724123619464)) (node (lf 7010591510958326464662) (lf 105564659515436) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827019) (lf 972862741059141644) (lf 1827019) (lf 1827019)) (node (lf 141304224555201) (lf 8707754990291166740488) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 5973155865) (lf 131951059927056) (lf 8707908156658962727000) (lf 5973155865)) (node (lf 516151) (lf 783720898397323308) (lf 516151) (lf 516151)) (node (lf 7852597349) (lf 85222217875478) (lf 7852597349) (lf 7852597349)) (node (lf 3522871) (lf 1153012773601722382) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11074084997) (lf 3539327) (lf 9076545764274534137878) (lf 11074084997)) (node (lf 1417261) (lf 8264952076524132401176) (lf 1417261) (lf 1417261)) (node (lf 5167947789) (lf 8855301946572114755638) (lf 5167947789) (lf 5167947789)) (node (lf 8855504637150434525356) (lf 891813891691561016) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 112709673787525) (lf 14228676692) (lf 1153049058962374692) (lf 112709673787525)) (node (lf 12148170899) (lf 98960878764062) (lf 12148170899) (lf 12148170899)) (node (lf 121510599237781) (lf 9298239993616737894484) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986896951) (lf 1108015261108060268) (lf 7986896951) (lf 7986896951))) (node (node (lf 3556974613) (lf 13086933070) (lf 9076689898154307928120) (lf 3556974613)) (node (lf 106115288719513) (lf 100067638165556) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101305045) (lf 1130493675953225742) (lf 15101305045) (lf 15101305045)) (node (lf 3227913) (lf 639588116121894924) (lf 3227913) (lf 3227913))) (node (node (lf 972878684850651272) (lf 810727102596153360) (lf 9076870070726705397868) (lf 972878684850651272)) (node (lf 1153027620231151800) (lf 918828887218683948) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547813) (lf 1130538756467507222) (lf 16443547813) (lf 16443547813)) (node (lf 3211591) (lf 8560262105793049591822) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4764852231) (lf 89620398850072) (lf 9076770944255903072278) (lf 4764852231)) (node (lf 130303739076749) (lf 1008889885857742872) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302214727) (lf 1080963973643943990) (lf 5302214727) (lf 5302214727)) (node (lf 1080995317913796782) (lf 1044942876092203076) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 81605370723237347941498886) (lf 1008913530458210348) (lf 9076861025044543668262) (lf 81605370723237347941498886)) (node (lf 101716973740197) (lf 105558351282206) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038939215151174) (lf 882790748243132424) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852597337) (lf 7231790284410349322248) (lf 7852597337) (lf 7852597337))) (node (node (lf 954862087250813060) (lf 6346364587667236257808) (lf 8560181070686570725444) (lf 954862087250813060)) (node (lf 1564843) (lf 116561118134336) (lf 1564843) (lf 1564843)) (node (lf 794713) (lf 1130533258372415502) (lf 794713) (lf 794713)) (node (lf 3490077) (lf 7969876222341210996748) (lf 3490077) (lf 3490077))) (node (node (lf 532497) (lf 9298077826646756917264) (lf 532497) (lf 532497)) (node (lf 97926090784102505085681668) (lf 8855256906177794457646) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638257863) (lf 1130533259848810532) (lf 15638257863) (lf 15638257863)) (node (lf 3408215) (lf 1153003977911222292) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1106053) (lf 3195245) (lf 8560181044298291658772) (lf 1106053)) (node (lf 125906229436549) (lf 98966247473176) (lf 125906229436549) (lf 125906229436549)) (node (lf 126457193447558) (lf 8855392014166615818286) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040960235) (lf 1130533259983028262) (lf 16040960235) (lf 16040960235))) (node (node (lf 9740205143287027277830) (lf 112155286855710) (lf 1098968476816900132) (lf 9740205143287027277830)) (node (lf 96218744414351) (lf 12080021534) (lf 96218744414351) (lf 96218744414351)) (node (lf 7583899665) (lf 9298113881832055013440) (lf 7583899665) (lf 7583899665)) (node (lf 140753663541484) (lf 1130537660177088582) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 3288473615) (lf 105557948653632) (lf 140750776483888) (lf 3288473615)) (node (lf 65424767508503) (lf 116554004594718) (lf 65424767508503) (lf 65424767508503)) (node (lf 123159866671256) (lf 698140415009931276) (lf 123159866671256) (lf 123159866671256)) (node (lf 9445872513900345131228) (lf 7305739390291907379208) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1677910037) (lf 1134986279256309776) (lf 8781623065464292442182) (lf 1677910037)) (node (lf 1024061) (lf 14227783764) (lf 1024061) (lf 1024061)) (node (lf 1925351) (lf 1044920335634071572) (lf 1925351) (lf 1925351)) (node (lf 3457327) (lf 9076473702282449567758) (lf 3457327) (lf 3457327)))) (node (node (node (lf 872488965) (lf 3391869) (lf 6125057705276382412822) (lf 872488965)) (node (lf 1035923583015338118) (lf 9297933715856727310360) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259970569) (lf 9298077846437966217268) (lf 57729259970569) (lf 57729259970569)) (node (lf 130307900154029) (lf 129752774836272) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13624270987) (lf 11678277678) (lf 8707755005684329529380) (lf 13624270987)) (node (lf 62125695688721) (lf 94563771711518) (lf 62125695688721) (lf 62125695688721)) (node (lf 64327135158293) (lf 1135039055815114824) (lf 64327135158293) (lf 64327135158293)) (node (lf 134706483601589) (lf 1071984265065775208) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 9731932296) (lf 13086933064) (lf 1108019656671526960) (lf 9731932296)) (node (lf 9076653869361651826838) (lf 11543429164) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056403) (lf 1062934733606715404) (lf 2056403) (lf 2056403)) (node (lf 141304157438144) (lf 1153030365385375752) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 119307280507029) (lf 774698305577123856) (lf 9076861052532334362712) (lf 119307280507029)) (node (lf 12953575607) (lf 7527082324569524437036) (lf 12953575607) (lf 12953575607)) (node (lf 7315693605) (lf 891797948437413910) (lf 7315693605) (lf 7315693605)) (node (lf 3506491) (lf 7969822180245194080270) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221601413) (lf 878301992559493136) (lf 1071939182068629526) (lf 13221601413)) (node (lf 26941055082509) (lf 7527091320773662916632) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871749) (lf 1080963973643829302) (lf 130305886871749) (lf 130305886871749)) (node (lf 1957999) (lf 1062950677531951160) (lf 1957999) (lf 1957999))) (node (node (lf 918813498284261508) (lf 15033172035) (lf 1107976775717486630) (lf 918813498284261508)) (node (lf 16308920467) (lf 98961818288158) (lf 16308920467) (lf 16308920467)) (node (lf 134704470204565) (lf 1130480481410842632) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986667575) (lf 1130537662861443182) (lf 7986667575) (lf 7986667575))) (node (node (lf 99516071190675) (lf 116561319477332) (lf 9076770962947600744504) (lf 99516071190675)) (node (lf 105565532897432) (lf 123157382692916) (lf 105565532897432) (lf 105565532897432)) (node (lf 16980353237) (lf 137998239137806) (lf 16980353237) (lf 16980353237)) (node (lf 3195149) (lf 6051207673089068548108) (lf 3195149) (lf 3195149))) (node (node (lf 1279072875734794252) (lf 819734302253563920) (lf 1153056760375722092) (lf 1279072875734794252)) (node (lf 565315) (lf 1080958476085739564) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 90170355744804) (lf 7449944167) (lf 7449944167)) (node (lf 3342663) (lf 8707908115977032499214) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9597689991) (lf 107212584960024) (lf 9076861016248450646038) (lf 9597689991)) (node (lf 1062952877763674252) (lf 918817892639277080) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7449731087) (lf 1080969471201968192) (lf 7449731087) (lf 7449731087)) (node (lf 131407344877742) (lf 1071964473856475204) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 783705509597364358) (lf 95668451000366) (lf 972878680487821360) (lf 783705509597364358)) (node (lf 101716973625493) (lf 1080969471201902622) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 972862740790706184) (lf 1777753) (lf 1777753)) (node (lf 1693418338862825560) (lf 1153002877594271752) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 47832447000599) (lf 7526956208386795044880) (lf 1153030369411907652) (lf 47832447000599)) (node (lf 1466523) (lf 138551351017536) (lf 1466523) (lf 1466523)) (node (lf 123709958095064) (lf 1107970730014720014) (lf 123709958095064) (lf 123709958095064)) (node (lf 3440927) (lf 8707754992490189996044) (lf 3440927) (lf 3440927))) (node (node (lf 10625756967207314849808) (lf 1134986279256702992) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 125908377247941) (lf 864786791738638382) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911015) (lf 1107975678689460260) (lf 16040911015) (lf 16040911015)) (node (lf 3277145) (lf 7305649324896429572116) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1597573) (lf 3244399) (lf 1153030366190682132) (lf 1597573)) (node (lf 1026919682161262724) (lf 10201186328) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 40136939708425) (lf 7527091336166825705524) (lf 40136939708425) (lf 40136939708425)) (node (lf 68726792478765) (lf 1130538757541249062) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 684626317392527492) (lf 13086867486) (lf 7969822192339821985828) (lf 684626317392527492)) (node (lf 131403384938639) (lf 13690830878) (lf 131403384938639) (lf 131403384938639)) (node (lf 12396716473472877395984) (lf 9298167925027583557696) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 16577896691) (lf 140754334302278) (lf 16577896691) (lf 16577896691))) (node (node (lf 3288473613) (lf 954870336271843392) (lf 1098997064119550000) (lf 3288473613)) (node (lf 93696104730989123407855654) (lf 123151745466398) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 680011) (lf 1130494775330652172) (lf 680011) (lf 680011)) (node (lf 9335178535360133824700) (lf 7969876220142187741192) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 31337759301641) (lf 100065222246416) (lf 8781695123058330501190) (lf 31337759301641)) (node (lf 12685058221) (lf 15033172054) (lf 12685058221) (lf 12685058221)) (node (lf 1990891) (lf 1098963531162615828) (lf 1990891) (lf 1990891)) (node (lf 3244337) (lf 7231862345302922264590) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1409392645) (lf 3506557) (lf 7305649325995941199894) (lf 1409392645)) (node (lf 3154485291) (lf 783709903817916440) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745161) (lf 9298113875234985246772) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104396091597) (lf 134150821412912) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5167489035) (lf 12215148598) (lf 1153030367264423972) (lf 5167489035)) (node (lf 11215908654132681342992) (lf 819750793317302302) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 64327672045589) (lf 1080976068271849548) (lf 64327672045589) (lf 64327672045589)) (node (lf 134705544077493) (lf 1108013062084804712) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12013707411) (lf 954875284275494988) (lf 7969876246530466807864) (lf 12013707411)) (node (lf 3825655861) (lf 100067235512366) (lf 3825655861) (lf 3825655861)) (node (lf 9224371956932425629850) (lf 1098963530625744908) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3260675) (lf 8707908112678497615880) (lf 3260675) (lf 3260675))) (node (node (lf 101715094446217) (lf 8855211853688846254096) (lf 8781713156148537688168) (lf 101715094446217)) (node (lf 1581121) (lf 7527091331768779194412) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 1044920335768289302) (lf 15906709733) (lf 15906709733)) (node (lf 3547567) (lf 7305793436785970806798) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7231862348606289805445) (lf 83567380250648) (lf 8560172038198548529174) (lf 7231862348606289805445)) (node (lf 59926403915789) (lf 8855256894083166552088) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793800333) (lf 8855355989767643299894) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856700463) (lf 1130537659237564472) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 918828891648401540) (lf 16913031292) (lf 9076680881059448520742) (lf 918828891648401540)) (node (lf 29140480991253) (lf 864791188308672542) (lf 29140480991253) (lf 29140480991253)) (node (lf 9002984002601856041108) (lf 698140414741495816) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 135805928259766) (lf 1108019659154571380) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 117108257235077) (lf 131948912230467) (lf 9003074058645175894072) (lf 117108257235077)) (node (lf 417835) (lf 12214403126) (lf 417835) (lf 417835)) (node (lf 6510338079) (lf 1130511268139532302) (lf 6510338079) (lf 6510338079)) (node (lf 3326223) (lf 7969732107153134878732) (lf 3326223) (lf 3326223))) (node (node (lf 253969) (lf 8265006115321614434320) (lf 253969) (lf 253969)) (node (lf 1614019) (lf 810743595270570030) (lf 1614019) (lf 1614019)) (node (lf 7986864231) (lf 882795697320525860) (lf 7986864231) (lf 7986864231)) (node (lf 3211601) (lf 9076870019049658892302) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10134610055) (lf 1135014318682636312) (lf 747687701318516772) (lf 10134610055)) (node (lf 26941189349415) (lf 83568655712280) (lf 26941189349415) (lf 26941189349415)) (node (lf 6510207053) (lf 918839882871832640) (lf 6510207053) (lf 6510207053)) (node (lf 7584211049) (lf 1130538759554515012) (lf 7584211049) (lf 7584211049))) (node (node (lf 95667176464518) (lf 954870335466537012) (lf 1107986671322202160) (lf 95667176464518)) (node (lf 134702322458773) (lf 5771952158) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287348761) (lf 1062934733338279944) (lf 53332287348761) (lf 53332287348761)) (node (lf 1693417238545760312) (lf 738665108900970504) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 47832447049751) (lf 8855121781696298680336) (lf 9002983993249698086980) (lf 47832447049751)) (node (lf 2056347) (lf 704584) (lf 2056347) (lf 2056347)) (node (lf 843877) (lf 698140415546802196) (lf 843877) (lf 843877)) (node (lf 3195173) (lf 9076770938758344933388) (lf 3195173) (lf 3195173))) (node (node (lf 417827) (lf 774702701744472088) (lf 417827) (lf 417827)) (node (lf 1026932878448541828) (lf 95662746697774) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870068535266164902) (lf 91269867372582) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490139) (lf 1098959680723877908) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 9076843000750429503508) (lf 1597575)) (node (lf 10846928735012479320070) (lf 138548666662936) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57730333745223) (lf 7822284277342989189172) (lf 57730333745223) (lf 57730333745223)) (node (lf 68726792429613) (lf 107762541953072) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 83572548509830) (lf 13086933022) (lf 1153022670682914852) (lf 83572548509830)) (node (lf 1071961176664260750) (lf 15033171998) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7718232147) (lf 123151745400904) (lf 7718232147) (lf 7718232147)) (node (lf 16309182643) (lf 1130533263338471512) (lf 16309182643) (lf 16309182643))) (node (node (lf 139273) (lf 1080971125838446656) (lf 1099005860212703280) (lf 139273)) (node (lf 101717107859607) (lf 1135039055815114782) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810635) (lf 882790748511567884) (lf 1810635) (lf 1810635)) (node (lf 210014103650366) (lf 9076680864566774104072) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 31337759285257) (lf 9664315408) (lf 9076861042636729712710) (lf 31337759285257)) (node (lf 1564735) (lf 138553498501216) (lf 1564735) (lf 1564735)) (node (lf 1990819) (lf 738675561106538518) (lf 1990819) (lf 1990819)) (node (lf 3522869) (lf 8781388847497343172622) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630683653) (lf 3408255) (lf 9002749780780306956310) (lf 4630683653)) (node (lf 15772000427) (lf 7527082313574408159256) (lf 15772000427) (lf 15772000427)) (node (lf 13758980235) (lf 7527136373262611120182) (lf 13758980235) (lf 13758980235)) (node (lf 130307497500845) (lf 17181138992) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 81000834017446539126980612) (lf 13691805772) (lf 9076770951952484466724) (lf 81000834017446539126980612)) (node (lf 11216124835161333661712) (lf 95663283355678) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 102762974726248130400518164) (lf 123151745466446) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1103514964915290292) (lf 1071986464089030764) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 14161436819) (lf 1080976073842098252) (lf 7969885253729721565240) (lf 14161436819)) (node (lf 3825639449) (lf 11677581358) (lf 3825639449) (lf 3825639449)) (node (lf 761941) (lf 698139315632504846) (lf 761941) (lf 761941)) (node (lf 3514795) (lf 9076861008551869251592) (lf 3514795) (lf 3514795))) (node (node (lf 828746454143238280) (lf 7822203192758487072784) (lf 1153052362060709992) (lf 828746454143238280)) (node (lf 141300197744825) (lf 8265006130714777223212) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443613413) (lf 1071941933532561430) (lf 16443613413) (lf 16443613413)) (node (lf 3260741) (lf 8560181040999756775438) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2617319431) (lf 819744752580083736) (lf 9002902903167637831702) (lf 2617319431)) (node (lf 95119232770189) (lf 8855301930079440338968) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062962225558880396) (lf 1080963973643878454) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 110620845065368920025317422) (lf 891820488761327684) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 43433863553039) (lf 918841537910636588) (lf 1153030367398641702) (lf 43433863553039)) (node (lf 64325255864341) (lf 1080963973643681822) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106488855) (lf 1130494775062216712) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986913337) (lf 630578717843881992) (lf 7986913337) (lf 7986913337))) (node (node (lf 954846693886673028) (lf 1135030264486920288) (lf 9076897063737167347768) (lf 954846693886673028)) (node (lf 1548459) (lf 131953610063926) (lf 1548459) (lf 1548459)) (node (lf 778319) (lf 1130522263255973902) (lf 778319) (lf 778319)) (node (lf 3211543) (lf 972854491231944716) (lf 3211543) (lf 3211543))) (node (node (lf 6510092319) (lf 79170609152016) (lf 6510092319) (lf 6510092319)) (node (lf 1613893) (lf 819750794525327406) (lf 1613893) (lf 1613893)) (node (lf 7986798631) (lf 1130522264732368932) (lf 7986798631) (lf 7986798631)) (node (lf 3391829) (lf 675621311187435540) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13355901063) (lf 95662008287262) (lf 7969741127546529169444) (lf 13355901063)) (node (lf 61026184060943) (lf 8855392002071987912728) (lf 61026184060943) (lf 61026184060943)) (node (lf 7583948873) (lf 954868679756595264) (lf 7583948873) (lf 7583948873)) (node (lf 62129722695729) (lf 1130522267014070342) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1140973581) (lf 1135014320561684532) (lf 1062957271447273520) (lf 1140973581)) (node (lf 9002839869819446395028) (lf 112155958018078) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287332377) (lf 1098963530357309448) (lf 53332287332377) (lf 53332287332377)) (node (lf 2072701) (lf 8560036922513145774088) (lf 2072701) (lf 2072701))) (node (node (lf 100615582834823) (lf 783705503086919696) (lf 9076843027138708570180) (lf 100615582834823)) (node (lf 4362575917) (lf 123158993305676) (lf 4362575917) (lf 4362575917)) (node (lf 843843) (lf 1130494775867523092) (lf 843843) (lf 843843)) (node (lf 3162407) (lf 5534689832924518449166) (lf 3162407) (lf 3162407))) (node (node (lf 1466531) (lf 83567715794968) (lf 1466531) (lf 1466531)) (node (lf 47834058006599) (lf 918829986730311726) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282160193960349040712) (lf 1130511269750145062) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3195235) (lf 8560117993903508357140) (lf 3195235) (lf 3195235)))))) (node (node (node (node (node (lf 90119) (lf 3228009) (lf 9002893894868871446548) (lf 90119)) (node (lf 10773348927598900822020) (lf 1008889885857398808) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13356253318) (lf 1080959575597367342) (lf 13356253318) (lf 13356253318)) (node (lf 16108036326) (lf 1044926383417786406) (lf 16108036326) (lf 16108036326))) (node (node (lf 79791760533807327459983364) (lf 105557613084702) (lf 972867685371478052) (lf 79791760533807327459983364)) (node (lf 91277957943850287122169894) (lf 9298239960631389061144) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7583932489) (lf 954868679890862144) (lf 7583932489) (lf 7583932489)) (node (lf 141303419363561) (lf 1071965573368102982) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1140973577) (lf 1008906383028650038) (lf 1062958370958917680) (lf 1140973577)) (node (lf 31339772796951) (lf 123151745400862) (lf 31339772796951) (lf 31339772796951)) (node (lf 123709622493337) (lf 140754333794312) (lf 123709622493337) (lf 123709622493337)) (node (lf 14020088509751603462204) (lf 1107960283043069960) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 100065759912070) (lf 954842291477135376) (lf 1153055658179723332) (lf 100065759912070)) (node (lf 8389107765) (lf 15033172046) (lf 8389107765) (lf 8389107765)) (node (lf 1990885) (lf 882790749048438804) (lf 1990885) (lf 1990885)) (node (lf 3326247) (lf 7305586271203111387150) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597587) (lf 3187075) (lf 9076897043945958047764) (lf 1597587)) (node (lf 127005875364007) (lf 774702704563159064) (lf 127005875364007) (lf 127005875364007)) (node (lf 4899512329) (lf 1008905279020531764) (lf 4899512329) (lf 4899512329)) (node (lf 132507057873101) (lf 138003205521456) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 11476770955) (lf 138551552344094) (lf 9002893903664964468772) (lf 11476770955)) (node (lf 62125695688749) (lf 819749693805658142) (lf 62125695688749) (lf 62125695688749)) (node (lf 1089987672217763986) (lf 123151745466440) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 7852433461) (lf 140754334449752) (lf 7852433461) (lf 7852433461))) (node (node (lf 79724123619464) (lf 5235081251) (lf 1099009158747635760) (lf 79724123619464)) (node (lf 9076653869361651925158) (lf 11543314476) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056415) (lf 1130522263121756172) (lf 2056415) (lf 2056415)) (node (lf 141303419248833) (lf 8781541966586139164680) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 48932092846089) (lf 138548129792016) (lf 8781695132953935151192) (lf 48932092846089)) (node (lf 4228243487) (lf 8855220876281263800364) (lf 4228243487) (lf 4228243487)) (node (lf 7047258181) (lf 137998776008726) (lf 7047258181) (lf 7047258181)) (node (lf 3359035) (lf 972855590743572494) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221568645) (lf 878285499884830736) (lf 891795194289455126) (lf 13221568645)) (node (lf 26941055131685) (lf 8855247886883911794712) (lf 26941055131685) (lf 26941055131685)) (node (lf 7315496973) (lf 9298023804341949300790) (lf 7315496973) (lf 7315496973)) (node (lf 9298240007368015970476) (lf 1130512370469748792) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 112711552868493) (lf 1335382) (lf 9076861023945032040484) (lf 112711552868493)) (node (lf 16308936883) (lf 918833285130780702) (lf 16308936883) (lf 16308936883)) (node (lf 134704738771141) (lf 1135030259721961558) (lf 134704738771141) (lf 134704738771141)) (node (lf 974935) (lf 1130538762238869612) (lf 974935) (lf 974935))) (node (node (lf 5704458261) (lf 131954482479182) (lf 1153030368606601272) (lf 5704458261)) (node (lf 106115288703129) (lf 105565196386356) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101305037) (lf 747682759824424974) (lf 15101305037) (lf 15101305037)) (node (lf 3293449) (lf 8781289767206029213708) (lf 3293449) (lf 3293449))) (node (node (lf 1269907) (lf 810727102998806544) (lf 1153052362329145452) (lf 1269907)) (node (lf 140750441922748) (lf 7822338316140471222316) (lf 140750441922748) (lf 140750441922748)) (node (lf 15369543845) (lf 140754333909014) (lf 15369543845) (lf 15369543845)) (node (lf 3227975) (lf 8781623034677966864398) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2617434119) (lf 107212584894488) (lf 8707908120375079010326) (lf 2617434119)) (node (lf 846771849111306380) (lf 1080947480969412632) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6375989319) (lf 9298167919530025418806) (lf 6375989319) (lf 6375989319)) (node (lf 1080995317913796782) (lf 1130531062973005892) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 81605370723245044590043142) (lf 1080971124496269356) (lf 1153052357631524902) (lf 81605370723245044590043142)) (node (lf 134702591025331) (lf 954868679756480542) (lf 134702591025331) (lf 134702591025331)) (node (lf 103367511432038939215151126) (lf 1130511267736879112) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852597305) (lf 7305577260705321746440) (lf 7852597305) (lf 7852597305))) (node (node (lf 1237015) (lf 6420151563962208682000) (lf 8707755023276515573828) (lf 1237015)) (node (lf 1564827) (lf 12885606464) (lf 1564827) (lf 1564827)) (node (lf 141302345490649) (lf 1071941932995690510) (lf 141302345490649) (lf 141302345490649)) (node (lf 3522845) (lf 8560172032700990390284) (lf 3522845) (lf 3522845))) (node (node (lf 794641) (lf 954842291477528592) (lf 794641) (lf 794641)) (node (lf 97926681079912863791333380) (lf 864786790799114286) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257831) (lf 1071946881670430756) (lf 15638257831) (lf 15638257831)) (node (lf 3424599) (lf 738671705970737172) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1138821) (lf 3244397) (lf 8707754996888236507156) (lf 1138821)) (node (lf 810742502000967812) (lf 105563317338136) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4899528773) (lf 1008901980485763118) (lf 4899528773) (lf 4899528773)) (node (lf 15906726091) (lf 1071947981182058534) (lf 15906726091) (lf 15906726091))) (node (node (lf 9740205143287027277828) (lf 112163272884254) (lf 1107975676205858852) (lf 9740205143287027277828)) (node (lf 131403384971431) (lf 12214255646) (lf 131403384971431) (lf 131403384971431)) (node (lf 12396644405983100600336) (lf 1008911876090413120) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 140753663541480) (lf 1107994370387132486) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1140957193) (lf 107215269199936) (lf 1044953867785797680) (lf 1140957193)) (node (lf 30239992635415) (lf 1008922871206674462) (lf 30239992635415) (lf 30239992635415)) (node (lf 778333) (lf 738675560435449868) (lf 778333) (lf 778333)) (node (lf 9445872513900345131196) (lf 7969822176946659196936) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 13745439023113) (lf 94567664025616) (lf 9002983994349209714758) (lf 13745439023113)) (node (lf 12953559221) (lf 123159530176596) (lf 12953559221) (lf 12953559221)) (node (lf 1990887) (lf 1130531059751780372) (lf 1990887) (lf 1990887)) (node (lf 3522863) (lf 6125057700878335901710) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1409359877) (lf 3416479) (lf 738672805482364950) (lf 1409359877)) (node (lf 1035927981061849222) (lf 783709902878392344) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7047159881) (lf 1008905279020580916) (lf 7047159881) (lf 7047159881)) (node (lf 139104396091621) (lf 138004547862576) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7453250302387237781643) (lf 13087653934) (lf 8781541981979301953572) (lf 7453250302387237781643)) (node (lf 35737416605713) (lf 1008900880973791262) (lf 35737416605713) (lf 35737416605713)) (node (lf 64327403610181) (lf 1080976068271784012) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664461525) (lf 1130534363923857512) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1204243) (lf 138546787188803) (lf 140753863868464) (lf 1204243)) (node (lf 9076653868811560468630) (lf 123156845821996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728667) (lf 1130533258238197772) (lf 1728667) (lf 1728667)) (node (lf 3162371) (lf 8560262102494514708488) (lf 3162371) (lf 3162371))) (node (node (lf 101715094462601) (lf 7527046280379342618640) (lf 9076870059731589120088) (lf 101715094462601)) (node (lf 12953575599) (lf 810742496161595436) (lf 12953575599) (lf 12953575599)) (node (lf 7852564549) (lf 1130512368188047382) (lf 7852564549) (lf 7852564549)) (node (lf 3522875) (lf 8560117990604973473806) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074183301) (lf 918841536031588368) (lf 1107967979624464406) (lf 11074183301)) (node (lf 59926672416805) (lf 819738700300075032) (lf 59926672416805) (lf 59926672416805)) (node (lf 112713566560397) (lf 1135007169977581622) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584211047) (lf 1130533261190987832) (lf 7584211047) (lf 7584211047))) (node (node (lf 7527046280383705464964) (lf 15033983072) (lf 140748628820006) (lf 7527046280383705464964)) (node (lf 8929043885775664726162) (lf 1008905279020367902) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9003002018649834406084) (lf 698136016694919176) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577872102) (lf 1130538762373087342) (lf 16577872102) (lf 16577872102))) (node (node (lf 117108257235091) (lf 1008922877850550356) (lf 9003056044246666379320) (lf 117108257235091)) (node (lf 105565532881048) (lf 131953475846196) (lf 105565532881048) (lf 105565532881048)) (node (lf 16980353229) (lf 828747553117241358) (lf 16980353229) (lf 16980353229)) (node (lf 3244301) (lf 738667307924226060) (lf 3244301) (lf 3244301))) (node (node (lf 2080563215) (lf 7527136352371890192400) (lf 9076897093423981297774) (lf 2080563215)) (node (lf 581699) (lf 8265096202707324796972) (lf 581699) (lf 581699)) (node (lf 7986815079) (lf 137999715532836) (lf 7986815079) (lf 7986815079)) (node (lf 3457357) (lf 9003056021156922195982) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10134560903) (lf 1008913529116033048) (lf 9076870023447705403414) (lf 10134560903)) (node (lf 8707709974640019669132) (lf 8855355973274968883224) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 61028197523471) (lf 1135012667535720512) (lf 61028197523471) (lf 61028197523471)) (node (lf 1974385) (lf 1130534361507938372) (lf 1974385) (lf 1974385))) (node (node (lf 79174434898054) (lf 1135014320159031342) (lf 1044936275599491120) (lf 79174434898054)) (node (lf 134702591025317) (lf 1135012667535654942) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287348821) (lf 1130522262853320712) (lf 53332287348821) (lf 53332287348821)) (node (lf 1693418338862825528) (lf 7305586267904576503816) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 30238650327059) (lf 684626313432203280) (lf 8560262135479863541828) (lf 30238650327059)) (node (lf 2056371) (lf 13690830920) (lf 2056371) (lf 2056371)) (node (lf 140752589668572) (lf 1130538755930636302) (lf 140752589668572) (lf 140752589668572)) (node (lf 3490079) (lf 1153030365653811212) (lf 3490079) (lf 3490079))) (node (node (lf 303139) (lf 9298113855443775946768) (lf 303139) (lf 303139)) (node (lf 117111747289221) (lf 8265006131814288850990) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577781959) (lf 1130538757407031332) (lf 16577781959) (lf 16577781959)) (node (lf 3359067) (lf 7969732111551181389844) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 8560262109091584475156) (lf 1138823)) (node (lf 8412526040113556504708) (lf 116558433779736) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973286983) (lf 819754093462863924) (lf 5973286983) (lf 5973286983)) (node (lf 68727060930637) (lf 140754334040102) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 684626317392527492) (lf 116553870237726) (lf 8560118002699601379364) (lf 684626317392527492)) (node (lf 855780147877691534) (lf 639006) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12396716473472743178256) (lf 112155421147208) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 16443662547) (lf 1044953871208480856) (lf 16443662547) (lf 16443662547))) (node (node (lf 139277) (lf 105558888177728) (lf 1108004263508508720) (lf 139277)) (node (lf 93696104730989123407855638) (lf 131948912230430) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1558297154291384394) (lf 85221546786828) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 210014640652382) (lf 8560172030501967134728) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1677893641) (lf 105562780467216) (lf 9003056051943247773766) (lf 1677893641)) (node (lf 16980091061) (lf 16107044950) (lf 16980091061) (lf 16980091061)) (node (lf 1925315) (lf 1130537656821645332) (lf 1925315) (lf 1925315)) (node (lf 3309873) (lf 7305649321597894688782) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483134469) (lf 3539325) (lf 7969732112650693017622) (lf 2483134469)) (node (lf 3154468875) (lf 8855220865286147522584) (lf 3154468875) (lf 3154468875)) (node (lf 1663051) (lf 1008905279020646452) (lf 1663051) (lf 1663051)) (node (lf 139104396091565) (lf 138005084799024) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 3020038157) (lf 12886237248) (lf 8560262117887677497380) (lf 3020038157)) (node (lf 11216124835161333678124) (lf 864786790262095902) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 64327135043605) (lf 9298167931624653324364) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135041812513980628) (lf 1130538761970434152) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14161191059) (lf 112155958018115) (lf 8560172056890246201400) (lf 14161191059)) (node (lf 4362543159) (lf 105564793733166) (lf 4362543159) (lf 4362543159)) (node (lf 794717) (lf 1130537656284774412) (lf 794717) (lf 794717)) (node (lf 3350935) (lf 9076842994153359736840) (lf 3350935) (lf 3350935))) (node (node (lf 119307280490633) (lf 9297933711458680799248) (lf 9076861061328427384936) (lf 119307280490633)) (node (lf 4362575921) (lf 7527136367765052981292) (lf 4362575921) (lf 4362575921)) (node (lf 16443580645) (lf 1130531059885998102) (lf 16443580645) (lf 16443580645)) (node (lf 3178821) (lf 8560172033800502018062) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1105927) (lf 107212584501272) (lf 7969885235038023893014) (lf 1105927)) (node (lf 90673421238059478307651620) (lf 864774696573861912) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130305886822541) (lf 9298077847537477845046) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449960527) (lf 1107986673805738040) (lf 7449960527) (lf 7449960527))) (node (node (lf 1171471) (lf 783720904101576748) (lf 7969885243834116915238) (lf 1171471)) (node (lf 64324987412501) (lf 918834384642424862) (lf 64324987412501) (lf 64324987412501)) (node (lf 9003002017000365523092) (lf 738675560167014408) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577773750) (lf 1130538762775740532) (lf 16577773750) (lf 16577773750))) (node (node (lf 117110136316053) (lf 131954482479190) (lf 9076861034940148318264) (lf 117110136316053)) (node (lf 1414164371881738282) (lf 12214452278) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 6376054863) (lf 891797947900542990) (lf 6376054863) (lf 6376054863)) (node (lf 3195157) (lf 8560027917512914272268) (lf 3195157) (lf 3195157))) (node (node (lf 532511) (lf 9298023783451228373008) (lf 532511) (lf 532511)) (node (lf 1630403) (lf 810743595673223214) (lf 1630403) (lf 1630403)) (node (lf 7449927751) (lf 1130511269615927332) (lf 7449927751) (lf 7449927751)) (node (lf 3244369) (lf 1153052356020912142) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11208351879) (lf 1335326) (lf 6789149506826970382372) (lf 11208351879)) (node (lf 34637904994343) (lf 1008889885857792024) (lf 34637904994343) (lf 34637904994343)) (node (lf 7583948877) (lf 8265060184905422045248) (lf 7583948877) (lf 7583948877)) (node (lf 62129856913457) (lf 140750642962500) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 95667109314694) (lf 98966985949236) (lf 891820483057057840) (lf 95667109314694)) (node (lf 6936804533563976614036) (lf 123151745351710) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973401673) (lf 1130533257969762312) (lf 5973401673) (lf 5973401673)) (node (lf 2072827) (lf 7305649318299359805448) (lf 2072827) (lf 2072827))) (node (node (lf 84022336846697872777953286) (lf 9297843639466133225488) (lf 8707908145663846449220) (lf 84022336846697872777953286)) (node (lf 9224227824150015983770) (lf 15033172040) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 876645) (lf 738675560972320788) (lf 876645) (lf 876645)) (node (lf 3227941) (lf 9076861010750892507148) (lf 3227941) (lf 3227941))) (node (node (lf 1351843) (lf 783709901133430808) (lf 1351843) (lf 1351843)) (node (lf 1026937276495052932) (lf 954858784151896110) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1908841) (lf 137999849750566) (lf 1908841) (lf 1908841)) (node (lf 3539291) (lf 7231952420594004721684) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204363) (lf 3375481) (lf 9003074038853966594068) (lf 1204363)) (node (lf 10847144907794593103878) (lf 6641602569237720039448) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933166964745) (lf 9298023803242437673012) (lf 48933166964745) (lf 48933166964745)) (node (lf 68726792233005) (lf 138001863180336) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 83572548509828) (lf 123158389325854) (lf 7305793448880598712356) (lf 83572548509828)) (node (lf 1071961176664227982) (lf 16107044894) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5839151123) (lf 131948912164936) (lf 5839151123) (lf 5839151123)) (node (lf 9224480056519836713138) (lf 1130534362850115672) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3288473609) (lf 112155286896675) (lf 1108013059601662000) (lf 3288473609)) (node (lf 135802102669479) (lf 95669054717996) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056413) (lf 1130511268005314572) (lf 2056413) (lf 2056413)) (node (lf 1720439936224313406) (lf 1153029265873731592) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 48929945329673) (lf 116557896908816) (lf 1153051260267364422) (lf 48929945329673)) (node (lf 532543) (lf 138554572243056) (lf 532543) (lf 532543)) (node (lf 8929278100447367282850) (lf 1130493676490096662) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359031) (lf 9002749776382260445198) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630814725) (lf 3441023) (lf 9076536757075279380502) (lf 4630814725)) (node (lf 11745452171) (lf 810731501045317656) (lf 11745452171) (lf 11745452171)) (node (lf 1053954476615417994) (lf 7822284278442500816950) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127393965) (lf 17181925424) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 95117487743115) (lf 1335374) (lf 8707908128071660404772) (lf 95117487743115)) (node (lf 1466419) (lf 1008901980485435422) (lf 1466419) (lf 1466419)) (node (lf 119311307530437) (lf 131948912230478) (lf 119311307530437) (lf 119311307530437)) (node (lf 1135041811574325428) (lf 1130534364192292972) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 7748434236364146507923) (lf 1135019269370642508) (lf 8560181064089500958776) (lf 7748434236364146507923)) (node (lf 4362543129) (lf 11677646894) (lf 4362543129) (lf 4362543129)) (node (lf 8389369933) (lf 698140415144149006) (lf 8389369933) (lf 8389369933)) (node (lf 3547567) (lf 1153051256106614792) (lf 3547567) (lf 3547567))) (node (node (lf 972861642219094152) (lf 8855220860888101011472) (lf 9076897090125446414440) (lf 972861642219094152)) (node (lf 141300197728441) (lf 918828887084433452) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906676933) (lf 1130534358420930582) (lf 15906676933) (lf 15906676933)) (node (lf 3293509) (lf 8707754993589701623822) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4764803079) (lf 878307490654584856) (lf 9076689879462610255894) (lf 4764803079)) (node (lf 130303739125925) (lf 9298023787849274884120) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062970472097464460) (lf 8265096208204882935862) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507192090799) (lf 1130512371275055172) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 43433863667727) (lf 94568939372588) (lf 8781623047872106397734) (lf 43433863667727)) (node (lf 64324987297813) (lf 1135007169977434142) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426915254295) (lf 85221278351368) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986815065) (lf 8707493781512778776584) (lf 7986815065) (lf 7986815065))) (node (node (lf 954862087250813074) (lf 1135039060579942512) (lf 1153055657374416952) (lf 954862087250813074)) (node (lf 1548443) (lf 12885491776) (lf 1548443) (lf 1548443)) (node (lf 6375989279) (lf 1044920335231418382) (lf 6375989279) (lf 6375989279)) (node (lf 3277079) (lf 1044912086343614476) (lf 3277079) (lf 3277079))) (node (node (lf 204817) (lf 1008885487811231760) (lf 204817) (lf 204817)) (node (lf 46734412161093) (lf 819750794927980590) (lf 46734412161093) (lf 46734412161093)) (node (lf 6912794663) (lf 1044925283906158628) (lf 6912794663) (lf 6912794663)) (node (lf 3424597) (lf 7305586274501646270484) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13356032135) (lf 98960543219742) (lf 8560036937906308562980) (lf 13356032135)) (node (lf 25841409253391) (lf 1008889885857857560) (lf 25841409253391) (lf 25841409253391)) (node (lf 5302198289) (lf 105558888267840) (lf 5302198289) (lf 5302198289)) (node (lf 7584194609) (lf 1044943975603830854) (lf 7584194609) (lf 7584194609))) (node (node (lf 26939175854093) (lf 100066497462326) (lf 1071964470836232240) (lf 26939175854093)) (node (lf 9002857884217955877012) (lf 1008918473160097822) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973385289) (lf 1130537656016338952) (lf 5973385289) (lf 5973385289)) (node (lf 1711436585663037532) (lf 882780298319101960) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 819738705199775878) (lf 819734300642754576) (lf 1153049061109858372) (lf 819738705199775878)) (node (lf 532541) (lf 131955086458956) (lf 532541) (lf 532541)) (node (lf 843811) (lf 85222083657748) (lf 843811) (lf 843811)) (node (lf 3211559) (lf 6051198666989325418510) (lf 3211559) (lf 3211559))) (node (node (lf 1351717) (lf 918817891967811608) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 8265060175009817395246) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131957033582820) (lf 891803996086911014) (lf 131957033582820) (lf 131957033582820)) (node (lf 3309923) (lf 8707691946493453205524) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 155659) (lf 3309929) (lf 1153029266679037972) (lf 155659)) (node (lf 88255274414894044026257412) (lf 1080947480969068568) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 126457193447558) (lf 1135002771931119662) (lf 126457193447558) (lf 126457193447558)) (node (lf 16108036324) (lf 1130531060959739942) (lf 16108036324) (lf 16108036324))) (node (node (lf 9740205138888510980100) (lf 107215269134366) (lf 1044925280483147812) (lf 9740205138888510980100)) (node (lf 91277957943850287122169870) (lf 11543085086) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5167980561) (lf 8265096213702441074752) (lf 5167980561) (lf 5167980561)) (node (lf 141303419347177) (lf 1130534361642156102) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3288473615) (lf 1080963973643788342) (lf 1071965570347876400) (lf 3288473615)) (node (lf 31339772698647) (lf 131948912164894) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564360344) (lf 698136016963354636) (lf 14564360344) (lf 14564360344)) (node (lf 141304224719085) (lf 140746615554056) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 100065692762246) (lf 1008885487810887696) (lf 8560262136579375169606) (lf 100065692762246)) (node (lf 499757) (lf 16107044942) (lf 499757) (lf 499757)) (node (lf 1876163) (lf 1130511268542185492) (lf 1876163) (lf 1876163)) (node (lf 3375405) (lf 7969669057857863204878) (lf 3375405) (lf 3375405)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 1153055654958497812) (lf 7158066364012550996100)) (node (lf 819750800901554310) (lf 8264916047727113371672) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57730333745221) (lf 1080962874132201524) (lf 57730333745221) (lf 57730333745221)) (node (lf 132507057873069) (lf 127553751547952) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13624254603) (lf 11544059948) (lf 7969885242734605287460) (lf 13624254603)) (node (lf 35737416622097) (lf 918828887084204062) (lf 35737416622097) (lf 35737416622097)) (node (lf 1744981) (lf 131948912230472) (lf 1744981) (lf 1744981)) (node (lf 68727329169461) (lf 1062977065811017832) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9731948684) (lf 13086867528) (lf 1108016358136594480) (lf 9731948684)) (node (lf 9076653869361651925142) (lf 112161729380396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826971) (lf 1044920335097200652) (lf 1826971) (lf 1826971)) (node (lf 141304157569248) (lf 9002902895471056437256) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 84122774184073) (lf 6420241635954756255760) (lf 9003056061838852423768) (lf 84122774184073)) (node (lf 516143) (lf 7084360466799689891884) (lf 516143) (lf 516143)) (node (lf 7047258149) (lf 882790749182656534) (lf 7047258149) (lf 7047258149)) (node (lf 3391803) (lf 1071934784022118414) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000375941) (lf 107212047630352) (lf 972859988790083606) (lf 10000375941)) (node (lf 26941055131661) (lf 9297969744653746339864) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928551661581) (lf 100060793208886) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298226494919463764140) (lf 1130522266074546232) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 112711552835717) (lf 1597526) (lf 1153055656032239652) (lf 112711552835717)) (node (lf 12282388627) (lf 98961281417246) (lf 12282388627) (lf 12282388627)) (node (lf 119311307415701) (lf 1135039055815114838) (lf 119311307415701) (lf 119311307415701)) (node (lf 974903) (lf 140754334613612) (lf 974903) (lf 974903))) (node (node (lf 5704687637) (lf 138551552344142) (lf 8560262128882793775160) (lf 5704687637)) (node (lf 105565532897460) (lf 12080185396) (lf 105565532897460) (lf 105565532897460)) (node (lf 16980386013) (lf 1130494775464869902) (lf 16980386013) (lf 16980386013)) (node (lf 3326217) (lf 9076437672385918910476) (lf 3326217) (lf 3326217))) (node (node (lf 1269899) (lf 7822230214356251344912) (lf 9076897092324469669996) (lf 1269899)) (node (lf 140750441922744) (lf 8855355984270085161004) (lf 140750441922744) (lf 140750441922744)) (node (lf 9003074085041038983332) (lf 747687708499165220) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3260743) (lf 9002983963562884136974) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4764917767) (lf 954870333587488792) (lf 8781695096670051434518) (lf 4764917767)) (node (lf 1062952877763674276) (lf 1134990677303164952) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7449731143) (lf 105558351347776) (lf 7449731143) (lf 7449731143)) (node (lf 131957436268718) (lf 1062957274601717828) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 96216999387275) (lf 1135014320024813612) (lf 1153056755678101542) (lf 96216999387275)) (node (lf 103916265447589) (lf 105558888153118) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511405016791359471638) (lf 891797947497889800) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7852466233) (lf 7969660047360073564168) (lf 7852466233) (lf 7852466233))) (node (node (lf 30238650343447) (lf 6715299469142098378768) (lf 9002902928456405270596) (lf 30238650343447)) (node (lf 2056383) (lf 123158187999296) (lf 2056383) (lf 2056383)) (node (lf 141302345474265) (lf 1130534357884059662) (lf 141302345474265) (lf 141302345474265)) (node (lf 3359007) (lf 8707745985290935238668) (lf 3359007) (lf 3359007))) (node (node (lf 794689) (lf 79170609201168) (lf 794689) (lf 794689)) (node (lf 97926681115941660810297348) (lf 7527136368864564609070) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577847527) (lf 1130534359360454692) (lf 16577847527) (lf 16577847527)) (node (lf 3490135) (lf 6789140490831622602772) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204357) (lf 3162479) (lf 9002902902068126203924) (lf 1204357)) (node (lf 1026919682631049378) (lf 10201137176) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 48933166964805) (lf 1080959575597432878) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943819) (lf 1130534359494672422) (lf 16040943819) (lf 16040943819))) (node (node (lf 84122371432583) (lf 10939383838) (lf 7231952429390097743908) (lf 84122371432583)) (node (lf 131403384971407) (lf 12885426206) (lf 131403384971407) (lf 131403384971407)) (node (lf 12396716463577138528272) (lf 1080969471202082880) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 140753663525096) (lf 1130538759688732742) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 26939175837705) (lf 918841539252813888) (lf 1062968266563715120) (lf 26939175837705)) (node (lf 34638307581975) (lf 1080980466318344222) (lf 34638307581975) (lf 34638307581975)) (node (lf 761939) (lf 1130493675819008012) (lf 761939) (lf 761939)) (node (lf 9445872513900345000124) (lf 8707691939896383438856) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1677910025) (lf 95667175669776) (lf 9076770970644182138950) (lf 1677910025)) (node (lf 12953559213) (lf 131955623329876) (lf 12953559213) (lf 12953559213)) (node (lf 1892547) (lf 1062934734143586324) (lf 1892547) (lf 1892547)) (node (lf 3178801) (lf 738668407435853838) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483101701) (lf 3441021) (lf 6789140491931134230550) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 7527055291976643887128) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5973286921) (lf 1135006070466002996) (lf 5973286921) (lf 5973286921)) (node (lf 132507057823949) (lf 130852286480432) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1155085) (lf 12080930868) (lf 9002902910864219226148) (lf 1155085)) (node (lf 62126769446957) (lf 1080958476085461022) (lf 62126769446957) (lf 62126769446957)) (node (lf 48933972254741) (lf 954875276960628812) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664461493) (lf 1099005862830047336) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1543675923) (lf 112161125417036) (lf 140753998102576) (lf 1543675923)) (node (lf 1515577) (lf 131952938975276) (lf 1515577) (lf 1515577)) (node (lf 2056395) (lf 1071941932861472780) (lf 2056395) (lf 2056395)) (node (lf 3195139) (lf 8707836055084459556872) (lf 3195139) (lf 3195139))) (node (node (lf 119307280507017) (lf 774698305979777040) (lf 9076897081329353392216) (lf 119307280507017)) (node (lf 12819292335) (lf 7822230229749414133804) (lf 12819292335) (lf 12819292335)) (node (lf 7852564517) (lf 972862741730230294) (lf 7852564517) (lf 7852564517)) (node (lf 3350935) (lf 8781478919489890746382) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 107212048023568) (lf 7305739397988488773654) (lf 13221666949)) (node (lf 33538393350157) (lf 819738700836945944) (lf 33538393350157) (lf 33538393350157)) (node (lf 130305886871693) (lf 7822338321638029361206) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584211023) (lf 1130534360702631992) (lf 7584211023) (lf 7584211023))) (node (node (lf 918828891648401546) (lf 16107462768) (lf 7305739406784581795878) (lf 918828891648401546)) (node (lf 1482805) (lf 1080962874132037662) (lf 1482805) (lf 1482805)) (node (lf 8117540287063797563540) (lf 1130481580922486792) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 135805928259766) (lf 140753461534830) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 117110136283283) (lf 1080980466318344259) (lf 9076843020541638803512) (lf 117110136283283)) (node (lf 516157) (lf 138550545711156) (lf 516157) (lf 516157)) (node (lf 1826911) (lf 1130504671069667342) (lf 1826911) (lf 1826911)) (node (lf 3162383) (lf 7231862344203410636812) (lf 3162383) (lf 3162383))) (node (node (lf 10551960982613777367054) (lf 864770298527350800) (lf 1153056760509939822) (lf 10551960982613777367054)) (node (lf 614467) (lf 1008900880974135340) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 828752501791981604) (lf 7047274567) (lf 7047274567)) (node (lf 3457359) (lf 9076861011850404134926) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11208302727) (lf 1080947480969371672) (lf 9076897045045469675542) (lf 11208302727)) (node (lf 1062952877763625100) (lf 9298077831044803428376) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100949364644899552838074382) (lf 918839882334961728) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584211053) (lf 1130537660042870852) (lf 7584211053) (lf 7584211053))) (node (node (lf 783705509597364358) (lf 819754099167117364) (lf 1071957873766367280) (lf 783705509597364358)) (node (lf 134702591025301) (lf 5235081246) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973401685) (lf 1044920334828765192) (lf 5973401685) (lf 5973401685)) (node (lf 1693418338862694456) (lf 8707538817509052563464) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 47830836371475) (lf 7822104113566684741648) (lf 8707836088069808390212) (lf 47830836371475)) (node (lf 1400987) (lf 639048) (lf 1400987) (lf 1400987)) (node (lf 140752589668568) (lf 140747891392526) (lf 140752589668568) (lf 140752589668568)) (node (lf 3178785) (lf 8560262104693537964044) (lf 3178785) (lf 3178785))) (node (node (lf 319523) (lf 9298239956233342550032) (lf 319523) (lf 319523)) (node (lf 1026937276964839618) (lf 8855301942174068244526) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16577781927) (lf 140748495478820) (lf 16577781927) (lf 16577781927)) (node (lf 3391835) (lf 8560027921910960783380) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204359) (lf 3342703) (lf 9002983966861419020308) (lf 1204359)) (node (lf 1368103) (lf 10201251864) (lf 1368103) (lf 1368103)) (node (lf 7047028807) (lf 8264961099116549947444) (lf 7047028807) (lf 7047028807)) (node (lf 68727060930605) (lf 101165472088112) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 79174032212100) (lf 116561319460894) (lf 8707691955289546227748) (lf 79174032212100)) (node (lf 1071961176664260774) (lf 14227767326) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1728595) (lf 1080976068271767624) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 1130531064315183192) (lf 16577880275) (lf 16577880275))) (node (node (lf 3288473613) (lf 107215269314624) (lf 1062977062656868400) (lf 3288473613)) (node (lf 101717107957927) (lf 138546787303454) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827037) (lf 137998104920076) (lf 1827037) (lf 1827037)) (node (lf 210014640652350) (lf 8707745983091911983112) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 3825410069) (lf 9664266256) (lf 9076843028238220197958) (lf 3825410069)) (node (lf 16980091053) (lf 16912449622) (lf 16980091053) (lf 16980091053)) (node (lf 1925283) (lf 140747891441684) (lf 1925283) (lf 1925283)) (node (lf 3375413) (lf 7969732108252646506510) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630618117) (lf 3359103) (lf 8560027923010472411158) (lf 4630618117)) (node (lf 11745468587) (lf 9297942723055982067736) (lf 11745468587) (lf 11745468587)) (node (lf 5302231115) (lf 9298167918430513791028) (lf 5302231115) (lf 5302231115)) (node (lf 132507057627309) (lf 135250333057072) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5167521805) (lf 13087801408) (lf 8707836070477622345764) (lf 5167521805)) (node (lf 11216124826914795126800) (lf 95662746484766) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 102762974726248130400632900) (lf 1008922871206674510) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1135041812513980596) (lf 140753058881640) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12013723795) (lf 112163272966220) (lf 9002893914660080746552) (lf 12013723795)) (node (lf 3825655833) (lf 11677532206) (lf 3825655833) (lf 3825655833)) (node (lf 6241820749) (lf 1107970729880502284) (lf 6241820749) (lf 6241820749)) (node (lf 3449251) (lf 1153049057083326472) (lf 3449251) (lf 3449251))) (node (node (lf 119309428007061) (lf 6715398548333900709904) (lf 1153051262549065832) (lf 119309428007061)) (node (lf 4362543153) (lf 864785691690139692) (lf 4362543153) (lf 4362543153)) (node (lf 15638241477) (lf 1062934734277804054) (lf 15638241477) (lf 15638241477)) (node (lf 3195205) (lf 9076680867865308987406) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1006706695) (lf 10939990040) (lf 8560181045397803286550) (lf 1006706695)) (node (lf 90673421238059478307651596) (lf 864774697110732824) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1062970472097464516) (lf 100061330128950) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7449927759) (lf 1130538758749208632) (lf 7449927759) (lf 7449927759))) (node (node (lf 25840603766799) (lf 810742501865848876) (lf 8560181054193896308774) (lf 25840603766799)) (node (lf 31339638464533) (lf 100061329932318) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834291348) (lf 1130493675550572552) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986913385) (lf 140754334679156) (lf 7986913385) (lf 7986913385))) (node (node (lf 117110136283269) (lf 138546787303491) (lf 9003083065844430651448) (lf 117110136283269)) (node (lf 1564861) (lf 12214517814) (lf 1564861) (lf 1564861)) (node (lf 778327) (lf 1130512367651176462) (lf 778327) (lf 778327)) (node (lf 3277077) (lf 882782497342357516) (lf 3277077) (lf 3277077))) (node (node (lf 794655) (lf 918813493921644560) (lf 794655) (lf 794655)) (node (lf 1663171) (lf 8264952088618760306734) (lf 1663171) (lf 1663171)) (node (lf 7449927719) (lf 891802896575283236) (lf 7449927719) (lf 7449927719)) (node (lf 3342673) (lf 1153056754067488782) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13355835527) (lf 1597470) (lf 7231871364596804927524) (lf 13355835527)) (node (lf 26941189316623) (lf 1080947480969461784) (lf 26941189316623) (lf 26941189316623)) (node (lf 5302231057) (lf 8855355995265201438784) (lf 5302231057) (lf 5302231057)) (node (lf 7584210993) (lf 140754334285892) (lf 7584210993) (lf 7584210993))) (node (node (lf 1187857) (lf 107214464008244) (lf 972885277557686320) (lf 1187857)) (node (lf 9002857885867424759972) (lf 131948912115742) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106505241) (lf 1071941932593037320) (lf 48934106505241) (lf 48934106505241)) (node (lf 2056435) (lf 7305658325498614562824) (lf 2056435) (lf 2056435))) (node (node (lf 84023517546404981246148614) (lf 9663922192) (lf 8781695121958818873412) (lf 84023517546404981246148614)) (node (lf 1548349) (lf 16107044936) (lf 1548349) (lf 1548349)) (node (lf 827427) (lf 1130493676355878932) (lf 827427) (lf 827427)) (node (lf 3309861) (lf 1153051256375050252) (lf 3309861) (lf 3309861))) (node (node (lf 1368227) (lf 810731499300306968) (lf 1368227) (lf 1368227)) (node (lf 8412670172895966150788) (lf 1080959575597318190) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258185) (lf 1130504672680280102) (lf 7047258185) (lf 7047258185)) (node (lf 3318163) (lf 7305739396888977145876) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335435) (lf 3408249) (lf 9076861015148939018260) (lf 1335435)) (node (lf 10847144912192639614982) (lf 774702703623634968) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729259986953) (lf 918833285130944564) (lf 57729259986953) (lf 57729259986953)) (node (lf 110016824881924623630630956) (lf 108862053597232) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1006739467) (lf 131948912074782) (lf 7969876235535350530084) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 16912449566) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309199059) (lf 138546787237960) (lf 16309199059) (lf 16309199059)) (node (lf 2007157) (lf 1130537661385048152) (lf 2007157) (lf 2007157))) (node (node (lf 401425) (lf 112161125400648) (lf 140753058463792) (lf 401425)) (node (lf 135802102669463) (lf 98967589650476) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810587) (lf 891797947766325260) (lf 1810587) (lf 1810587)) (node (lf 141304224686305) (lf 7969885227341442498568) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 3825410057) (lf 9664380944) (lf 9076897071433748742214) (lf 3825410057)) (node (lf 4228309039) (lf 7084333445201925619756) (lf 4228309039) (lf 4228309039)) (node (lf 1876069) (lf 747682760361295894) (lf 1876069) (lf 1876069)) (node (lf 3408183) (lf 9076536752677232869390) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9463472261) (lf 3473791) (lf 747680004737122326) (lf 9463472261)) (node (lf 15772016811) (lf 7822230218754297856024) (lf 15772016811) (lf 15772016811)) (node (lf 1679437) (lf 864791189785149494) (lf 1679437) (lf 1679437)) (node (lf 9298240007368016167116) (lf 882806692436803640) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 112709673787531) (lf 1597518) (lf 9003056033251550101540) (lf 112709673787531)) (node (lf 3691421747) (lf 1080959575597105182) (lf 3691421747) (lf 3691421747)) (node (lf 119311307530389) (lf 1080980466318360660) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023543) (lf 1099008061853302892) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 116561319460942) (lf 8707755016679445807160) (lf 1220629)) (node (lf 106115288719541) (lf 123156980039726) (lf 106115288719541) (lf 106115288719541)) (node (lf 761933) (lf 1130485979371716622) (lf 761933) (lf 761933)) (node (lf 3178761) (lf 1153055654153191432) (lf 3178761) (lf 3178761))) (node (node (lf 972878684850667668) (lf 9297942718657935556624) (lf 1153055660595642472) (lf 972878684850667668)) (node (lf 106115624304824) (lf 94563235069996) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906676901) (lf 1098963531296833558) (lf 15906676901) (lf 15906676901)) (node (lf 3342661) (lf 9002902898769591320590) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1543626759) (lf 83567716098072) (lf 1153030366324899862) (lf 1543626759)) (node (lf 103915460010125) (lf 83568118792216) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854107422429315212) (lf 8855392018564662329398) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192058031) (lf 972885282054144068) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 81604190059559036492267526) (lf 94568939438124) (lf 9076770953051996094502) (lf 81604190059559036492267526)) (node (lf 93091568025198314593337364) (lf 105557948629022) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 47834326425623) (lf 137997836484616) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986815033) (lf 1152999579059339272) (lf 7986815033) (lf 7986815033))) (node (node (lf 7822230218758660702340) (lf 684626310210977808) (lf 1153056756886061112) (lf 7822230218758660702340)) (node (lf 2056381) (lf 112163071557696) (lf 2056381) (lf 2056381)) (node (lf 778271) (lf 1130531059349127182) (lf 778271) (lf 778271)) (node (lf 3391773) (lf 1098955282677366796) (lf 3391773) (lf 3391773))) (node (node (lf 532505) (lf 918813494055895056) (lf 532505) (lf 532505)) (node (lf 46734143692805) (lf 819750795464851502) (lf 46734143692805) (lf 46734143692805)) (node (lf 16040927463) (lf 1130531060825522212) (lf 16040927463) (lf 16040927463)) (node (lf 3539285) (lf 8559964871516177481748) (lf 3539285) (lf 3539285)))) (node (node (node (lf 7305658333200028598407) (lf 107214463729694) (lf 828752495148138532) (lf 7305658333200028598407)) (node (lf 61026049810471) (lf 1080947480969527320) (lf 61026049810471) (lf 61026049810471)) (node (lf 7584096335) (lf 1008911876090347584) (lf 7584096335) (lf 7584096335)) (node (lf 7584161841) (lf 1130531063107223622) (lf 7584161841) (lf 7584161841))) (node (node (lf 1140973581) (lf 100066497511478) (lf 1107993268392067120) (lf 1140973581)) (node (lf 9002857885867424645268) (lf 1080976068271767582) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973385241) (lf 1107970729612066824) (lf 5973385241) (lf 5973385241)) (node (lf 1711436585663037500) (lf 891787497708060680) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 83573018345606) (lf 864770297587548176) (lf 9076861041537218084932) (lf 83573018345606)) (node (lf 8389140541) (lf 138552156323916) (lf 8389140541) (lf 8389140541)) (node (lf 106994141370981130044981282) (lf 137998641790996) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227943) (lf 6051207674188580175886) (lf 3227943) (lf 3227943))) (node (node (lf 10773132750418740527108) (lf 83568118448152) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 98531217821732469624815622) (lf 8855355985369596788782) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131957033582820) (lf 1130512369261789222) (lf 131957033582820) (lf 131957033582820)) (node (lf 3342691) (lf 7305793440084505690132) (lf 3342691) (lf 3342691)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3342697) (lf 7969885233938512265236) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 1134990677302820888) (lf 99517413499013) (lf 99517413499013)) (node (lf 126457193447558) (lf 8265096203806836424750) (lf 126457193447558) (lf 126457193447558)) (node (lf 7449976939) (lf 1062940781927301158) (lf 7449976939) (lf 7449976939))) (node (node (lf 9740205143286557491204) (lf 4832387102) (lf 1071946878650023972) (lf 9740205143286557491204)) (node (lf 91277957943849737030778894) (lf 11677319198) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7583932433) (lf 8855392024062220468288) (lf 7583932433) (lf 7583932433)) (node (lf 132507124990184) (lf 1098987171132375110) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 139279) (lf 1135007172595253302) (lf 1107994367903711280) (lf 139279)) (node (lf 65424767508519) (lf 138546787237918) (lf 65424767508519) (lf 65424767508519)) (node (lf 15034163352) (lf 698139315498287116) (lf 15034163352) (lf 15034163352)) (node (lf 141304224653533) (lf 7231952413996934955016) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1253401) (lf 1080943082922557456) (lf 8707836089169320017990) (lf 1253401)) (node (lf 8389107757) (lf 16912449614) (lf 8389107757) (lf 8389107757)) (node (lf 1876131) (lf 891797948303196180) (lf 1876131) (lf 1876131)) (node (lf 3457325) (lf 8781325797102559870990) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1089541) (lf 3375485) (lf 1153056754470141972) (lf 1089541)) (node (lf 1035927981531652258) (lf 8855211858086892765208) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 48933166948361) (lf 1135006070465953844) (lf 48933166948361) (lf 48933166948361)) (node (lf 139104127639725) (lf 138004279394352) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11476787339) (lf 13087637548) (lf 8560181053094384680996) (lf 11476787339)) (node (lf 62126769446959) (lf 954857684640038942) (lf 62126769446959) (lf 62126769446959)) (node (lf 46734814781461) (lf 138546787303496) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664576181) (lf 1130533264412213352) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9731948680) (lf 5771952195) (lf 140753461166128) (lf 9731948680)) (node (lf 9076626847213796245654) (lf 11543363628) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728715) (lf 1130531059214909452) (lf 1728715) (lf 1728715)) (node (lf 141304157569216) (lf 9076689871766028861448) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 101715094462613) (lf 7084324422609508073488) (lf 9076843038133824847960) (lf 101715094462613)) (node (lf 516127) (lf 810742495758942252) (lf 516127) (lf 516127)) (node (lf 7315693637) (lf 1130511268676403222) (lf 7315693637) (lf 7315693637)) (node (lf 3440955) (lf 140747018207246) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11074117765) (lf 10939924496) (lf 1044917583901753366) (lf 11074117765)) (node (lf 33538393350181) (lf 819738699897421848) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344827939107644646129676) (lf 100061330079798) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9298240007367613317292) (lf 1130531062167699512) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 774698310208405636) (lf 15033720928) (lf 972868784883105830) (lf 774698310208405636)) (node (lf 16308953267) (lf 954862082686615582) (lf 16308953267) (lf 16308953267)) (node (lf 134704738771093) (lf 698134917183275016) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986667575) (lf 1099009161364930670) (lf 7986667575) (lf 7986667575))) (node (node (lf 83418980840614172431630340) (lf 116554004594755) (lf 9002983986652628320312) (lf 83418980840614172431630340)) (node (lf 101717040857240) (lf 116560312827956) (lf 101717040857240) (lf 101717040857240)) (node (lf 14832804045) (lf 85221681004558) (lf 14832804045) (lf 14832804045)) (node (lf 3490059) (lf 1153002877862707212) (lf 3490059) (lf 3490059))) (node (node (lf 172045) (lf 9297969740255699828752) (lf 1153055660864077932) (lf 172045)) (node (lf 140750441906360) (lf 9298077842039919706156) (lf 140750441906360) (lf 140750441906360)) (node (lf 1892455) (lf 1130494776941264932) (lf 1892455) (lf 1892455)) (node (lf 3293511) (lf 9076770939857856561166) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4765048839) (lf 83568655622168) (lf 9076843001849941131286) (lf 4765048839)) (node (lf 1062944631225090188) (lf 918817892102406168) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5302181903) (lf 1008911876090298432) (lf 5302181903) (lf 5302181903)) (node (lf 131957436235950) (lf 1130533261996294212) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 96216999387271) (lf 918841538044854318) (lf 891813885987192880) (lf 96216999387271)) (node (lf 134702859493557) (lf 1008911876090232862) (lf 134702859493557) (lf 134702859493557)) (node (lf 103367511432038939215052822) (lf 1130512367248523272) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7047159865) (lf 8707529810309797806088) (lf 7047159865) (lf 7047159865))) (node (node (lf 47830836387863) (lf 7084234350616960499728) (lf 9076689904751377694788) (lf 47830836387863)) (node (lf 1466539) (lf 131954281152576) (lf 1466539) (lf 1466539)) (node (lf 1153045214564942040) (lf 1098963530759962638) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3408159) (lf 7969885229540465754124) (lf 3408159) (lf 3408159))) (node (node (lf 4362280977) (lf 1080943082922950672) (lf 4362280977) (lf 4362280977)) (node (lf 97926681115943859833552900) (lf 864786791201767470) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911047) (lf 1130537657895387172) (lf 16040911047) (lf 16040911047)) (node (lf 3539287) (lf 7231862348601457147924) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1335429) (lf 3211631) (lf 9076689878363098628116) (lf 1335429)) (node (lf 1026915284114751620) (lf 112160387203096) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259987013) (lf 9298167915131978907694) (lf 57729259987013) (lf 57729259987013)) (node (lf 1941613) (lf 1107976778201088038) (lf 1941613) (lf 1941613))) (node (node (lf 84122371432581) (lf 5235040286) (lf 7305739405685070168100) (lf 84122371432581)) (node (lf 131404458746023) (lf 589854) (lf 131404458746023) (lf 131404458746023)) (node (lf 12396716473472877428752) (lf 1135012667535835200) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 7986913395) (lf 140750777180230) (lf 7986913395) (lf 7986913395))) (node (node (lf 1140957193) (lf 107215269249088) (lf 1071975465952673840) (lf 1140957193)) (node (lf 65424633159703) (lf 1135023662652096542) (lf 65424633159703) (lf 65424633159703)) (node (lf 778323) (lf 747682759690207244) (lf 778323) (lf 778323)) (node (lf 9445872513899808129212) (lf 7305793433487435923464) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 3825410071) (lf 98965710602256) (lf 8707908146763358076998) (lf 3825410071)) (node (lf 16980123837) (lf 138552693194836) (lf 16980123837) (lf 16980123837)) (node (lf 1892515) (lf 1071941933398343700) (lf 1892515) (lf 1892515)) (node (lf 3211569) (lf 6789140487533087719438) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630585349) (lf 3473789) (lf 7231862349700968775702) (lf 4630585349)) (node (lf 1400875) (lf 783709903281045528) (lf 1400875) (lf 1400875)) (node (lf 7047028745) (lf 8265096207105371308084) (lf 7047028745) (lf 7047028745)) (node (lf 132507057823917) (lf 138004682096688) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3020005387) (lf 12214255651) (lf 9076689887159191650340) (lf 3020005387)) (node (lf 62125695672337) (lf 1135001672419213342) (lf 62125695672337) (lf 62125695672337)) (node (lf 51132995510293) (lf 1008918473160179788) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104664330421) (lf 1130537662458789992) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10134659219) (lf 112163272900684) (lf 7305793459875714990136) (lf 10134659219)) (node (lf 31339772813337) (lf 138550008840236) (lf 31339772813337) (lf 31339772813337)) (node (lf 1663131) (lf 1130534357749841932) (lf 1663131) (lf 1663131)) (node (lf 3219847) (lf 8781623031379431981064) (lf 3219847) (lf 3219847))) (node (node (lf 119309428007063) (lf 8264916043329066860560) (lf 1153056759033544792) (lf 119309428007063)) (node (lf 105565935550638) (lf 9297969755648862617644) (lf 105565935550638) (lf 105565935550638)) (node (lf 6778560549) (lf 1130522263792844822) (lf 6778560549) (lf 6778560549)) (node (lf 3522881) (lf 9002839848374808018958) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221798021) (lf 107212048089104) (lf 7305793441184017317910) (lf 13221798021)) (node (lf 59926672416781) (lf 8264961083723387158552) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306960629957) (lf 918834385313693750) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584210991) (lf 1098979474550980664) (lf 7584210991) (lf 7584210991))) (node (node (lf 918828891447050372) (lf 16912769148) (lf 9002839861568947552294) (lf 918828891447050372)) (node (lf 31339638579221) (lf 1135006070465789982) (lf 31339638579221) (lf 31339638579221)) (node (lf 9003002018649834406036) (lf 698139315229851656) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577872054) (lf 140754334629998) (lf 16577872054) (lf 16577872054))) (node (node (lf 99516071190661) (lf 1135023667417153620) (lf 1153049060304551992) (lf 99516071190661)) (node (lf 516139) (lf 105565330604086) (lf 516139) (lf 516139)) (node (lf 794719) (lf 882790748645785614) (lf 794719) (lf 794719)) (node (lf 3244303) (lf 7305649320498383061004) (lf 3244303) (lf 3244303))) (node (node (lf 253977) (lf 7822284257551779889168) (lf 1153056760912593012) (lf 253977)) (node (lf 680003) (lf 9298167914032467279916) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 1130504672546062372) (lf 7047274535) (lf 7047274535)) (node (lf 3178833) (lf 9003083042754686468110) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13355786375) (lf 1080971123154092056) (lf 1153056754604359702) (lf 13355786375)) (node (lf 1433647) (lf 954846689524039704) (lf 1433647) (lf 1433647)) (node (lf 5302231113) (lf 7822338327135587500096) (lf 5302231113) (lf 5302231113)) (node (lf 62129856946225) (lf 1107993270875504708) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 95667176464522) (lf 98966985883700) (lf 1098979471933243440) (lf 95667176464522)) (node (lf 103915996881045) (lf 116553870278686) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106603545) (lf 1130531058946473992) (lf 48934106603545) (lf 48934106603545)) (node (lf 1693418338057388088) (lf 1153003977105915912) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 47832446984211) (lf 8264825971336519286800) (lf 8781623064364780814404) (lf 47832446984211)) (node (lf 2056363) (lf 14227767368) (lf 2056363) (lf 2056363)) (node (lf 140752589652184) (lf 140754333843470) (lf 140752589652184) (lf 140752589652184)) (node (lf 3178789) (lf 8707836057283482812428) (lf 3178789) (lf 3178789))) (node (node (lf 352291) (lf 10200793112) (lf 352291) (lf 352291)) (node (lf 954875284410613892) (lf 9298023799943902789678) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15503777959) (lf 140754334023716) (lf 15503777959) (lf 15503777959)) (node (lf 3440987) (lf 1044916484390125588) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 8707908119275567382548) (lf 1335431)) (node (lf 30239724199943) (lf 123155503644696) (lf 30239724199943) (lf 30239724199943)) (node (lf 4899528713) (lf 864790089333997620) (lf 4899528713) (lf 4899528713)) (node (lf 62129722466349) (lf 138001057775664) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 83572078723204) (lf 5771911198) (lf 8781478931584518651940) (lf 83572078723204)) (node (lf 1071952929991475342) (lf 704542) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5839167571) (lf 5772001352) (lf 5839167571) (lf 5839167571)) (node (lf 16577880243) (lf 1062968269717995608) (lf 16577880243) (lf 16577880243))) (node (node (lf 3288473609) (lf 1008913531800387648) (lf 1071984262045827120) (lf 3288473609)) (node (lf 105015777091751) (lf 1135030259721961502) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810643) (lf 828747552983023628) (lf 1810643) (lf 1810643)) (node (lf 210014640521278) (lf 9002893888271801679880) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 5972893717) (lf 112159850332176) (lf 1153049061244076102) (lf 5972893717)) (node (lf 1135012671898681516) (lf 131956428636256) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1990851) (lf 140754333892628) (lf 1990851) (lf 1990851)) (node (lf 3424565) (lf 8560027918612425900046) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483200005) (lf 3383707) (lf 8781388851895389683734) (lf 2483200005)) (node (lf 11611234443) (lf 810731500642664472) (lf 11611234443) (lf 11611234443)) (node (lf 15772262603) (lf 864791188845625398) (lf 15772262603) (lf 15772262603)) (node (lf 139104127590573) (lf 138005219033136) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5167751181) (lf 1335368) (lf 8781623046772594769956) (lf 5167751181)) (node (lf 11216124835161333678096) (lf 954858784151683102) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 102762974726248130400632852) (lf 1080980466318344270) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135041812513849524) (lf 140754334580840) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 14161207443) (lf 1008918479804039244) (lf 9076680890955053170744) (lf 14161207443)) (node (lf 4362543157) (lf 112161863598126) (lf 4362543157) (lf 4362543157)) (node (lf 8389369941) (lf 1130538755796418572) (lf 8389369941) (lf 8389369941)) (node (lf 3482023) (lf 9003074032256896827400) (lf 3482023) (lf 3482023))) (node (node (lf 119309428007049) (lf 783705505234534416) (lf 9076870068527682142312) (lf 119309428007049)) (node (lf 11806208975238779568176) (lf 864785692227010604) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638241445) (lf 1130533258909286422) (lf 15638241445) (lf 15638241445)) (node (lf 3227973) (lf 7969885230639977381902) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1543577607) (lf 878296495538143256) (lf 8707754997987748134934) (lf 1543577607)) (node (lf 90673421238057828838834188) (lf 8265006119719660945432) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 990904631520952460) (lf 1008906378532208694) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7449731119) (lf 140754334187576) (lf 7449731119) (lf 7449731119))) (node (node (lf 43432789811215) (lf 918828892922937388) (lf 9076689888258703278118) (lf 43432789811215)) (node (lf 64325255864357) (lf 1008906378532012062) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426915254343) (lf 747682759421771784) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986913369) (lf 140754334695542) (lf 7986913369) (lf 7986913369))) (node (node (lf 810731505810817156) (lf 138551552344150) (lf 9076870042139403075640) (lf 810731505810817156)) (node (lf 1548467) (lf 123157516910646) (lf 1548467) (lf 1548467)) (node (lf 6376054815) (lf 972862741193359374) (lf 6376054815) (lf 6376054815)) (node (lf 3162391) (lf 891789696731316236) (lf 3162391) (lf 3162391))) (node (node (lf 4362330137) (lf 79170072281104) (lf 4362330137) (lf 4362330137)) (node (lf 1728707) (lf 7084369475098456277038) (lf 1728707) (lf 1728707)) (node (lf 7986798663) (lf 1130512369127571492) (lf 7986798663) (lf 7986798663)) (node (lf 3375445) (lf 6051207677487115059220) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11208417415) (lf 95668450738206) (lf 7305658340891777351716) (lf 11208417415)) (node (lf 61026184060967) (lf 1134990677303214104) (lf 61026184060967) (lf 61026184060967)) (node (lf 6510207049) (lf 9298077853035035983936) (lf 6510207049) (lf 6510207049)) (node (lf 7584194665) (lf 972886381565771846) (lf 7584194665) (lf 7584194665))) (node (node (lf 9346855575561) (lf 1080962874132160564) (lf 1044942872669356080) (lf 9346855575561)) (node (lf 9002857885867424759956) (lf 112155421147166) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973401625) (lf 1130534357481406472) (lf 5973401625) (lf 5973401625)) (node (lf 2056427) (lf 7969741112153366380552) (lf 2056427) (lf 2056427))) (node (node (lf 100615582834835) (lf 774698303697960976) (lf 9003056050843736145988) (lf 100615582834835)) (node (lf 4362575925) (lf 16912449608) (lf 4362575925) (lf 4362575925)) (node (lf 876647) (lf 747682760227078164) (lf 876647) (lf 876647)) (node (lf 3326245) (lf 9076870017950147264524) (lf 3326245) (lf 3326245))) (node (node (lf 1400995) (lf 864774695634059288) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 1135002771931070510) (lf 1630279) (lf 1630279)) (node (lf 7584161865) (lf 882796796832153638) (lf 7584161865) (lf 7584161865)) (node (lf 3514795) (lf 7969822183543728963604) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597579) (lf 3424633) (lf 1153051256911921172) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 7527046284777389129752) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5973286981) (lf 98961281581108) (lf 5973286981) (lf 5973286981)) (node (lf 110016382146554406048989228) (lf 138001997414448) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9814001136676590682123) (lf 131954482479134) (lf 8560172045895129923620) (lf 9814001136676590682123)) (node (lf 35737416622125) (lf 783720896249823262) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295916691) (lf 1080980466318344264) (lf 14295916691) (lf 14295916691)) (node (lf 8389566549) (lf 1108004265991782488) (lf 8389566549) (lf 8389566549))) (node (node (lf 79724190736521) (lf 112155286896707) (lf 1071986461069115440) (lf 79724190736521)) (node (lf 135801968320663) (lf 100067101294636) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827027) (lf 1130512367516958732) (lf 1827027) (lf 1827027)) (node (lf 141304224686273) (lf 8560181037701221892104) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 5972893705) (lf 123154966773776) (lf 1153056757825585222) (lf 5972893705)) (node (lf 4228309023) (lf 7527055302971760164908) (lf 4228309023) (lf 4228309023)) (node (lf 7315726437) (lf 1130494776001740822) (lf 7315726437) (lf 7315726437)) (node (lf 3424567) (lf 7969741115451901263886) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10000343173) (lf 3506559) (lf 8781397859094644441110) (lf 10000343173)) (node (lf 8633859947400709554314) (lf 810731501582188568) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7315497029) (lf 8265006136212335362102) (lf 7315497029) (lf 7315497029)) (node (lf 9298240007368016167084) (lf 1130511270958104632) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 95117487743109) (lf 14228414548) (lf 9076843009546522525732) (lf 95117487743109)) (node (lf 12282405043) (lf 1135002771930857502) (lf 12282405043) (lf 12282405043)) (node (lf 134704470319301) (lf 9298167936022699835476) (lf 134704470319301) (lf 134704470319301)) (node (lf 974963) (lf 1130537662727225452) (lf 974963) (lf 974963))) (node (node (lf 5704425491) (lf 5772001347) (lf 9002902921859335503928) (lf 5704425491)) (node (lf 101717107974297) (lf 131953073193006) (lf 101717107974297) (lf 101717107974297)) (node (lf 1024093) (lf 738675560569667598) (lf 1024093) (lf 1024093)) (node (lf 3211529) (lf 6051171644292049518604) (lf 3211529) (lf 3211529))) (node (node (lf 972878684850667656) (lf 7084360451406527102992) (lf 1153056760107286632) (lf 972878684850667656)) (node (lf 1153027620231151800) (lf 1080958476085690412) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547845) (lf 1107970730551590934) (lf 16443547845) (lf 16443547845)) (node (lf 3162439) (lf 9076689875064563744782) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2617368583) (lf 918841536568459288) (lf 8560262110191096102934) (lf 2617368583)) (node (lf 130304812884133) (lf 83568655663128) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062970472097415308) (lf 1008906378532274230) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 131957436268774) (lf 1130522266879852612) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 81605370651179753903570950) (lf 1008900885470511148) (lf 8707908129171172032550) (lf 81605370651179753903570950)) (node (lf 93091568025198314593222676) (lf 918839882200645662) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426780905495) (lf 1130504670667014152) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986683961) (lf 6789068426640514777096) (lf 7986683961) (lf 7986683961))) (node (node (lf 954862087049461892) (lf 83572547584016) (lf 7969885260326791331908) (lf 954862087049461892)) (node (lf 1564851) (lf 12885540928) (lf 1564851) (lf 1564851)) (node (lf 1843297) (lf 1062934733740933134) (lf 1843297) (lf 1843297)) (node (lf 3440925) (lf 7305793435686459179020) (lf 3440925) (lf 3440925))) (node (node (lf 794649) (lf 8855355968876922372112) (lf 794649) (lf 794649)) (node (lf 97926681115943860034904130) (lf 8264961095818015064110) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16577798375) (lf 1062939682415673380) (lf 16577798375) (lf 16577798375)) (node (lf 3359063) (lf 8707538824106122330132) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1122313) (lf 100060054863902) (lf 882795691481890852) (lf 1122313)) (node (lf 34637770711055) (lf 1134990677303279640) (lf 34637770711055) (lf 34637770711055)) (node (lf 7583948817) (lf 1080969471202017344) (lf 7583948817) (lf 7583948817)) (node (lf 132507192107241) (lf 1062958374113345606) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1140973577) (lf 100066497577014) (lf 972886377069330480) (lf 1140973577)) (node (lf 1499191) (lf 1135019264605519902) (lf 1499191) (lf 1499191)) (node (lf 5973286937) (lf 1130538755527983112) (lf 5973286937) (lf 5973286937)) (node (lf 1711436585662906428) (lf 972852292208689160) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 100065759912082) (lf 918813493921300496) (lf 1153051260133146692) (lf 100065759912082)) (node (lf 4094074925) (lf 14227767374) (lf 4094074925) (lf 4094074925)) (node (lf 1892581) (lf 828747553519894548) (lf 1892581) (lf 1892581)) (node (lf 3260711) (lf 6124994650483552600078) (lf 3260711) (lf 3260711))) (node (node (lf 10773348927599370608674) (lf 954846689523646488) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 98531217821735768159698950) (lf 95663283617838) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131957033582820) (lf 972868789379727398) (lf 131957033582820) (lf 131957033582820)) (node (lf 3178857) (lf 7969876226739257507860) (lf 3178857) (lf 3178857)))))))
set_option maxRecDepth 524288 in
private def p32424 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xff2997c009003216fc26183f2a65b13140ac532ba4661f02994c7f50f014c9e2908454a427179490993258b221982991c5910cd14c8694387fea63f09dc10d531d8c7e4c6e2c886b2a6330f242d584ab07c94a4e1e99292a62f01ec91e53158d2216fc2cd5313895a0f92988c5bf09864a52333c3d10ccd4c3e18792faa61b175c26f83fca6171fd43a15309835a4c1e0358096880f17ac194c06f080d0c9e193835f06514b8601e811f25c14c162d98600a4e707ac93952fb83da4bea981c77d0e9f20643a75301801a00240bd52ff801205f297ec1ed04364afc04352fb8b9e018c10e481387a610020bac1750eb71dfc17ec8130eb50be617e835705f11f7e03d87de8307060c60d83871749060e1be837706f22eba0bfc183002a05fa35dc1f3008e082a35bc12f02ad191e35d85830d6d190e32385810c854be62a2871d0ad54bde4178787902e1e1a97ac6a10d463222979d2f314ea11d453552f3890e11fc53352f18e4e15b2977c5c304254bb63048660a5d7028406352e98d221ad2973c6910b7e1ad27e5c5450e4d3f162cc80249f533f147d44faf825e05f27d5c57f0b0219827d4cfa91f561b847d74fc59f961b9c3718fc49f973f043728fcaa5cb16ec2298646900f1eb4403420183d600cc1288200a5c7028407452e18142032a96fc6f30e511b4e34886b88d9f1b3c2c586d2a5b7076c0e88a0490830eac920456f83c64b6a2b6c56f0a2a15b23d5c84106a61ec43d552dd862620ec3cfc8210f3d4b6e0ed81d114054b662bf8660a5af07840ed81d113ed4b560e280c8a5a7127434d5269814203aa7a0c107022604747a05267a4ce49a2968c1f7046e0092956c05b25594b3e183821ca59b0eac1de52cb802e166a8d6c5db22b30f2c1fd5149a2b21b8c3709148a2b3456437391aca57300b495c52c98796019c1fe52c78db21b5c8a252c586b60db413152c383ea17a42cd4ef9a5863c7c0338ef8a587016402d90d4a583087495fc6650e7920d620b8834a57b049404c49eb8bd201b411449c780d204924e2c9eb138e1a7c4e249eb8d421a8c4f552bb89764a5295cc1eb082e016410092b7810a1dc63b892b5904a1cfa3c8c8190f214ace2fc821b256319943ff528f90461e3241ad28f106a0212957d2870f9d4ab61e583fb255702143df883590461cf23ebc835106e1f5a954ce330daa38da953c42f082a339a952c23505254a8e23389d6a543394416a8d92a53f051434f8d92a53b1a8494dc69f168d4a6625a9297905a1f6e41087daa52b0f44949c04307e54a462cd86f50d2a14c2947c3cb03da1de43df821d0d8e0ff2946c1d312e908160f5922d0409207e41686ed0e6b1cd440f528b87920f8a944c76f250f208c3df52858a3a14bc22b5283860e2d42940c1eb040149fe0358092a4fb25740e98966a4f70a4c33152799b12064c0c48ced00d636c26b8cd7119a206246674d71832606346b852778bba17ea349c6f50d2549d61e485a308420f8a349c6930a6149ce16a85a5006e080a938c6af0e1903460978158819b033400580d0a4df1b0c389526d870e186c380470fa45e1da21e3c54b0e1d0586379870d0e1e1a442dc859a82b7056c0068160878b07cc02085c105d6084204dc3c706aa0f1204cc09b00120262397c04d07dd1cb6003872f0e5949ae306843aa47f01e491f5269a21643ac36f911aa4cf499c87486dd2225499e37386db21e149962da83eca4c707d418c822aa4c31694100525f8bc608aa92ec2c706e5496e2a3845aa4b3006c0be525787a207cc02780248ea720943a9480d9046203292acd651ac614c2929c5c3009e0fc23ddc7f50f7549464128770a49f1a44368524d8bc210223bbc13106e51cce39987768157071405547e990261fa2201c3d30805492e2f385ef05294926304865e845b07d41165247825e05ea922c14b02a20092921c5910d69490611a8298a47f17ac204c3d3081148f61e985ef08111d2e40c874aa4770e3c1e152398f721d5640987549017206440547998a86115a39dc73b0f3148de2a28393246b1bcc3875233904a1ed23efc5ef04551f3641b87de8e6f1cdc3e652318fbe20dc41347e58fee1f92917c7350fc548b63dd87f50ee948ae1c691fe8ebf1e5c410875ea4531ed44128800a44f071407552258d420e0c37f52238c1218fa910c797104220b290fc235052948762ef85fa8c0b15fc36646038c0615fc302521b8b16164432f52198afe160432f52178ab2476290ac7391061484e2f286cca423177430151ef870a47ba907c717241b474c413520b9072482641491f6a40f15643268712a40b0e341de51f7870247da901c3430ec148060fb81f906e547fe11a8268a3fb10e429851fb8de60e5431d8710a3f301a404a800b01d547de29f86a10dfd1d76415875ca3eb0f541eb8530a3e713b424b84b6a3e301e420251ef8a7e185438051ed857e47ae11a839106e547a61c88268a3cf0af418951e58a7e1bfa8f1c15303811ebe2d985fa8ccf16fc1f9466590461de2078c6650b12199a077c0ef002603c21dbc841076e1cec3d7478b8e761e2a8f0c64f0d8a1c528efc71923bb0a1441e8789902e1e228edc55d0e3147663268718a3af04bc0124829905620a23b2c8370ec9475641f876b8fee1daa8e9c837106947461ab83228ec30e2c1de47398e721d8221bc43708a9) (ReplayFast.packedGroup 6 0x3e5483c931321694f7684090771f2642a41da827500be19ec94785c701154e6e9ee939aa7d34f642ed827526294f9e90d84aea7cb1c8c04d53e3907220a48f753e18bba49229efc3f30b7e3e6a9eec46727533e543738f96a737429437390a6a6ff4cc44eb935d08ce4de67bd81c71e7d4d767a781c71fd14cc608381131e7d3e6623384651f314c960709303043549c693890a5082a42ca98ac7c90f06086a989c5db076a09d433d928ea61b17a411452fda5fa4294205909ca5fb107c209909aa58f420433e90a694af295c0e98a02a4e310ac20990a6906b176441a526f80d21022408c05f1021498602c92fc894f173c25348378b3e4ea2415c5e5264920962e993309047019c9bc482180aa4eda40cc66f2735205e02c93348ffb0f4498a47fb80ce4d723fbc3cb26191fd6033937e8fe71b5496347f183d649823f7c6f324e11ec62aa926e83ff07ac0ff41fd83d607f2101c1eb04050f7e1e483de87c30f241f043e787920f9a10fc1ed043d08660f6821887fb0f2c1fe421b83da086a1ffc3cb07fd1eb621293128f431ec43d047638f621d8a3d3c7f70f4d027e3fb809e8ea31eb43a847458f5a1d123e3c7f50f8d1f2e40b87ca8f2f20843cb47a590561e92398c82b0e611ea641b87a88f3720dc3cd47d390321f4a3a4c8250e911cae411872a8afb1ff42be47ed8ff615f2289c7f30a251fae3f785128f531fac28947a78fe2144a3d2c7ed0a250d4e3d483528e8f1e9c1a947318f4a0d4a04fc747013d001e39880068e571cac003531d8e0a16e498e53db8b2218fa9ecc5db00ce4f5e2339158a7ab179c409538180c24e029e9c1b701314ce603393388baf106c2eb52ef83e64bba4f5c1f513d54b4e37a92d2840316a410051ad80ce46b2935c3d524d50f1e37983c68e5f0f4439753d187564812932c3d124c904ee0e1813a8d371bd434d423f83ee08fa114c1f50451089e0fa822688770f5421d421383e6084a108c1f3042108360f9820c841f07cc107422583ea08921f7c3d107dd0fd61e883f48e1b1bcc386470b8de61c2a384c6f30e110b2e0fc82ca89470f5c251420b83e6082a388c6f30e2147961c491e487e30f441f843ed87a20fb299bc077266d494e1e89252a3f7152c8fd53cf80c2019c7c553cd86ce0d8419153cb804a163411453c98e9a1eca136c5730cb1099e133835904d94f1e0378402a62700e498953c580de4d662f38408880f0f4c20352b38c1218f28f6c5bb26b11f8e1d691ec81bf072c06f422b80da07d44f585e905160a3c115415d859a05723dfc06d26951e0e3d687828f6b10e422d422b84560c541b944af8bca1b2a253c1ed04ee19cc95943fba56217e21f2c04326110f8e01c83cb10021ffc41288230f6a1efc1f183e507fa0fec25784a70aa610d428987e309c54c8699085f8a69707d49a544018bd610023ecc82b0fb14c4e1e485a326254eee1e593baa49f17b418d924ea78701e491e5325a64a1b2a9e0c4b3277f0f241f2421d83da0872998c1ed27020a0499853bd81ee02129a1c5b926851f7e0fa87dea77713641fe531f83da4c7a9dcc4c5036a14123f1c7e310421fba3efc3190fbd4ede2e79334a76b029429853b380ea10229d8c2ff0d9d4d2e2f6934aa75f17b436540d1809a03429d6c1170109201e3a288070bf14eae4038744a75319e42fc53a7a56a021a9d2c4c714c6142438e8646a74706c49c853a1a57e02023a1c743056a1fd43c951f180f2493225ec4bd0a61203e1e991f08ff315f440788250ff14e7e2a384ce902b1784194c3d30651204613a85db03da0f2c235939f1022205440c87ad0f861df43a883ff043e05c4071539f88d6181c337865890132094404474d90461d329cec81910214e6e12785a7088a4d929ccc193010105d602d818b025a05d29cbc77905694e56079826f05694d9e0d7936682eb0c3c26f817526714a3e0f6928ea72706cc9c8c03f012d4e3e2618504a71b19643c187ad10294cf62da933c800b00140b9538b876a0ada99ec4c526791e8e41b87a306a54d5e2f09356a71307b4080827500024afc10c53878bbe18042c186cca66b07b499a537989b24de29c2c5b10c1219fc320538385b212cc0a353818ba611ac8ac53798796176c9bc937f860a4ce29bec1b3007e024a9bdc1f50fbd497e0d2809689ab07d492f44d189a2145c26a43f387a20fca9bcd32907f94dde8ac937581c21d3c3e1537396a24dac5ad537186ce0a4a947c21b056e1de69478778a6df0d64149536d8c02160c365536b87520c841ab83bca6d3178c045475790461d5a9acc3d126b14d9e18e817e811307b404453658c0e187a9b1c49f0a614d862c6858f00494d7e13780eca6bb0f2c187930d26724ca699487c6a6b70f4c2d893598092114c1f8445188a2112c29853578b6a17ea202c3d30bbe10122ebc05b0bad4d563828726a6a719fc9765351833e00029a7c8250ff215f29a6c1f504554b3e2f0808b8b6a1802044c5d9259d0006044800101154d2e18d822aa69319fc2ee8662a68f19fc924533d87a24cf29a2c67f0cc54c6e98d863ca6871a4438286b2a56b4ad43da534183da1764187821ca67f1a44365533d809a0fca99dc2b70cd617f299cc1ed0bb6087299bc5e324c54b060f68191060a4b04044533584ea086a999c26f01e54cc63e393290435175e1e585d709ae)) (q (ReplayFast.packedGroup 6 0x102c846475ba0ee04b4182908102e609d43ad821898271a0c2fd40df98ce037c7be8feb28063e4c2098f95036606dc98893691ef63e3c7cd82f91f160b64182942d1f32304a7f5c06f249a42f27f3d0830826420279fcbff02e22f6a60fc06d0129261e2ef933e81bf001c8f683d1007a4f1c06f81b3036249c484881070b6a0fcc1f8814b130e023405e931303ea00924c3cc672856072c083898724e1037e9e38007007a319c06f81b72622307c2da83f32576140c79f4c1398260c9c7a4c5df01153cfe2da8f3f007a0fc41e881cb1e92023405e86010b1e177401290ab02760d5c1af83bd15c207945814f498396041ca0e4f3fa05a40e436c86010bbe40ea60fc0df2622319c9e381b705f2501401881cb1fda1054a1049db83ea17a49a68025111b0b1409d40dfa78e001c1e8803d18ce49c4a158107039616d41f983f101be50b485540df837a223406f808d1301037e2a39271007a025405e8025093e04ec267835706be0b1416482c1068a180c35a871f0785001e06f81b326f2319c00380df0366276c9e3942f286650ea4edd3c726ba102c7a681c71fcd248e818840b205d037e0038c6713ae037c79f8f911efa3e544918f9300ca13644ed8f9713ae50c24edc0350b9a4fd499583fc924701bc9268c1f1f2d1ece293845681bf037c40a800713ae319c3d990a52066119ca1d47b3a662037c40a800713ae319c3d981cb15da42ac4ed93ef0ad91ece7a49031205e158423384411932324c249c54308ae122e290856881bf4f1c00389d718ce4cc4245805d0f6600fc249846725fa037a249d09b214e3d3ca1293dd006a4fd43db87d3258e124a3d9cc67000e275c9e39331091601749e490a5213a42cc7a88feb0796119c01a93f5013a04b449187b2a7934d7497ec46709b2325a81ac4d909b642ba245cf49206640d4818902f0ac2119c220803527ea122c7f2c7d30f6d037e84e90b31ea2037c01a93c927e92bce0e5856115e5275e97e806f249a3f9484e84212165001e4eb8f3f2812319c4eb80071f2a50a47cb94319f2a319c7be88151f261364998812513b150a67be8043030e307c7c9806509b217341fe87c50fd215849efc5010dc212949ef4c1f880e1b6c7ce49d7800e307c40a89d7036650d24ebcc1f102a001ca18856d27de42ac4eb4c1f800e319c9e39429036606dc98882f926ba119c60f94392877072c57654399fae40b416c9038a85f50bc7a4543787e20fbc2df84cea8534f1c0039429036250d64eb943388ce4d724ebd331024a275aa18d331000e276e09289daa85f071c7eb40df9ea240cc04e80dea8534cc49e38007024a275c23392a3a14e4294373908e93b7276c95194258ac24292855c46908ce42aa935c4c90ccd001e003926b1e7e20547c984131f2a50260d99408a4d7010c00385b507e6319ca14808d00de01b4a1281b3036e4c442819331011617742ef926b28395096a14806f011a001c6339424a85b17740455425a856509407e81cb130d50967a784131ea150764c08477130949ae19382f9283a507ca12926b08ce2722a12cf4f1fd242ac85680fd08d250924c3c98108f211dc2348467130e261485586830ad942468478413212150ae81984132061001e633942900de01b40039402a853010c0928094a17b3e5c9fc81b726223e3c3718f9a9fdb429c85e8fed08ce0b645625427a84610546ee8ddb0a61508e6ea8dd70a6100c681a84152061001e93881b7280a06cc0c394230796105403090351ea641ec7f68305025a072c04e803103da05cc17e8006a84b0b644e15423a4e2429ca02931128431b8c856541f839640a2a0ec1cb205949ae18283072075319e633803d24d64af2a0dc44125154dfe33f85fea4d7506c035926b249a319c01f803d26fd506e035926b249a319c021800d25fa06b40be54199f26102c7c8526b98ce0034035926b02f950260e38f7a8f671cac3d9526ba812319c021803d24d600fc9bfc08f26fd49ae035926aa81301ac20153f3a452501a958d2b1280d49ae2019093a7e6429c210909a9fcb10ac20f909e98cf01ac63384031fca025404b930901ea06ac8488f8f211e15842098467193215b49f790972702180c3e1866b28113f96035840318ce025404b930901ea06ac0d2927121223e3c849908f1fca158403085cd08ce45643e087c324661f4c3d684910916423433b843d27364252225c0a5089649aaa0bd4070b4600e44009415a4664efaa09d0a71f2641dc84092c70b9e4edc33287ff0bf2501c2cf909b23da42a2a08c1d3251d503e9fd91aca81b17348ac53b780be4edaa05c5cf043550263e98490a80f168c2fc5405a126105484754039f2e10547c95401a102105484253ff9f2e10847c853fd8b9a19f48ac93fba55e12429fccf9508563e5a981c05f04ea086c98180e2a6534ca499c53f788ce09d404e85db26494fd62209274a7e71054205909ea7e34f3c7ca908320f24fae2ed8275262b4c548d653dd887a1104221909b21524e6e2dd83f0a17719f433d90ba98cf01ac201930927ba4e6c633856d16da4fbc9f553eda7ca180a633c40316da319c23393ed1f29319e19690811f2642941da84690ac2319c855809b27df1a0c301539ba7362db29f6c56116e54fae7cc8f9308d242aa9eec09501ea49c497e812523da4da4989d2fd24e24f749e784132106) (ReplayFast.packedGroup 6 0x46a489089e5004e010c020803f007a45f4861901d1ee612b4124902d084a423a816d24d2365279612289e523511f7e87087df2059279603580930356454c4f29036a133017c13a85cf251d425e339907493cb01ac926425d84ba082a122c245278e4662122c245235241a44f28fcc848b09147b9803d212b01a404a508d89b2104c1fe4c138bba304a122d1a9048a42347e650918082099a847c5af250248b49df508d80d202b48908095008601048be90c304ce092420f8111135141e60e3901c92ef178c2db934d045208443f1820e8607170c10842458132448407d80ad20d2071c80e803f0362454c1da81cb12fa0914126c38d077a0d841344245a24203ec83481cb076a25f483c90c312ee093412283032406082a181c39907560ea44bc897b04f20c0c83dc7ab0e2941e607d80ad03f609241338976a0ef170c1075075a6b24702839c815233140ee99e917ca07348f487049e5820e119c4f250378dce46ca81ac32d064e0c145aa50338dc64712818c67d224140b6373915282bb00ec9df8203094a05723eac5cf0fa9117e37091c488b3116428c845ea057176c033827708ca4c52814c5db00ce19949af821a8e9f173420a91590f864a1c3e987ff0e9d3fb614885e904593fae148930c8d2f4fcc56e44c189421a5c09d44bd898212f2032c06527753fa61a083bc9fcf0ea41df4fe580c24e0413c93749faf0afc1794f9d8bda08a27cdd23325153e5e11e859a9f2b04ec0124f938396137c5804af1a50e2bc27c8c2790cb13e3e26483f49f17162431e40e380ba038a7becfe515b93dee2ee934681c7072c0714ca3887e49d264cc5b10bf9279626c89e498cf15143844c658b760fd2611c695095d305e2a084cc95e7017c9f44af18ffe501a3ead3b70cfa4ac2018c54308a9001e018806d000e1f52577c14d02752b7601a93f48a031a4425743ff8b564efa018c031000e319c28083ff1ef9248e0b483fc8a03319c01893c70a02001c1ff474f891a17e421e90348a0340c4233908c87ff28345b88167151d00c6003803107fe3e2c036923d0e9e50621ffcc6700623df4280800700c6248c40a8f932832176c2da8811087a026407a87510a0e180c0458f9d0abe19ac2ee84df1f320ffc957848e9247500c7cb93ff080e4c447ce86d51f3500c6003803100da1f5604b803d25791d3e021809681bf0d541954031800e026407a8031278e140463385070abe037c20584670faa04943a7941f124641d23a7c099024a102c2ed806108ce026407a81cb124641fc13a80e313fa1d3c3e1877d07fe05a410f49238c06022c8f685dd0d1227f439181dd15c1204602187e98b6a0fc23eac06108ce180c33589232052010c2da808b0bb60fc43a885dd087a40ec81b848f05021f3c3329287043e1b241ff40df800e140401887d518ce026407a93c7206241dc840827501be42ac9f790b081bf072c02e86030cd6141c2af80df13fa06247f493b9213610fc854868521611f56003809901ea00c49e38c670faa40b48398feb211e16d4092907d23da425440890970bba17fc34190988fab00c49e38501000e319c3f487d493af063c50847e9831e072c4f747d5a062248c2339311267a3f5ca1c82f9032a28ea018d3c700621f52225c5210ad500c600380990a02319c018940102121fa4849812503964c0c23390ab089642c428385050ac6150425d94268fd3173c2ed90a68fab41dc20a907a8f8b09d499247bf82124c0a280c0070f7e14049fc8f95102a104c7c947bf93ae010c3d6c06d012d1d462ef86008a03001c63393c724e2026407a89d7008616d41f8843d28563f9c09291ed0a02104c83c90b51022134485b45018396017483b9425215209d433d80df215613462ee860081bf038c24787510fa9001e63380df000e06cc0db84d11ef63e3c7c683b50a021eb47cb85e3260a0be47cd82d91582305c9f681d518451eb67c78f8d076a19f45478b5b0eb72dd49f2875983aa2dca280cf8f1f1a0ed47be8f8b060a4dca268d3c701be319c3ac8500800f4f1c2688f9318ce3df47ca84d9000e037c2b08ca30ada325c9f78f9889a3001c9e380df18ce1d6c3d681b10f7e3fb426847ad8f5a119ca1d9033205a40ac2b083b519324fb463247ada062423c8408af303960ed49f68adc8eb7319c06f93c70eb513468188fe915e2072c2ef930501161344856909b09662bba3adc50108ce4fc4280846725fa018481c90288a0340c40e58a8e800f4f1c06f8007007a061c633875b0f5a3df47cb8f951f26173426c806507fa1f143f4856127be14047c884ab0db61b9c7cd8f9d249e3e3a81ac59d07e11eb63ad93c701be319c3d687bf15e23fb62338c971fda4bf426f90b89fdb40cc26b903a95e340c4852903503962bc2579caf321491eb63ac92a28eb74f1c06f8007007a061c6338fed03621d6c7be8f7b1f2e3e2c7ca8f930b9e019c26c856107fa1f043e292330fd21eb49ef8f90a11b40a402f903120734fac8154fed8eb64ea47c7475ba78e037c00394130eb3119c5b640df830e319c06f89d7036606dc9e390932832248c02e81cb1fd61d6c03685e3269a4c1417f8a9308ce426c7f490ad025a00e416c84b302e6051c3a987588eb7275c0db81b3278e3fac4919419039601740c38fed08ce1d6c7f4502f8bbe4db27f6c9232832072c5494feba11e))) (q (q (ReplayFast.packedGroup 6 0x168497782f123894c7e07191b3238219c498f93dd27524f7e02e81191e714f761f19199238211a47e68075263e49a29e4c25906e54c7e8e080e323660f8c8cc805d1e7200bc8be802d218619c4015901d004e172407a87c3238a16849e485f908d220147e6930b014201d40009257031a4c7a9e4c0e32366009c02e8f39005a430c017917d005640743e191c50b4203d48e085c90ce217e440187d3091a10f492947c38b86132417883f50186084a1f1c05d1e72016c8e080e3236617243e18027009201148be901d0b464f042fc9417100a12b498583e30316021a9e0c0e323664d748e053bba81643829d4c68713cd4e9637091a8a70317e49aec673224148a6042811722411f0e02e8f3900b6470407191b30b9219c4232864b245204648ac859d0b46168401587c322fa471480e87d30992123421e83f4a453017479c91c101c646cc2e4846502324ab2325c5c90ce2119491440e380ba3ce489081170c96466457691c10c96466489080e320564382071d38122fa470432591990ba6017479c80e31d863b0403993a5218600b49ae53a5809e25da9c5c04d24d54e068e0864b2332174c02e8f39005e4d7299dc3b526754de698291c4a077017479c842d084640ec8d4531f825e41a285bc5d5263d192e99080e3a242470402e8f391f9a09e4080864b22a642dc332874d26f2438499b906908d2038a85bc64b22a64e0402e8f392242040402a873d010a0204576919900ba3ce48f890b6a703017479c8027005a00ac861901d26eb16dc93fc2e90421192e02e8f39224204048e0864b005e00ac8be901d267a46a40d1927f0e7a10b4000527f80ba3ce4332928726f24e04870927f2331192e02e8f39224204048e0805526ea1cf494393810c9646629c0caed27014de62ea8816a6e70b5c9b9464ba242470413c805d1e72040402a93750e7a1d043c8938b0cca192c99a927f21c14dd602e8f39010a02040d18191033246a4834901d23e24cf48cc841122f94c0e2d7928a81ef175401480f726054dce2d68202a6db16bca0d535f8ba600a4087935d88ca4ab2998c2bf06494c862f093b2a62b08548a99069064e0c145a853138bc24c12983c5d500b2040c981c281257f021495f821aa5fb109c8d452c78bc2180295ec05d1e72062c8f89068a5634f048e252af8bc6180293fc07b249942de0c6906895db017420b8f388f7f01740c68f3884bb0b9412e405d80ba2bb43df919900de00f485b47bf95da00f402e87bf22a606dc93f85db0f5a438293fcaed007a01743df9153036e44849e980f5023e025c9848fcd00da41a423381cb2606438285bc7bf22a642b60db8096a0f319f420a85f895db3dcc02e87bf22a606dc83c80971ee64484021804122fa430c133824915d941e6890811500a601bc0368069233243849fb8fcc95db110422c8b2493af06b493f47df88162bca3dfd2af216e017483c8fcd15da1f7c19691211d863b04092803d261241a44eb81cb03661efc80e90e1215a178c861930505aa0be454452afa16e41e47e68aed224204244cc507980d241e401e811f012941e6034805d272641e47b952a380820252914d32122b142f694592290bf142de85b91b2a05301a408f80a1205142de890805d0dc64714988917d0fbe108433e86971ee600f4a0388030f2242dc86185c1217a43840368095041e03d412083b5057142f6890805d0dc64714988917d0fbe108433e86971ee600f4a0387ff0cca1f5485e8fcd20d201a408f81ad012542de3ef912100ba1b8c8e2931122fa108433e9407100249448e490b724e600ec101901d059a0ce40d993a48fbf1f7c8d985c90b9a4a8a3efc7df21c2176c2ea92a3a3324f148e047df80ba171c1968ec31d8201b49b490ad22fa4e4c98290c3203a0be416a8b4508161f7a938c03304924a02609cc132391493e01c82d5040542f60318305043942de02e85a30b4245f498891c4a1631f6c3f550978b820842816c2bf075a0c92122c57f08110176890805d00de40b48d99097048a2dd484dc4090bce1a1a83ac39123fd40b640a805c88bf030c22c424580ba01bc816842b2351017683a91992352104c02e90c308be01042db82110722091489090b11f9a01a408f809704d20d84901909b22a642ce1da8b5aa1373dcc02e909b218542c67608ec300ba430c85690e10b6e466412280f5235244842338561281e19ac33a85ff0bba4702856c04100da25da855c5b7041d117e02e90c3008246a410785b70b82117c8d9509b85d241e283ad1b300ba430c8d486e1238a1b9c1e291528923494440085f880bb46a4122805d023e07ec13391211ee60924248919908262c8a248c06926b2493489091c10cea46cc343842b177d017602e90691f9a46a42b0806b0922017c0309073a1c21f7e91e9198892301ac248846708d241d48cc449180d646a424891b3249a46642098b6c8923091407a91a9224210ac33e93fd092246643e78665276e1f7a02ecfcd235201748d98aed2876104c8394aed88ce41ca02ec24501ea3f3402e91a90ac2072c890842b0eae46640378aed08d241d23abc46727f9001602e874d0eae001406e508f8a3e15a24f2c1ab260d09168d4912113ca466484d90c3048a009c021803f007a45f480e8f73081a12b4124908ea13b12b49df509b80820916122903780d602524f2c24500d6) (ReplayFast.packedGroup 6 0x3ce47e6805501fe45f401793bd010a1cf4332819121c24e040c0827f00ba3ce47e6805501fe45f401793bd010a1cfc928923309a2064487085710b9e4a2c8d9843d2392430c9408241224249c47b9804502ba006c09380ca8303454c13f805d1e723f3402a819121c206740c09069060a20820c0c27f00ba3ce47e6805501fe45f401793bd010a1cf4332819121c206048cc85db270106063fa926b09a204bc03c8180a4d7017479c9153033a09fc7e680550322438417f8821a71244823fad15304fe017479c8fcd00aa03fc8be802f277a021439e86650322438441090690fea4b048cc85c71025208613f805d1e723f3402a80ff22fa00bc9de80850e7e48cc268812f035246a498c91c52076208495884d124d6057a410d03b04fe017479c8fcd00aa03fc8be802f277a021439f925109a20b34410526b80ba3ce407f917d005e09fc7e68055277a021439f923325164944268804b008a430c7b980b7250140ee13f805d1e723f3402a80ff22fa00bc9de80850e7a19940c890e10ae24e02410c20305e2430a13fc0e300ba3ce407f917d085246cc2ee84111026466207fc4d10322438402e8f391f9a015493580ff23524cf48d9903b218600b413f935d257909fe2d2802d0b9e015439f873d24a219943f882031042502c10e82bd06fe09ec13f87a30f0a095281dc4d1009a03fc8d484c50b860fca07fc4d11f9a017479c80ff2366040c81d935081ff017479c8fcd086203fc9a8d3c300ba4d4479c53c38322438402e8f391f9a1cf433293c3274b46cc4109120a4d7134402693c3236649ac8e293a5278646cc268804d24d647142d0819121c2173c02e8f391f9a13141f985c321864f7c3bd93c8a7bf017479c802924a24dcc101915327bb0b349ebc1b502b54f2640b9120a78750b407153c1808e083a9c0d3352241134680e84d123664e0489053bda6ba3f329d4d28b26574cac8d64f918b863e429c0c19121c2017479c802b1f9a015408093b70f024c2c95ec42f0109134602e8f39005606448708fcd00aa134495e91990bb6448408093350f024c2c20b808489a3017479c931f218600ac7e680552242040497e91c50b6613429aec05d01fe3ce298fc5b709a3134407152fd8b5a0b6c0408771040547260259374832347248d981910c0505762d7815ca563017479c802f094a131c97e93bea4c701140af51c99f9a064402e8f392242040409391c18cfa2682761c59d0b861704958917c8d6f01dc93142ef80960bbc35b457b802a055a2b9c04b0b820bc4108431780920fba12ec5a524e108fe1d4920283233f3489080e3032246cc34191c8832319ac02e8f390202038c2f48055047e064412e931f2185097602e8f3904ba011c027804b1ee645f480e84290332000418ac73f24662b7212ec0e30bd208a4137866b00ba3ce40ce805d1e7209742b9419180ba3ce402a807b00ee4664834841d0b9a0644000828f8e7a4a1c9eb425d883a1734000874126161e4440282b50bf209042ce820e847f017479c866b0202038c2f480551d863b048a9823f044e4dec9a6828f0516466400a80092072430c12e837305c20b2c2c18210847f454c02e8f390cd6040407185e900aa3b0c7608319062e0c54834823f051608841b991c1004e4d748618047009e012c7b9917d203a02741e484290b4604b4042873f26161cb4402857b0bf14d7602e8f39263f40e42b951c1a2a6017479c810104ba15ce2049198800b072c002425d80ba3ce402a9039218609742b98f72a073173420e9038847f0c5418b80e30bd2017479c80550452004c004807b233210742e6823f218640e601685a50f8508fe7618ec1047e15cc7b9825d279115ce2e6805d1e72107401483e388ce4ab211fc20b041e0b942c0823f06e5038e8e080e323660f8c7b985732072430c89092ef8b4a1724339849124e141ce0148055277940e68e080e323664d7481c91a920e64c2c40285732382038c8d985c9280e17e48be859d0b42013c8e284c307e540e69e09073261620142b991c101c646cc2e494070bf245f42ce85a10dce013c8e2903922a541ce02e8f3925de014c02c805b20e54bbe2b9805d1e720f8c7b980292453042c042503985d608427c8c04f07e5201e01485c9021e19c43e1c807010915ce02e8f3901c610bc8d943e381c646cc02e8f39085e038c8d98573218616948e085c907c61f0c985880527010f8e1f1919900ba3ce402b805920d24f0c87047c3a63e01749148f388ae74c7c02e8f390f863f3402a857301fe02122b9c7c31f9a470407191b30b921cf4985880d100a448433985f90ae611a47c847c38f86407498f83e32332038c8d9805d1e72028403a92ef277640e4043873d0cca4ea281cc05d20723ce29ddc05d03263ce2977c3e3233201d43e1805d1e7203d489092ef2073016481c52efa382017479c901d0326000439e8665216e40e23e1c04703e64c7c1f1919907a6470407191b30b92017479c92ef1f9a028403a8025025e41a402b93df010a4c2c40293bb0ce2501c2fc917d0b421f0c8e253bb80ba3ce402383e323320f4c0f992ef1f9a01d40508025025e41a402b931f27be021439e866501c646cc9d4c07501da102413785ef27754bbe023931f2242017479c80552382038c8d985c90ce609e408080850e824c2c3c88805056a501c2fc824122fa)) (q (ReplayFast.packedGroup 6 0x1c742b653798d861c5a98cc827244941b62ad80db0399408613185bd042132a616e8797194f20b437f4ca1871214fc3078700993f0e348194237846e1d62624c6a30dd92fd60a9869d05ed08de9bc8ca9046e2fd41c683ff01360d0c612c56d0a0606bc3678647184a4e049f491ce984b312c6138ca719421b140b886a320d92fd61c683ff07621be42a292350c66312498c86c5013615b41a181b50a0630943678c9f17ea03c40a29020846f07441c6937919520ffc2ae83a7071a4e9441c883b10521cd404d832d068608dc2a2870d0d3a4f7c9f4c6c30d8a311a9efc6ed09d215b211bcb77071a08da9d2c7190e2e193c362903317b132a62ae83a726f21c8439193a506820d0c65493df0e321c5c32686c518894f7e41c88290aba1c843919379274a0d041a18ca9065a0e340e88237184e312c4e0c83b0f3e0e9c36282bd062605c46534237871214fc8fb87011382183c3098c1d018647fc1348125025208dc9e4c08d01e532a66548c49184a482c7e653a58e461c842ae838d274a32a41de835f075231247e68839105247948fb869d0d3e309417b8153193d4e969e8855d074e4e945f88718a787480c0a9835f05ed4e963908b77107220a49d283890a7e1c04307824ca74f122c22d53a5815a20e4414875d071a0ef41af93bd274e030c1c481d123ca47dc29f81c90d3a4e944e053bd8a76184c9ddc3890e014ea60a982f6a74f20a43ae91e523ee0e2429f81c90d3a30749d2c13d05ed4e26039802497e3193c3268bf08ea7160c3a953818d3e1a846105379839e28329bac06901e54d76319923494c307545304c1380d2304a9a8c635018609a298fc5372449094e30a91ef25ee094a98ccca918d24c561c79032a57b17ac40952b98cae1c62958c83910524892938cb850cae2cfa935c2fb24c30d9c13251d78d8a1a7c2ac83a10e2e472690691e4a38b14dc34f86fea3671a7c8f251a987b204f426651998d8a47328beca7922a7073c5865121a41a1bfa870c6ed21871cd441d5069892e1c6c81dc7a7107d2fd664d865717e940ce1d583c2a0630eac14c501d892e13827f6c6c90e2d3fae2ac8fcd87423e6e36287169ee7147c2654f3986fe14d405b8ec3828a0722609c041012d2bb60e78aac8fcb1f9441f4821905a1cd437847f59f82072c82f47bf887614c211cc263047218f23c5c4cf09961d86026939a8ea7164431e451387520cf43b044d1898e191a258c3a7039a1c5c0b186bd064912a65e480b71955121e06d8b3e88c701e420143ff87520d041e043538b5e49c2186c96b12c6036c4ae42ef8b6e09fe020820e84e70154080808084e300ec9b9922d2631091e03891d68487176c10d4233a4e2043495b41318142033a097c1310595038e0398fec8197042c000405d81c6032c0c0805c813f173c2d2867d0bf101768cc812f2186038c12191b30bba01742d6937880bb038c12191b304fe448406580ff21c2176c02e8f3900b208cc09790c3005a046c042873d0cca086c1388273250e0ff499c873f24a24ab42308683079607b406992b9040649c4123829f057a1d1c1a98b5b0f3e027c04d872b065a05bc189427f848646cc07185dd019603fc87085db0466017479c812f218600b402c85ff16ea16742da917d04fe4ab404284731f361cfa13fc47f090e4ea2121c0cb025e430c07180ff21c2017479c8059048619ac08c9038848708cc8188b748467032c071818115da46620c0c07526b104be071805d1e7206040979359082e4662097c18101c604bc9ac9198834f00bc0d193a7263106460948996825f038c09791b30b6e304a0aec4b307fd04be02e8f3901c6032c07f90e100b204bc0ae8191203a012c2b982e9238a08442d085c322fa00bc043873f0dc248cc8d493bf036a1a8c504419182ba04bc07180cb01fe43842ed805d1e72016401580870e7e1cf49858665100a086c137819105d647142d081a68323017479c802b24663b0c108804f008e45f456e8f7282bb04bc07180cb01fe43842ed818100ba3ce402c915302ba064480e802b010e498439e826f0cca4ce417f823300360612119c0f30195069e2fc866b01e106462b99032825f017479c812f033a454a097c05d1e7204bc1748193203904be0c387bf20d204bc9dd901c825f06040f980cb009604bc17782110416161401292d1014209a20c0c05d1e72032c0389069031a032c03880752332017479c931f236610740ae80e301fe43842ed906900b20644174901d0056021c39e8665043604b499c839d00ba3ce420e805905d2407401580870e7a4a1c8d684630e7e1d4c17591c5059a051c25481808323017479c80cb00ea466498f91b3083a002407180ff21c20164108859d0b8617048be91c5005e2d14043873f0d4650520c0c05d1e7210742ed83cb00b207b406580d301c6192416682e905d640748e2802b0b42021c39f873d26161d4c3968665250e20140a3821b235a41e4258823308c20a143c5851282bb038c06580ff262a438207fc0731fd5032e0c0827f00ba3ce47e6805501fe45f401793bd010a1cf433284d10322438406590c300964dd49d240cb80ba3ce407f917d005e09fc7e68055277a021439f92330302134406581b523524c6481d81a720d2061c1969251027a0644870928104060dfc890824327120c2c18687a30f2a0b72065c27f00ba) (q (ReplayFast.packedGroup 6 0x34e474154539a723472a27c66f049e0ad43c788091032396469cc5ef27652e7e013852f0a4a1474295943b1a16378c086866f28a60ad43c7879310124c2c40c8dd1009a35cc5cf808100b651525cfc1c3030e06640c58dcd1b320c640bd427384e634e41ad836d04d250f45cf943b289d51569d99422a8a7171c2f785e31baa376c02d859f083a1f0aa27c1c5163609e40798d3e9a73513c1ad836d04d250f41398b9f287619bc100877310161e449ce8819038a34e40798d4e9a7350f402681c501e6071c69c544f86b60db4134943d04e62e7ca1d835b06da09a40e2944f16354e7613c80fb05692e7ea1d8b9e9783010c5e04b9f9a5a14bc28e8b9f1b1e01345e0c45d1cd211162228b24973f071c6964273a87a012c1398d2d038e363a403c5e3045109ce28e852f038a070c92b845d287a01041ad836d04d2181c33788071a32331c2d3939d1a1e08a42e385e304e63492403c24f100e11145cf86571781201e1278ce128a637dc11485ef0bc63964730805b083a167c403545384ee2c6aa28c2770baa016415a877904354e760e282770baa016410d877d273a196407984691a094f2e0fa93caa89f09e40798d04a877513ca1d8d28a89f09241278ddea89b513413c82751c15513629785250a3a14ac6a1944b84ee4952a22c1c501e550f61ad836d04d214bc28e943d1c52344ca25845b1b9209442219444a8970d6c1b682692885511e6fb82751a9d510e0e181c5288d50f6a1e835b06da09a40e181c52886092c12794471a1551260e280f3244e09bc07a92bea88750f41ad836d04d214bc28e944308ba50fca225447841e07cc2c28024a88b070c0e288d711b20092453c1c3038a22944538024a8870d6c1b68269038607141e888a5004950f61ad836d04d2070c0e28d29287a00940f98ddf04922292a1ec35b06da09a4a1e8e071a5207141e883d31cca39fc01a85db00ce51146ef82490b5e4a04a21876ea88b161410754438cca4cd4a20c21b2666357aa1ec52f038614740e281f5004a0f442c2845d287a34a4a20820f1bbd51061e88e650492110446c543d8a3a14bc1e8845d288250f2248c4910fe1510628e852f07a2117412588d9287f110c21f8d18a87b1614a1e824f08862362a1ec20f1a1550ee1258d0aa86703d49134273838a070c92b8d19004e01040258cc71a0e10a4a0b85f909662014698930b0b8209cc0cc820d1a2d09ce0e2800104e603d40758d048fdf15241c987ee841b0bac10654278cba1022311c6230c5a166aa0ac1f703ea0a4a178c54f0a661e9214dc2f105351ab611d82988c570f441ea84548c4318ac310859a8d4f1a9c356859aa827162c2bf86b8a7e307544be52478846108479a52219e3610bc8bd51d58c1610ea81dc49709de12da624c3a723a90b7e91082de85371704109429785360d8414b4c258c6211523cfc55728251d6e38b90c3066e312211bc237282a2a3a3acc6c3092e10d429a903b0e2d08de547879f046e1d64923838f07162dd4391875b068230923adca8f046e1d6a923ca8f0f3e08dc3ac924706864f945ba5247951e1e7c11b8759248e2dd43918fe927ca15b419681b7024e034c5a28b5116e20af49f85247951e07444ca4a478a8a291a8eec65723ba1c6a7e6c649042a3d6e1d58294993b1a9416e4c45871e1c841ff4c27871e48d25fbc38f0e420f0a4e0c55d074e1b24a1942378f3e2a3c11b89c116452fc61c5834307812f66039822493833d6c4e083ff20662fdc5f8839f07462f625fbc789107a491a5f8d03317e240cc59a8b6d054608c406d828493833d6c3ac8c450e4220e441491ef13822fdc1518c9c93833fa46258a5d259a309c19689c0988b509c1a0855d23b23f3462254279eb64b34923cbf11fdd476ea13882c9fdf0e9c8ed4c9d8aba0e9c118864f0e3220f43c4828501b632727adc38f16ee47bc1d3855d104e474c38b86c316e129967ad81c71fdd298e281856c94bf16f41074a5d8756480a523c721246928de29d87008f571b1415e87ab0e2d28ae1108346943b0c6403b92468f3f1e7c5478237148e073c50e8a2b14ca47bc41391d323b22972515c3a7071e1c848198a5d17e228ac90b82310546036c8ee479f951e1e7c0e78a628f3f2a3c52393e5065a1c8c2b684e9146e0e3c1c5879f039e297c53286a128731b0c40fc81f23c950d637690c30e2d28de547903307860ea451b81cf0aba0e9c52e8a5f14561b1406d8657286705c4a18c71b23ab47540e6542f80ee0892530c5bd0419291e0e78a60946f073c523479f839e28da3a3c79f0e8d0b4616881c8a85b1794330542b8e3e026aa14c343013549b629d926ca84f1f6c25b54258a064bc2312c62f0c4a166aa10c08f0251507e1cd93798aaa4de2a0ec69d23c9506e1cd87169fd30ea47f44237846e2a3aa0cc54f1f9908de11b941583a62d6a3ebc49709da1b0c25b87d70e2d504e1d39378a81f155c1d386c3241f483c8d9535d872a4d72a04c5430ad1500605f9400a3b3156c1d391d8a80b03fc19354038c9e1c62a00c0bb00494ffe061863b274d4ff6290845aa7f31d940e653f788ae1f762dd83f28e771cec3ee53f58aba3f329f9c0c3025132a61c18ca8a7e30e7c2ab81710d8e0734189879f0ed14d762a2935ca7d716fc1f853e9893e04ea9efc22101ce0a4a9d2c7630fb94d7638e935ca703) (ReplayFast.packedGroup 6 0xfc70c8dc91af6115c56e84410f7a1ccc10192731c2a06dc0a08a0e801f05d4712820102ba003c0138e211a26032c66d8319245211740288e1482bb168c2d28e19009e3722028c73f24a248cc0138e391c6a3f143698e1900a2012c6bd815d1c621a4417586b880a3009c6e4805127ba080a369c027009e01346e48d7b04060b3416d86d31c613f169289233004e12949df8e19009e37249b082029c734c2c402873f2466009c2e585f90cd61b547188e391f8a129426193bf1c313f16382836d06b64c743238745840e098a22ec73f24a248cc013845d1c32168c9df84a50e8a1b7471a47458dc638c49a18e3888bb013c0268dc924e635ea18cc1c300b2015c6f88da1030a0c7c18c8e350dba3852007c201004e003c0088e2102ea389468980cb038a16742dd85bd0b7238646e48e311f8a336c02884292676129492293bf0f7a1d1439993731c2a042c042805900ae117299dce2519b610a46e4933b0eea080c9b982cd27ae385299dc7bb26d93f167188dc91c320d6c28e83690a5600fc6bd84d305f6392625982db168d08061008e2093ab070c0e285971f8908060ba8e251a26032c1b681c306b60714100802503e607d42c3859504c637246f880330b4a173c4ea8e49267617e4400925104061f749b0c4c5098635ec16d8e30a677161c217841507e6336c70e84c3080e38c436a8e349c9305d47128ca38bee08da4eacd130a5e147470c845708421a5c33586408403344c297851d040122e622088b884030f441e98e191c3a115c0d1c44108162482043c05b0346021a0bac1750e960804065474b838607149b041758e96336c0ba8e190196108c6898441021e4a142d889d50246180450ec36d06c607142ee85e3052a03ca3b8c5890c891d2e18a8d1288bb368450e8df086a7032c0cdc5b10c0105d606585b1008601341a9819b1af6336c2f185e10bbe37c470e8e3502ea11746d045ff860e2d0222ec1c306c60da40be8185035e0c8a1a9c04319b63884139c42d046d08062d8819b8bfe1a1471c40cba87a032c7148d1304e638640cd804f1b9209440218cdb004e08043b987750e964c2c1a98e250886043c21780b9000602121a9c04f009a344c7148dc904a235ec1ad836d04d214bc28e836908b6499422184c31c620bec16d8ba88337010c66d8e210336106c2188352888b1dc4040419b8086336c0268d7b1c42066c0278dc928a60802139c0cb1a2638a4a1e844504a209cc6e4435386a63892139c04b04e5111628e852f07b211740658d131c520d6c1b6826908890d4e9268e1c862b00fc139c1c71af5032ea1e82731a52032c678820d807e071c6c640cb84e60d6c1b68269287a032c7328d29004e0d4c6ef804b041a3a9421483151c92328c75c4e49a88a0a44a2c8e06994719cc2e48696862b09cc1ad836d04d250f40658e65004e34a41a98ddf0096083475284291abe0c54839420d9cca0834208924d1cfd083673283531bbe16dc6c6810d19461cfc39e8741246619943c8815d1d7a4e64a1d8e7f287e381c2f18229041a09bc99d8e48a87f07142ed8817288150ee2db92c6a733016c02b8e7f23e236d2651c10d262602146da805b23e239fa1a9c10d06a61dd49858ca31d4a493473f805b08220212651c3530eea4c2c086842920e602149778d5f00b23ae4a2282911c0d032e6948027009e010c026943b1bbe33c46c6810d19464c4c6da93991d4a50fc0658081083a016473f923d1c0d50fe0e1818702f94e6601393131b6a47c473f805b27314c4e02b818b0101328e694873f24a24a0412e859d0b5a3a9475e943f1d2e328c9898e7ea87f14bc28e84c308b60fb2651c41b1645206604e80fb017109ce1ad836d04d250f4139943f1032093c297851d1946116c2218115289d328e40c8043007e328c6c1c1c71b05328e28e852f00861174a2a4819804e331c0218041007e3464a1d8d0b194634942ee93051a0e342c68c835b0a3a0da42958d3105f6134c40c4ca38fe21dd43dd8ca2a87f09cca2d943f26b23472a1fd45b04e650f4a318d05082e009c080805b010a1cfc9199251287e342c2d49460a87f009c0e181c524ae50faa31c027082e517aa30d43b2502342aa2fc05b038a03cc1488d0f28bb176ca2447c380b619e42cf841d0b9a1f0aa2dc4430a5e147422d810d049e01fc1ad836d04d2513aa2cc0590b9e5122a2bc42f030239eaa29c7752616032aa27c129135550ce20b842d1ced2f060e38d88973f2a940e78a1e903312cc16d8bac84e70db41b18273053209bca1e835b04d207145cf944f004e2f043378819198e010c0208d192876342c2d382b5250234e6928878e903319bc12782b50f1e20249288819040234e4027804319a534e667080411ba12f06297851d1a5a33d41278bc0973f0db41b18273052a0a64137943d004e34e4a1d8b9f0b524a043b98791286619ec15a543386da0d8ca1982989a730db41b18273052a0a64a1e835b04d214bc0e1851d038a495c22e8d39289f03d40754d39809607140e1925704de009c69c94570cde513ca29824f056a1e3c3c98809261620640408d83030e062c0cc8da51c7a0c6498054539a321044a29544f8cde07140e19257010a1cfc3a092330f22513aa2bcd2d1cd2515612784449a7307140e192571a71513e15a824f287f34642d3943f251534e602d9453289e))))) (q (q (q (ReplayFast.packedGroup 6 0x4a140218025013e349411b84131a424cf49888f7b1a0e34c417d829b05b623ba04fc5db00ce071420a8315013d0f861f08d19095316ec02183f087c3176c03381c5081640ac69693851a4a19f4a0383158ffe1994999821a84db0d6c1b680af04c6003c065852f0a4a0d8c28e83d10b0a164c22b86410cd609b468c8d0f1a16102c03385db007640ac69693850d023494a0388010ffe48cc9288665250e49d43f8821b235a0a7c23883c30ad6245a136c35b06da02bc131852f0a3a0f4422b8011001e229c45c81fd84923742057c1c50386495c297851d08ae07cc01a8041004a020c00780cb015e34640d1c40b046d066643581cf113502be0e281c303e6010401292570b7a068c02080af04220ba46c140af86b60d8c1de8e3d076a22d2041c3d3006a0d6c1b18d1d1cb2110444581c7039e074c6c3885f121a06c41de408185ae2c7201ac08104da00d40078fe51f8a020c06580af08de06640fe84411a3a0f8414d41fd9cb2016c23284671cd2353c304867f0bba198c148945d1bed066601a808104da02bc239846f001e046c21e8fe51f8a020c065852f06da070c1ad852506c6147429581c507a2495c1319385053612a4a118e8304920664234878f0f26354c928930b01e607f418a829503ea00940a0804d1b0d12a629785250a3a14ac0e2805b08ca119c6f19255049203cc042826f0e850a6e2ba8d1c84db070c0e292ab24ae4e62057c0811f8a02bc68e8417001e046c0658fe501064ab42e385d3268e34b2057c00f1fca3f140418035088202bc13680811cb2105c08d80cb053619fc9af8e688537032c0078fe51f8a020c2d889e7024628742fe426d8196003c335867527c239a2057c0810052003c08d8035087a3f947e2808301960db40e1835b038a495c1319385015e12a433a84831bc63a0c02d92ad0ae208ca057c685038a070c92b8b27049237b2040c035087a003c7f28fc50106032c1b681c306b607146638ce50882338492b826319a64e141248cf50cea1194a1f8bc8806b032c0078fe51f8a020c0e181c50102331c0578cd324ae33847bd803481731d2405c403599ca102c01a8115038a33d433a84650ba603ec09f8ccb0fa21f3c0799233101a09bc136928a815f02041ad836d03f6098c663800f04923f1467280af19ea119459340af801e032c7f28fc51ef6020a040c0cb001e3f947e280830b6214bc0e185250a3a14ac0e2811b015e105c21194331a3a396499e92571b0e508c124808103320a6c7414199838a19d49ce82b52666354a040c0290f1e1e4c3a49251261602e40fe800302820202057c00f02363f947e28083015e066468e457588ca34b20ccc05b001e070c0e281991a16495c9cc8d19010a1cfc3a092330fa64a2c09f85711a5a4ab41f0c46728be34120ccc05b019616c4007802d010a1d043e9813f053634b2057c0af03320d6c1b681fb04c62c8a0ccc00f1fca3f1404180cb0a5e149428e852b0332508c2d8935f07c1066629781c30a3a071492b845716d506467348d4f01fe37da09fc67508ca1232057c1990e7e003c124802901963f947e280830b62064409f935f015e0f866f1829b8cfe49da057d35f079648cc12080290a5e070c28e81c524ae115c9c28e69251615d42d58ec7053602bc6c7413fa466092412081c3038a375492b8e5907924a2c2ba85ab1d0e0a6c6c380af815e04fa0c8c00f02363f1429781c30a3a071402d8dd524ae115c0c84199801e0924120811b1fca3f1404183e100b6016402b8dfb1baa36a4a219337009639046c3819900010f8600780292759020e29781c30a3a07146928ced1cf600a408d84170796016c9ca80830492376c0f9925708ae398448d8921015e00940258d89027e1cfc042413fa4661cb409f83e0810734946768e7b02364e5402d8417005214bc0e1851d038a20646ed81f324ae115c7308bbb1242009402582071b1230740a0814501064ad41f04819a72a016c20b8029038a4d7c04282331d521cfc2b887491032356ca2480f30522380a9cac05b082e00a40e181c50882398492b8ddb0492021411987410ae21e44956846708e64e546ad4fc5a47a3f12a22d43f0bf951061318642a87f1a14680543d884637da9d0c059274242da9eec4231cd13f1692683f71fca003c1b681c306b607146928ced1c0600a4086805927ba3aa47e28e6124ae098c6ed82491316048ca2b82330ae251227e2c059021a00a42208423010a1cfc39e92330cca4a2c2b8881704363f146ad53dd80b2043401481c3038a19d413b90b70efa1e043c8930b056a021412484231bb6495c73053d7852a51129ccc029005e34629b6c5e30bf94d861ad83630779490e921863ea677174c95652ab805a00a4685429b80960a6a2ebc05b2556175a939cce5081e33827f2cfe5046e48a420a935919c948a621782369fcb08dc0e181c51fca495c81cc42f084233827f2c237001e07142178cc719ea334c339824904ba04543b98791273a0ad4665826f025203a27e2c26f288938e605b8a269c6306040914a0f8b221912369c05b2071117603384a681f7027407d846b1fc90c662f4865e862b046c000420180b60ff20bac6092585003e0ba8e25001e0576215823680a30c6c366400f82ea38941008d13001e0c542178cda801f05d4712820102ba009c7108d130a5e147400780430082) (ReplayFast.packedGroup 6 0x38a250ec2e9099d01e670380550af241cc39e928727b239fc50e8665043a0bfc03c4a1d8bb248fc7604579882e10bc73f91f11d4901e639e928703864f6473f80790309086614085d508d24c920b5c1ed0e9a199410d821901ba15e40b5872a93bb1d2c20449ad935a2b840e78a52935b07740e989fc8f8b119c3e2497980d2032a48dc41728ad245e00480f291d301cc07948d596ca074c54c48d3839e261245ec53f277522e60b886c91b7d22d609480ee914f06349d0486b96da2cd406d8a8e9097356c20a8d5290071ef43e9c46908ce3a0a3e2c9ad016e27723dec52f0a4a1474295925508ca354a3dbc46716711d5e20a87568e67074c4c9469783864cb2246c10b12ea123434085250a3a15aa256c9750a5e0db429283630a3a14ac14c8999131a036c6a39255289a119403d8d52891b07544cf425d84ba34e415a42b184ea2c6a0c8c41726bd045e66d835b06da045c134810b19e2331c12781291315045e0c8800f022e332c03a807300e216c466b8cdb06da0d8c7bd8cf5052a09dc15885df28890ade13b9397216d06460078117199601d4672807319ae176c0388cd1198e336c085801719da064413b8cf50cfa10543fd869719fa33842f282b70c121ff467c85a120f21ffc33293b126710ade66d8cc7021614bc1b6835b0a3a09a4678845b049e110ca2741919996336c0c88cec8563334466b8ce506c60da467e832b09be0c3c5ee419180e6335c029807519ca176c10d877d0f220adc678800903220ac424680e7251912360e98a8686a70c840fec3051661045e007811719ca01e46688cdb00f6335c13a836301a60db414981fc856f093c33c82b4832309040c8429ba4e633b208bc00f022e01dc66880d30216048c23381cb130107f6069810b0242072c4bc4117822e335a0c8c24914be334a09fc46b17fd045e0078cdb0bb6331c04e810b00a6119c3e2410b801e045c689810b01f2336c0348d46822f045c0888105198e01a46824035827e00d420784251ced04fe72c8e610832397201ac0351cf5020e2c28587004900d62068e92801f00d404181f50f260a6c15b800f013f10542108e58801f0adc14d8083013e17a4114826f001e04fc08a8649006a07d43c9821503fa39640c885cd00c20274233937683fb07140e1808303ea07f4012800f013e03fc09f81150a5e147401a879308ae1104092884a83fb0adc007829b0cfa020c01a81f50f26027c07f813f022a0db41ad804104c607f42208add0f6e1ef43e98733091a097469f84671ba90ade007829b010600d40fa8793013e17a4114813f06da070c1ad81c507a60094020803f04c60adc0fe8add0f7a1ccc12e81c71ae507f602081fd16450ade33e8421284e07f4596429b8196020c297851d006a07d43c98457013e3dec07f813f03860714730844105360f4c012803f17810a6e6ad87931cc239ec2058467192504fe04f80cb027e3dec692413f801e020c04f80ff1a0a04242f4822904de00d40fa81c3038a04fc020802507a634742338125109904fe0fa87931a32108433e8d050212070c0e2813f004a0f4c68e8467117904fe68581f50f26346401d85a3007e341c09f934b1a6a172ca0394171002200c25692510f22348410182b7036e0b341d8834a827f00fc6838d0b06b60da468b82f305aa2d1204fc035010607d43c980cb0386071404f85bd008208443a58025269a0f4c289813f06a6110414d886a86a70f4c1a9886b9122074c487413f8a5e147422b888b03a6243204fc00f006a020c04f813f03ea1e4c1b6835b04c648f4297851d08ae2c9c14d835308822eec20584211cf50d4e72c84651cd104fe120813f0082510a09fc1f50f2607f409f84211a4a09246ed413f83ea04fc91e8742827f1e4c0fe83f7027e0a6c5b6413f822a09242208ddb1bc63df409f41fd83fa3462136c1d5122d02be34285fc813f020c2f183528107020c18a8083001e00d4057835b06da098c04f826d03021d0a3e8c1cf10a91d0e29785250a3a14ac68e8249284509b6453803f0302361c0e38d1c81070d6c1b680af04c600d400780cb06c60a4c3a18083289a09b43e88249103209743ba87bb10d62b74a23486b8086229a40ccd5b04ea380a3e8cdc504ea34fa136c6092691020e007874306c60db4149809f06b602bc13180830b1e234c12484091ba9020e1b1836d0526027c01a852f038614740e2879308ae020c13680248f27070c0e283d1008600923a1c36306da0a4c04f8035001e34746878d0504ea0f4c0e181c504da22a4012426d8a5e1474021845716722cd42378b36813f003c1b68363013e0a4c1368d0f1a0a15d623383e184ea2ce2136c36306da027c149852f04da0d6c0578263006a003c065851d0aea1d0c22b83e108821e4c1248bba8f2704546e293cf1a7e176c233809d04ea4dda3a1c36306da0a4c0e181c500861d2c0128595115219a4a2645758386071420583e100861d2c01285950aea4d14a2688d311d209247cc43e19ba2353c6fb824908ce09d45d0409f84da0d6c1b680af04c600d400780cb013e0c541f08743046e10543a4c40b1cc11d0e0e181c5008600942ba82368e83073c439457586b60da420a84130fba376c74984c3098a09247568d8905f60b6c46a43e1819616c450e937e862b0db41b193d6813f0fdc0e1835b06d207146878d0b07c2)) (q (ReplayFast.packedGroup 6 0x3c02483e38846105c72c428f8d0a4c720b6c5af249d03ee004923c81c30a6411440dd80124934032c07f00aa019411b91ed207208dc032805523da108c730407d83e6011c012402f838a009c017802d1c3237242298261019d019603e8065001e0db41b18073052a0372032c0e100aa1824007807d00e201cc331891b051e019473d8e031b621feca168eb080cb198c03e891b001e01c40298009021603ec3c0930b0f8e02140009399005200ac0c38d1d1a12341c34b85cd00ca348207dc66300fa038448d828f00aa1824007807100e64bb4a1680fb1bf636a49878e8a81f7003c03e807100e6014c08580fb02da00a4042873d250e19f46d087f71c690a3e007807100e6014c13780e707c639ec6fd828f28150f8e007805302160f8c6928e030052176c95f43e3801e014c085828f281647046f8428f801e014c085878126160214000802919a5038602a800f00fa198c3408e8f01c2039c20b810b132905b607d802902da105c7018db10ff63ac20b6c5c7083a1b4c042873d26164a1c40285f9280e16840b68d9d106a36fa0b6c5c70fee01946f48e0f1d3e39bc76892c10986394c175941281f734946848d0f1a6a10743fd40e180fa037603f88b480fb198c0078053021601fc03e8e7b1c3a354c68e809d085e41cc39e874d01ba038413c80fb1d05037603f80dd01f738740858055024619f424689a081bb1f4c6a9407d81ba198c0078053021603ec20e85cd00fa01dc0b68029010a4ab439e930b250e201423387bd00a601dc69d87f71ad2351c2e680550b7a006430492c319f241e20b6c5cd083a34141478cf080fb107403e80291a2634145798d0e80fb0d8c1b6829300fe003c03e841d00a6042c02a852f0a4a147429580850e7a19940b68d471a8642dc99c925505fe05fc1f18d690bca08cc6b643e3810a1cf433285d70112355c0d78d4a82db10742e6810b07c503ee0078053021638946928d5b0052105c042873d0cca03ec6d880771c06176c40b40fb80aa38946ad8d25001e105c07d8ea90216198c03f816300fa17a40b6826f1d6a08ce30486810cc105b620b80530052021439e874d013a119c07040dd8cc6003c029810b06da0d8c96292ab1a52021439f873d24a24a1c69683cb1a2e09bc149822100ee03747128ddb1a4a356c6d881eb0466092404e872d0ae22a140b683fc81bb0f2c085800f00a64aac042873d0e9a4a1c2e683fd1abe34fc6858d99013a03740b68171115e1caa6afc10b001e014c042873d250e17341fe83cb0e9a1cfc0f58d311a8e344c6d0809d0e5a05b406e4d318cfa1b4a696ce7b1c3a1d0c3f88dd49a53105c2178e7a9a2f01fc68b4d1988d64ab268bc10b001e01540918999095a25d44c6848d01b626846a3867d1ab533e62d086911acd33c6000907319a5198e0078075021601fc09184ad06c6003c03a836d00f60a4c02a86090bce198c091848c9783011c5e040af8b6202ba669c18d1a11331e91e8cd6983b39ec2088e60978316f4130820e966f1b2c1924add83a62242136c1d304d9226e44281e5113525e608f800e925b0a04235829d9e7e2ad209fc36d06c60a746d68d3b1b3a36a46dc8dbf09ae0a0409f48a7839e26023a4c7491cf51f16004803d001d1e4e96b927c8107070c0e2808281970d8c1b682931a8e38746f88e2d1c6a1f4c14084df17fd02c61b6835b038a0324066804704c901e601e809480ab08dc0658d5f00f239fc23387c500aa02c46ef835b06d210542098ea51d2e4c4499e8ebd05f6363416d8ac511de072c3c9806b1b6901e602a80791a5201243e2806f13b91f1606580b100f234a41b6835b04ca049c07e4579838607140fa807b00490156058851d0a5e115406580791a520154093836d06b6071401e8265019d015628e852f08aa39940658d5f0162377c03c8d2901fa4b54120803d19e2040c211805504d716bc01d816fa56e4a02065ce290162377c03c8d2906da070c1ad81c504ca032c07e80f5023e33c4016816f00ea09ac01281f51c0e08dc2bc81811b6a229c75c426b816201e4694836d06b6099407e811f19e20124732820d884608da0b7c0b100f234a41b6835b04ca03f408f8cf11cfe05ae20b823681fb14bc28e81c5019a031c0248454819714740e280110c56033a058c237016233c420b842f1cfe50ec75240b1816201e4694804706b60da40378e7f082a102c2098ea51cca3a5c2db90ab10224cf4997821101864f4c17b40b180f234a402381f30386071492b802507a639942058e7e80f302b403c8d5f02d6083407e8cf1021e01e46af80ad019600a402c80850e7a4a1c332873f03da14bc28e80ad08b601d40388e7f1b6a0f2c2ed933907fa05c40b78a9101621cb2106ce0700e6003a0b5c0fd19e202b40b540fd80f2357c056897880f301e467880fd08d2119c75c93c51cfd03f603c8cf10a5e1474056845b01fa01bc73f820d1cca01bc73f823710221054752420d8882102c64940fd80f233c4297851d015a116c0e181c5041a3994220892d01f90836056836d03860d6c0e2879324ae24b413580b711b503f6497820d004901e607e80d30a5e1474056845b06da0d6c03f8079001e09a4091807b0f8a39fa03cc0ad00f205ae297851d08b610bc2118ea51cca16d41f88009019501e604e80fd00aa381c03c8db5005241cc39e816b04ea) (q (ReplayFast.packedGroup 6 0x1f60e181c500f9048e2dc931a822f10742148e5882030b6c10140fb859a191a070c0670c95032e004840880cb0fec10d405380e203ca017c1d31525009e02a836d06c6009c01780531996032c0328ce50bc2038414980fb08d24d4c67a40fb804e00bc1b1805306da03841498cdb19960f8466b40e1804e00bc0328ce507a603ec2bc4065805e009c0328ce901bb104c11b40cb805e009c0298ccb00ca33a466d811700aa33b433e842b0196339423380610b9a47b48ac8af119c1032e0328027005e33a4676842b19b619f40298ccb0212045c02a81c507a6032c2bc8cd704ea1f549db8ce10efa114c3c880cf04820ad2065cce919da10ac66d81170012012467087d5198d01ee2d18425094d014e013802f00f601d4672806519d201c4668807319ae176c0298cdb00aa104c815908d0ff633d43e48cfd0f061794121826f0466340203dc065004e00bc67481170a4a14742b4856100f6338404ec41f046d01ee0e181c507a201244638024805f00bc03d807f80d225e203dc36306da0154032823700fe01b4149806f00f639dc7108d570aea37fa03dc05500ca00bc11b807f00da01bc07a806500aa01ec8f6805300aa104c2158d531a3a37ec73d809d1ef60864741407f8f8a003c3a591ed081201ee03d8e77083e396203dc40b08263972017c065005e003c085806f00d601ec0658e251c3a3684710807f09b22762065c065005e003c085836300da0db40348293131a01ec0378819132a01fe20a842b1ced01ee017800f00aa3dec03d836300da0db4034829300de01fc6f8407b801e01a41b1806d06da0a4ca268122805f1f140328055038a031c1f191ed048200bc3a5805300de01b4034806b000e01ec01a85dd0bbe0404065813e80f70714063824125aa10f402a83e301c2037418a402f80aa1f148f6807b005e025206ec5af01b900be3e292d500aa0714063862904820f8c017806500a601bc0368069006a0ff408080e080f701543e2802f25aa071406386390bf5019603d806500de1f144ee4401818618f203dc065004e12346769321004e0154032848d19da47c46688cdb07a60db41b1836919963dec67a829908d209e4926840100f633f4195840519ad123611b8027022e01548f6903880cb009c02a8065091a045c8f69273046d12360328055091a003c8f6809f046d12363e2806500aa0db41b1806d00d20a4c24685a11bf6354c9db82750cfa04243be886b0f22027c15a85bb23da090410787428b430194256c415046d12361b1806d06da01a41498e1d1a8e1054435406580ca39ec0138ced1c4a01541b68363095a01b4034848d10960a4c40c87b6895b003c8f68749046d123603680691c062bcc6ad43e3838a098406343159cb237dc5798d4e81bb00ec06e40e19b92386401d80e08247042c4c6406580ca180a080c12300aa071406382610201048e29785250a3a14ac7058e691d061f7c92a4101a89a0db41b182950b42048c18a81010ede199485b81091a850c560848d4e8247042469f4101807616bc940407f9c3a38b40348d4708d60a0459c4065804e01541b6836306d219fc03f85e30bbe0a54032800f022e01a4035832b020251340658da082032a1c59d88b91661019603f85e300aa19fc342802723da0404004802f0246019466d41238a4a1474046856b0a0d040618a81011c3a38b46f88e191a8e019c205882482030c541b68363052a003c032944d007a070c0e288a91156009203fc19b00a901966728cf519c2335c205902a805f071406386350191009e02a81c3038a01fc0328027046e040401781f50bc64d1c1f183d123da00940858073095900be02a80651ef608dc08094330cc600bc246827700aa08dc080848d06da0d8c14a802f00ca01fc1f191ed267a003c08580530b42048c03886970f024c2c2eb80290056341a34bd0b70cc7105c6fd45d7882e361c9898da88b4303bc40189b68ae3073c55a448d882e3a0a080c02700ca01fc02a836d06c60f4c2bc848d001e042c03a8293020212b609184ac891b00bc032811b091a014c926448d846e01548f683d3004e15e403285e1005e16c41b681c306c607142468075030250f49ee8025052a09dc2ea88770bf619aca08448d80aa0f4c013857900ca0db41b18293020201948f883d3004e15e4017944d06c60db4149823700aa47b41b4943d27ba100419584231a9e36947378469080b0c3c5ed43fd86da0d8c93d41018bc24d4a07bc0192595038602a81c50192031c21e824104c237242d780dda51648b4940402f805e05ac70e402f805e037403a8d4707a6009c2bc8df100b2019402a8f7b1c5a03840858d13013a0862070d35b08463862017c0dd00ea351c1e980270af237c402c806500aa3dec71680f71a2600bc98340dd87a6009c2bc806500aa070c0e2800f004a4d6c70c84231be20d8c1b4840523e238d41958da1061e23ea013c009001e0124013820d1c31009e004806506da0d8c08085e3091a038402a806501ba040424683fd0012489c07a85710d0a3a3c0138ecd08ca4cea2b8c5e319320152246c0650202178c9a380548203123406e805500ca3dec004800f009237dc6fd8411004e382c18a85d31a86040468c448d81ba015403283fd1ef608540138009062a12346a9902b1ac5123602c8101010a1cf43329287216e4f6474143fd8012) (ReplayFast.packedGroup 6 0x3b0613681e511093af62628a4e9d7316fc1fa4eb5875e0dca758c0130012031a756c9a31336503c4ba4ea98bde166a752c04907e11ede22987b69d273a2c7888e931e553a7e1af835505e93a5e099815895df07cc74b42c1801a0b040a68cda8f7b10bc977449f893e2bba354c2c30d5118763de861c9d173a2c8b5841123093a5e0fb82649d27103c78e4e8b883a10a48af42ab951a0aac4ba4e839f22116273fc5ef0c452f665ec8f9d26611cbe92983ed0e5e16fc17c4e7b8b6616dc17a4e7784ee17549474e6f8b6a0fca734c6c720c139960ea855f0ade077c4ae41138232044c08e8ed89cc3152c22a44a38582128a507c583141d128e1b582c30945397626684cf0d620fc2720c2e91c81396606080249c83494c7204aef85822bba729c5bd04fd1dc62bf87709c830bac26946a98d524b4a71ec39105ed38b60f28e2c9c6b1f6425a4da182ee3682716c1d5151938a61c8926a9c4307540f281df13ed38762dd83ec8f6f16ec3db4e1986be0d5417d4e0f951a0ccc5454e0b90322a32703c1b103563e52701c9cf0d3e274a6ffc06f25451d26020909485cb0b943a44dfb86ce0d6417d4df1858237c26fbc69f103d37c60a4813a9bdb16dc3a84aab80e201cc4bc41e383c607949f842ab85562a124c6c98d15552cce037812695572ccc5558b2099d309e413a90da931b33a44c64de98502443a6f1c58b0afe1aca152c975151a0a945434ddf9eb209448414aab8542264a40cca87053e2a12348c2f70d2217062e08818931b2aac4c64ce985560a9458d4aab853e262a530c55702e207321dbc39b076e4de2271c4e324491aee2bc8a610d761162512caab039e2892654c5ad241a1cfa61ac6a1195130be90687008ff70af46d847f78ff61fda0b6d22d02d91a6e617869b186930be3508c2e81d301a407480928ff733a43fd4dd580160024075477da3ea1df42984dd1870214e47614077844a1d5c03b81b887070e0c98c4dc983c207445734dc58682026a6adc1711ab530be34f8c2e9b730a04865437d86fa1c021c1c38304f936d62f592909b6308c41bf87309b5b14ec9124313857a0cbc1894da98b164c8a6d2d2230c124b6218ac395062932fe1ca83728d371a8c65f44a189421a6a6d0c4a10275367637a82c906e5366600d80c89b1f15542ac8cb884fb0af413e4d8da42a4c7a6c3c5810cd11d7e0a2875e9b0700f40644d73858a0c926b6c38d078509f6362827c9ad318c43844d6786b2341a6b1c1450d460b726afc5e10b35356e1d086c925ba12326abc5b9248534fe2de8d3e9aa70b141b94d4f846a47fc6a5c2651a8f011c2d14d4382ee4fa269fc041042134ee41391f69a6b47dc696d20d26f134a602782669a4b16dc1334767a4121d9a64ec1451939348e01f81569a4315fc35a43038a7e4ac49fa404f809e0c0a68ec5b30d691d7e3af82dc995314fc6544d1984d2099468bc047212d265636289949a131abc0a98d091a09344e1d583fc9a1f0e6c90b43198c120c62685c00902b134265e082f89a0f0a6414a807324d134161c986af0a921c4267eccdb00820bca67cc6b319eb162c2fe4cf187164b32271c50d09c533b62db85b305f1135603684d499d305a40b28b1099c307dc0fa829499b70bcc2e0820e99af4bdc12b4cd38b1218fa668cccb00ee0a4a665c2990526331e2f4934c8c0b1a4430286b28fcb1f942704c998b824f041794c5f904e47122e0c2f30b820bda579c55923b92bc61c391c494f7152c318871093b3474c253439d93b20bd213ec39d23a61e6c13e87a28baf10fc2eb4285874a193c1424a4f8a8e1152523c5eb0d9928de363849709da05c42714a0380d201b4149491b873a4782170c39105c2246a4eec58d0b26197a45ac391040e22d24ecc35f078126563618c5e92f30afc190491b84b60dca180c82723a61232048c03d012109ee180827a91f7177c36640e9801603a2251c4a30a611b461d29378860f177c36885830bf909ee1ce830704f641ea45ac03d04c522be14c82930bd222ae036934c86270594189427d84fa1c5243bc15305f121ae31a8266878f18c41e3484b8ab24ae241ac06900e206ea3efc1f90fbd0d4628a93fc837b070481b81bc84fb0d4413e8310904b070c16091ea90331acc17b48178d660be23eac36706b20db43ea47fb94f605c450147f7949e317c0b38ad68fbf0b0401247c9852a1f2414c40fd8a3a14bc07e845a8fab48047cb83728fa7011c85547c980e64d323e2c5830c091ef640587728e9b0e443a647b780920fd23bec6950b351d5e03682248e9b09943a4c2e106e51d0e29384548e7f184c51b465d8cb619742cd42538712094a39ec03725f9038620a80e08e5b04243ab40878836021a395c54527fd192e20a864a8d2f173483c45ad874a500a080c5ad0201027e04f87488cc700ac9894117822e49ca31cc039213918a602f9334894f1574253448d874212322ebc03b260508ce2f282328b4716dc10845a1a2921b5436e86db228d084e2de8212827f16fc09f4579809e41da2bac38f148d159e92991ed04c5129e1d38716891b15547f6444f8a86159a224cd231a4214c2202c36106aa09921fec71f24750fee14a829901424e221f1c37d23890f8626b8f84862b18ec1e34213808e098410942438892113c298421b8b7205d210cc5bd04be083a09fc04d1f1d)))) (q (q (ReplayFast.packedGroup 6 0xa7404c846b193201a40358a1d16a532662098e01036e32625a9c09906ca0dbc149836b1a7a104c20a8d5906a606dc3a885dd064215f250ec46b06e2082c2bc90c724a60a741b2836f00d201b414982751323119c08489b688d70dc41058579218e494c14e809906ca0dbc034806d052635546fe89911c3e09d473e8109136e17742348e84853b0d941b7806900da0a4c035835d011a4d44078829d1aaa37f470f8e8508d211aa14ec36506de0a4c0788415053a367c6d18d3d1b76119c235c67504ea300a14ec36506de0a4c078836b053a389c6a48df31c5e177c195892c853b03c414e8d451c1a119c33a827918050a76078829d1aca19d413b846518050a76078836506d609d42358eab0bbe119c195829c88d709d42358ab5145e059c5ff4991841601ac1b88dab00da37f40348d55011a0d941b589911c8606dc50e4991865a0c1419089911516035c5a94c9986ba0dac7008df903662f7698882f6943b0dc428d852922b242347c883c514392f661b2836b065615f46cf8dbb1a7a09d42358b388afb2f646a28d4d0afa35aa5eccbd91bea384470684df061209e45ee4bd9925a3934765857d89be3df21a9c36506de0a4c6ae8e271c0a36cc13a83530686072c15243539b6638141b2836b06a6391a105c04106e2025c10583d10b0a1634108835d06d627448d6857d260a1e0e73e87798816398a105c041012e0d741b5820b19fe36d4027420b808202543bc801b012e0dc41ae836b03e627449c981b70f06500464c820a8f07010404b83710a5a0dbc04a877913a206dc9c9930906ba0d9405580e5077a1e0c5ec89791b0a102c6fe8e431c3e36ac74ec305076a2d3a6c2cd1b038e36123bcc04106d614a40f980250ef233fe020809506e20dbc1ae89d10af2494c9a8860319fe397e21584131cf933fe73c84151d2927464e8841f081639e24e8ce5b0826397a3c1c36f06ba082c10885bd04d11de6984939302750dc63c1877906e233fc020806f012e3a748e081b7080e274274ec7830ef20dc467f804100de025c6ff83f706de0d741b2836b03e615e42e1804f218e494c75485e726a2487c6da842b21b6388c9048e0104ee2cfa6dad3110af933fe020806f012e37fc74e8e630af2170c027929324a6054c06192428ef31e0c74e842f1cc63a740f985c31d5238143bc857897af3b2c36a8ec886e307cc3c18ce30b86148c1e9851b0dee14b41b88db519fe3a746778f91085633ac26186d519f51e0e2108bd680bf19cc02f82b68afb4e4c0db82f6843f07b4347830f0afa1e0c10f4bd79d3a108c677806f048a3a742118cef00de010404b83d30dee14b437a83710a460d9428d836b03e63aa46da859b1d66179c20f8e95261206dc6d983251c8e0c245eb4e9d83e616dc6af4e519d3a39443708e449d531bdc37a83d31d51436e33e90daa4d31bd49d752578dea495a523c6f5148d497e2158ceaa4af17ac36552558daa0172042c5f927560212927c5e71cf9493620b8e7ca487362c0e38d26a47b19bc15b47798482431c02c8e270bce3aac3bc8d2704c23a9c91dc66f02360ada3bcd0c70bce3aac12080591c4e04343bc522d8dea1b2a913c6c31dad31262ae8c488bb71b0c99485da9abf1bdc37a83d31abd3a7637386e31d39485626186b2a41339e472f8e9b0bce431a214c41d0852396a8f5ce750822340a480c6c3120147861ae83650de647761de8726a3b7476c6758e790822397a8edd1db19c6106c72d51db881a109c67348fb8dea23ea8e0c42b0842397a846ce450832390a769c4c70d6539568468e550dc63b4a846c6dd2119372628181e293a339c44c2c6dd1c7d078e0f18dc9130a074c4e84e219c42295e52b81cf03ba2b9a84ece570dba3b5a750d09d1d4146b620a84211cb53a867508e44a2b3456420784191cbd456673c84251cb52f5e7138e0506de0d9414a8eab04ee2f5a5edc46917b52f5e7138e4706ba0d941de83b517ad45262b492dea28f179c33450db8ce238ba865c57f0d95431e37b86f503e60f442e1859aa13b1b9c36d8e54a11b1b547284ea18dba3a82841ce7d1cc610446774fc5871e3f1283dc06700c941e612592809ea3017c13a80649a73092c7a849ed9a720ae24f0c15917e2057a4efc9e113da186c4ef49e18c2e18544f047b38a8e1ecc26940658b9e019283bc6350d1108162d782049a2f0bac68b507380d600fc92f47798cea0ada159c06704ee42dc3bc82b2a07301a4049408580b202122edc5db259140de41c8829117901e675880789c7338e453550358f760f9a815c5470995081610283e6a03b01b41144d0b802a342a1cec38b07392cbe30b8b2e9fdb0fe480e4fe5871e1c2a7e2c7210e193e7e15f833f27513e5e1c68fe89f2b0e3c38f83c69f1f178440943b7866e0eda7c2d31f0d4a476a0e6c3a70399363e36184e6946f155c51b472d80c21cb2043c02d010d29861cf8a609097153c6c74101874a212a01bc0370201128616484a099c30db4013860f06b609a2258c55d09610fee67083fa8faf15543eb47ab87421eaa7bec16320691d6e1cd875a9eb30e845eb4d9d8386367279fc1d503be214a76cc1d503be27ba73fc3d303ea39fa766cf1108423caa6f4c2f527160bca674cce91f3e3f0c13b8fa299d333a46f490c69d83157c7604ec786aa0c92568c48d15a13b0e0098009019d) (ReplayFast.packedGroup 6 0x754056855f0b261634334826d14ba228c44a887d1b1a3742440cc2f1fdd06664ee86810c1e24dc0cc81d5114506662af88bd03aa3b040cc882701360d048e99419110121be44f81cf10dd246648c81d3113d23e647c893b237e1b648a7493b8daa1b8c8ae48f9a2b6473c36e91bc91cb217c47c48d991b2256c4728617127536560ea88749a030ffc367429b822e0a6a427c843108a163401180190b2e1b2c427817d0d86059c6df906f1b82423439249018d8a240260ec20b04c9256692392208457493411593d08537307414d42ef85de420a475c20b06de0d7413248e791ce184c4754953922a444c48543d787a20f5c4a5c54709a524e629c86a323e51c2e1ca86330e1524de2a5893884a708c4151825292631c7c3f74929867a3f9a47ac30f228123c61c982f691c31b0c432d20b094d217e34f88f090af23d442b85410331215e47a858d07a6008c00c80110b2e0564494901110ae05f47f0885b071a0f0c36583a9204e137c480886902ca226242dc85b110a077442948579252008c0088159003e219449888e110ae1a7c438854b1296217a470c1df11c2152c34f895891c32384008801f126e252e06780b71e8d24c61e890050b2616142a285430c8a407c21f869f127521961e890050b26161443281df129615142a18645126210fc80f49299252050c0cc85450d3e21c2494c865039e225247ad27d11ea15ac0cc48f587a223d48fa8e7307a63a3c4a9892907a239cc1ad836907ae0bdc6ca84d3068612cc48881d31129254e47a91f506b61c341e88e7307ae254c6ca84d30966253c478c6a111e1254e1e88e7307a63a3c494c1b31a021046208823691eb0dac1ae820b24fa24a494188f5041637bc1e88e7507ae365c269895291eb082c6f781b51cae0b5c47a528385f606d417a49578d86255a93fc6cb244d24a62c6859724fe1b2c9138928a4ff0f4c74883d10032004404b91ea91eb16342cb86cb244e23d2612d1d3240d24e61ea83d11849216e0e981cf10b5238e0e8889091b3236449c861b11c52366309861511b149f67458236a4ef0af46ad4fc59f8a43fa93ac6f30e4d49ce8898914a4d7440c84082511ead49361d592a4a4773d8c0e39000a0f349ac8794e8ba49a41e4745923aa4d70ed4897524d883e41e2921d101084a43ca91dc3d307a2104c215916083e3119430385d303e1243648683db1221066679f8198a413482487f50798b1a16141e99079247618048c2523b87a641e41e8842122bd4826885840f21e941e62c685850c020f4483c515984923dba83cc415081645aa745c58d0b0a1802218ce8b083610c421391608c3b169c01d824b0c3a41e28a4c40d08323c4a889c3f9121d081601d820491f3253c35188f892a712cc16d88f0926b24d44a9861312ad431e2128f1e8c57150c31550b78d8601720f8c06704ee4e3485b41ef83de07c439850b1a3a60402846c5650ac647d2822c38b078540ee34f89309ad711946b543e789660f9a7e2d11309be41120b6c0390b5e05b41f3461f8afe162432045778c5215dc30f4ec9968e050c504492380da4e8a10ec665250e248c10e4ea98a2638820b7c05b005a05ba746c5a50bf139960e981dd13dd392e3438267177d390627984fb161138b62fb8a9a9b9313349f584ce9b6b16a483c4daba2761b7c8ca4da7a4a6030c2bc4d9f9b3e369c215905503963ee26d3d05303963eda6cfc413082a1fd26c2c5410ad1226e71688d484db09b444d4d6b88164cac2eb4b73972e17dc5b94d6580764efa6acc5451f89353672b86e71d6d352674c86e71c95351670f8e3709ae388a69ec5230a36452269bd09d1d6d34ce3918506810b173c08d867d010933fe98b8e088417082c11b4c99876a2d725eece4306ca0dac2ef85e31d1a1de46fe406580b20192086c10d00b24afa5edc6f706de0d9432f80f10bd20a4a048c11f01212e0669986d51a6d250e4a186751c550186030846728192dae340826896a71b0c5c04a1d887e2daa4b7c497216240ea469cccb0ead014637a85ed00a11de619192828daf012c93f45c39d6e1b5476a43719d7e3a6436b805c86a709dc59a420b84160d4c92983710adf105c2058ce286e3082c1a9925306e2339c2118e5a86a70d4c105837106de0d741b2856f0af2431c12085e30bba180c9a88635052a03bc3bc85c31bf91de61b78365052a105c67b8cdd19b2333413b89908b87339c7428e1f1d0215f602c923a8adf14b428d845717821152235c46b19ce10b473c446b882e104c675435386a6082c1b88429a49a33ba1a9c37104164a9a177c42919ce103c671429d8ade3994469896e84170dc4020820b0b46013c14e91ad1cf90a76105804f0082168c1b891ad0ef1082e105806906e201ac03680190dee0dbc37a836506d607cc149846b235a0a746aa8dfd1b56387c73e82750b6e1d442cd832b1d1a17741878bdb1d090a761058353011a0dc423591ad13a201ac036806900321bdc37a851b0a5207cc3bc82ef0b6e166c14e85051c8215fc8d6836506de0a4c1b583210816398c6d38e1b0ea217742be435386e211ac8d689d106ca082c034806d00d61bd41ae86f306d602641a981b7036616dc1de82f71b921aca235c20b06e20d741b58579218e494c7c8829d0132054c23585c30826388c0db8bdc8b87082c03683d906e215e42e190c724a6)) (q (ReplayFast.packedGroup 6 0xb5c68e8ed48ca317ec1df820b06ba1bd4379836b0ca219fe2d9887d1a39194647d8ed71cae1b6476a463d96820ccc5a145fb9cae0efc26885fa8c574ba426382f289a3082c6f786f3059a0b5c16a8ed509a2365a2fdceb7077e34dc2038e910b9a082c6f785a51c761bcc2fd93111cea00ec20782030eea49443dd88011aca4a2c2fc8837094a10f433581231d8917ee75b8e570dc63b521dfc3bf1c264c5c7518e91046e00440fa86f70dea10642068eb71cea178c2da859a877f3a8c72b83bf1b8617ec7488413104517ee1b2836b042a0c845238dc3042a3a8c72b8ed709b63df21dfcea31cae0efc91f85fa877f395c71d8ea3042a0d741b283bf06de3a4431585ad1d9e0a5413b8413076a2f8a315cea31cae17ee36f8ed68b5b1794916459786ca0dac35e87788b270d9c1ac82f284bb092412e44f9802202f472c43398672282c19b8a0886730ce419d8b4289e3050476444ef93de074c50544eb89d613bc5c584f1171113be27c84ef172113ae5098a1709d628522c6c0110b7a05d203ec01100fa003a2c2c00d25fd0f5e1eb8443087e3d821ebcf6f088245b21eac1d503be27c21e9c33f20590e76361875a80230e741e98011046e246423c8adc873b0f4c1ce81d311310e766ca88cb0b1a165c36583d307361b0c9bc883910522b7493e839d0a060f4c1eb871d11290f4e1ce801112163a2c27483d31196140c48a89110aaa1b0c24b8885094e20ec917895309c10f4e008890b08ee243a1e8c69f0a6e1f5a1cec85b002300446ca88ca84db153c2d6422d9f4e36e489341998756487a076c64d0f61007e1c5889f250500661058dd91ba612ac6f340118332164c2c283d324fa03b439187210aca158c008863f0c56236402a91f51d023aec23289428023007c1c6927d01da158c2b28723045a183c01391f523c249f400c80110ec616342c283d307a217ec1778236845b222c31580b1004647d200fc38d24fa03b42b185650e421c8c2c985851116030c31e8023211a0d8c00f83bc80470dbc60e401f81da0ee439187210b26161493e85650ac6222c061863d03320f4c1e8801f11d6487c846936d013e08da00fd27d01da006400f856301e6049c0db83b90e461c842c985850aca222c061863d071a163401180110b2e1b2c0be886f045a240419e93cb04224984195422d8b1a165c3658019003e066407985930b0a18f402e893511ce08b41ce86511d9647d2116c94507aa2242076d27d0046006400f80ed045a0e3464f83c301e6026c1d48127036e05ec438422d845a15142a085850b2e1acc0cc83d30a86164c00883d1003e1914067868911b2466c7ba91c322fe471c232844120762512076c22d0a86007c00880c90a8a15042c285970d66066428a859301da1914136868910e903b62c680190b2e007c1c68c9f078603b41d48f410d9a213442486c507ad09b60cc85930b0a191434488d910ae471a116c67f1202008c1368019030a16342cb86cb262a08b233fc26d1ab2163400c8011188a08dc98280970cfd20ce20a842f1e1d200e1d48bf68ec706dc049426d84da2514448894107ab49f4a07893d039e140c431426d84da16342cb83d50d9611c448083d688e30d049f243d783320f4c8e68465233d0f56401819904da49f427485930b1a1614011801900220f542cb83d1003e03cc64f90330d12026c32283750716183c196845702ae0f5c35a86cb015a11c4421853903921d8c419884511ca408a422c8bd12ad11c61c5927d09d211c4421c94f1292217ca1c48039006006400888c09007200c42981d11085200e0e781db10890e760cc83d3100509b6136839d0b26161401180190022007c0be884f0c7a21c406788d91eea071c80f48718b1a165c365838d193e0f0c1d48870909f21bc93e85930b0a0f541e8862b08ae18fc061884f08fe238a136d27d0b1a16142cb85030d961acc2fd826d046d228e061845690eb16342cb86cb0b26161431f862b11b201746e28900873b49f42c9858d0b0a008c0088597114618fc1ce85030d9627841d488c4873b164c2c288a30c7e21d42c680230022165c0ab86cb041e0e7419e88c59202017431588d8914749f400c8011003e327c451809b01e606d4460c097024d228e93e858d0b0a00649be85fb0cfe08da43ad27d0b0a165c7694871920208b600c858d045a007c079819907a647348cf906f1faa24b4872467f87a22562240d20d24d909b61e8887083330664465927d13ba16342c2859707a209b431589370d0219fc24085030d661b2c11b887192b221a60db88f88903216c24089dd04da0664465862b0d020f4404d867f24fa06dc4ac823689030664465826d13ba24dc31586810b1a164c33490330716008c008815707ae231446088d1281e21d21ebc5850b2e1ad41eb4471828621a4438940f10a509b613689dd0332232c23887230b2616342c28669193e1914300868c84db27740cc88cb08e21c8c2c9858d071e09b2238c4810332232c93e858d07a6165c1e8885b0a062454365847112161b0c9399166912b0dec0e98895238a228a445c019001e47d41ae836f0416098a240c23715ba11bc0e9888a84570e341154471921a242a0ccc19908e224bc240892488e311c423b8920913f0d7c901487d9da60bca2afc38b125109b68198668833327741ea83d1126e066452784591e7e) (q (ReplayFast.packedGroup 6 0x80c25280fa81ef172c2e7805d00a23822057c0111d4e082c37b86f50b8a3afc05785c70b9e166c0fa8e08815f082c6f085af0076501c400923324a235943518202810f004401b820b0dee0dbc37a835d01ee07d42f180510b36180c05793050b3a16d43418265010e07ac11b80730a3614b422a821f1cce0d4c97081ed0886346a1a9c56f044f4c5c72d421f8a3614b422a840b0846087c679926f1d01087e039843f03da4c5c67341ed8416146c29493a325c2134c0f6824b03e3093c68641ed84160dac1ae82fb0de62f0c5e3929f175107ae1058dcb1c5e38ac70d8e331c6e07ac01d8607087e0f242e8868f0fda1eec2eb83e7084635f44918cdc810f004401b80f70bc602bc301851b0a5a1bd437b81f50b3616d422a8683262e07b47178e1f010e38ac70d8465087e324a0f6c01101ee178c01b860306de1a0c1b28299044e201c036931704160d7405782650dea1bdc0fa859b0b6a07b4093898d1fd234ca0f6c9d1046d03de01b86f706de0d9407b81ed0bc20604341927a80330dbc1b2829504160d7413281f1043e006420f842319d50066591801904960d4c70440198a52146c265820b1b8e006413b8bf2843f082c1b7835d04ca33dc74d83bf085a2c8a0f6d25706d60d948f8832b0bc2082c1b7835d259e02bc98286010f9209942ce81ed03fa37946e38de11bd6366c6e98de704ee175430380630792087a0fec51b0a5a11541b58365065607f47088e091bf2092c21f86c5176107f626881fd00c60c3c02e8ecb023a092c91e41fd9b7607f46db44d196622c7c13b83be83db146c296845506d60d94195820b0de637cc7158dcb1c5e38dc70d8da31c6607b42ea8607087e00ec1e4830f0d1e314c3f6869f206907c61058df91cce338c6e98e6b049615f207bc03704160dbc1ae8365042a080426886030cd61a0c342829504ca07c42d685c30bb617ec6fc8e6b01ee09dc59c45fb8c2217ec704840b08ca092c5de4611877e102c59145fb84ee102c59a45db9be638ac7178d6b1c35170e0db820b06ba0d941b5933d26220f9417d832b068d16b6105836f06ba09941b2829507961bcc6e58de51b8e37846f585d308ca07b413b86071742301432c86bf0c321fe20f8c20b06de0d741328365052a07c420b8b3516da2c8c32b83bf1c5d07c666c8cdd19ee07c467944d1806e085420e820088bb117432b864d181911765ff864f19751076105836f06ba0d9430186830d0a0a541328427083a38047088e0d0826119426b8c96884f388c6a28e2f0826119464b441d84360efc13b8b3516720fe459d43bf841637941258eba84372c9c59183f9165108066fe820b1bae0dbc1ae83650c06387c3418685052a3a141328e8103fb09dc1258b1a81ef119473540878816386a01bc1fd1d6e085407b8e9103fa3adc100821b1dae00dc1b2836b0d8a2d5419585e301160efa01bc20103fa3adc07b8e91010e4cdc70986c526721dec928803708263a8a01bc20101ee3a4404381af006e0efe2058e74806f021c10580371bdd086e0fe8eb7042a489a01bd38f27723b5401b8d96842b1bd43b1420196e208047099269244d08060fe8eb716e2080476785dd0dea49fa100c649042a0dbc1b28e3b052a0d4a0fec1fd1d460efc04380511c2603dc748821b1d9e07f47518419041637bc2d28200843707f475185ad077d07f607b8e91082a021c0fe80511c26082c6f785a501ee3a4491685e51d9e080622e8e3a83fb03dc74881fd1a06107476b821b1c26080417f85da840303dc748841d041637bc01685cd0b4a109c2ed86c709a20804944928089a309042f985c3083a082c6f7802d0b9a16941e581eb0de61b1c36082010f821f1c928934f100a080c3088e8d059a3b143358d56884f1bcc3628c4a843703dc7488e3b002210742e6820b1bde17cc37a84271d1a170c33986791d9e086c7624427883a082c6f7805b005a201498593ac83fb3b5c11b80f71d2217cc20784271ce903de0fe80f7259e3ada07bc1fd01ee3a8c92b8ed70be608dc2178d03084f4c442e141fd846e39d40fe84211d6d044613b811104b907f673a81fd0846340a0fec5e11cea03dc751820b1bde0d7428d836b0a5201bc9c993051b2e0bec76a84d31c9103de92b8ed706ca0dac07b8e7503fa370c26d93171c260cac1878c47084a109c75b88151a0507f692b8ed70db647c475b40f7a4ae03dc2f081fc877f1b6c76b41fd83fa3b5a07bd2571dae03dc0fec6db1d6d03de37b86f50b6a03dc2044087810e395c0fe88fb1dae1b6436f8ed50cfe3a8a0fece5704161bd41ae86f306d63adc6a686e3213a3a8c76a86cd0c0a15fc3154087810e07f498b8e9083fb004404381f503fa395c1058def0dee0dbc37a835d06d60efc75b85e30b3616cc2da85b11cf63b548f58ec51c76099416b824b174d0efe04386f506ca0dac1df93af06490efe043831f2139021e17f8e57041637bc0fe8d03005a0d941b58e1306460c8491f8e9126721dec3c0925126164dcc0438ed51d46134410189870b4a3ada0fece5706de0d941b58e3b077e01a4036806b1ade0a4c7098dc3064209d40fe43bf9cae0efc2fd875b0ca2082c1ae851b0de60dac294867f1daa0bd43bc936927262d34269929a8ef31bd41b2836b06461d8e2ef86ca8cff082c37a835d0de60dac33f475b841637bc37a86f3059a) (ReplayFast.packedGroup 6 0x1a4149806f00d6010c011820b0dee0d741b5932f00a219a42bf85e507e60cac26282fb068d0216043803b0002021407440e1882a3552028c36f06ca1bcc34382950e4e0ec40c880e121b6047c02841919d4e39f4755824b0cf60aca0b7ce05082a37f2098c24b1cbe3a62074c0430a5a146c1b5852913ca4e8c04b8095027606dc074845b09f2047c6cf887281d3146c2949436810b00ac021802306de0d9404b81b701d24c5c086808505264d64070410d88563802074c51b0a4615a47538e950496158459540e18d0e436c0708ba318060efc12584691ac1038629685230a3614a413a944a810b0dbc1b281810d0e0a5404290db00a1021608f92e280a314b428d845b00be2f145d182771d76110c697402b841614b4291851b0a5237742569423046e10ac6ec8029a4ae4c446f586d51bcd000601d8023010e00dc1058029000201440158ddd19aa10bc591402b80563a9c6778e7d023616a420b816e80a3000401186f70de616ec8f6863f0d0200ac6778d271cfa0644755402ba54e2c8a000c02304161bdc37980010b7647b431f866b0d0200ac66a8dd71a1a06446f2402b8492349c6648d1f02361b4a000c20b0126046c0008de11d4e34c474040018022024c08d805f0092082c125867b1bba375c217859f0d2e173402d87c30ffe2014325874f00564c2c1df84671aea00046a080a100a2371c45b821d048e366a028c6f70bd20a4433440298076021c01b820b0052014404980851bba092c7534093841633541258cf2810b00dc043803b00520144105842f012637842d2802d010a33fa049c42f0cfa082c2cf824b262e371c5ba8f510d0e06046a0405180a2008c014867d012606043438b2c81270144011802901264c5c666836f06ca0a4c1588cd8812719f4217811b177e26a43438181024d0146028802904161bdc6ee8ea719de19ec2d4811b005a4a043b9880b0f220ad41378093087a4d948a38eaa81270124011809302623572049c2750125014601480230a5a146c22d805f00a23a9c6778d270cf6110c08d8bc5135638c434340518052017c28d852d08b6008c105805119e633242218b2480a319f4217811b00a1017e105805f03e2378202fc24b049234aa028ce4b1c6226a2014c0230dee1bd437985bb23da18fc322866b0d0239fc028836f06ca0a54014820b19b2371c70687bd1a2100a610585cf00be038466a8de51a1a10bc13b8029021903862d2824903da332202fcb23163610bc13b8cf680a3082c6ee8cef1a4e3aac702811b04925142011c20b06de0d7413191ed004500ee043820b00be377473185af00a2090401d8cef0846046c135816f00b239f4049d3171c0900ee1b7835d0416098c1208ddd0b5e00ec0f58e0525021dbc3ba86650f76038473e8093036e06c474a8d8b083e18e2070d28708164f648148d5c812700f40378093023e357431485d924ae3aca028c08700be398c1058ddd00a200dc296851b0de608dc2058423083e39f46778e95036e03840ff820301d2047c6938457049211045cf42039d56357423482790ae228ba0ffc6811b4903861b7836504060a64a0a868101c207fa101c36f06ca060414a85ef24dd07fe105836f0a5a0d7428d86f308ae5102070c0e117b6004401e836b0a52047c0508e07012503860348bda80bf00dc028805f015f108411b405f8cfa082c6e985a500be09041248d1b015e37e40708ce303db10bc07dc02d010903866fc820b1ba6169401e80e11ea2354408f92ea81c34f1c8d640af8416374c02f82491a3602bc671803d00da025c0db91c1046d02be1058dd30cfa046c369822680bf082c6e985a50cfa017c671842f023600b404286d3044e37e202fc36f06ba082c05782631ba6169433e803d01f639ac0f58df901c2396c037809501ea047c02f8d5083d7004401e836b0a5207d4491806d183e279409d940081f700441b7835d0416098c01e85290d0203c407d85e90d6e248c0368c1f0176276a07dcdf90416374c2d2836f06ca09bc14981811cb646b483d40af8cfa02bc6718b23235a047407d8681165903ee98b8e6b0416374c1b783651bf20a5413b805f134a09746a8811f1a3502be1058dd3085e00b45df87f10d02494473588010b923a32028c087006e082c1b7835d04ca01446e98e6704962c8c057857f1cc610bc8d6832919c502be731820b1ba6399c12585a90cfa1bd437980fb085e46b40578ce31cda01bc35a811d059a07fc3b9879105720ec484d872681f7082c6e98e6704960dbc1ae8265164502be8d692570daa39c2028c51b0a5a1154043820b015e01442e280fb002207ac33c820b0dee1bd421f8421192a03dc48e86871bce166c2f286d51bd507ae008820b06de0d7413286f70dea3774125843f0cf62eec5e288d708161a1c927859a81f7004428d852d08aa082c1b7835d04ca1bdc37a85c70b3603ec6ee824b087e235a07dc421087e2472028c087015e146c296845504160dbc1ae826503d603ec2e585cf084210fc5dd824b1bd601446e341eb8d3a082c1b7835d04ca021c1968ddd049610fc33d8bbb178a107c34386f10c92206c8e98fef154903ee21086790b4e03dc21f820b0de617e485e8801007248cc6ba83df05da129432340f78cf2169c01d824b092102be10586f31bc23a9c33e803b0b5e108405780f7280e200491992511aca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ee00887d481ef00441fd40e9802205d2070c0110c4902e6008865c81270044922408980221882042c0110c45020600886a680c30044a00403b80224b4201bc01102c100ae008859a804b00440124029882a4fec030401980323f0c2339188803311942348fb68007012c4bb4001800200640148003046e00ac231802b06ca0dac1908a47006e00ec04084211ce10206210803b130900de015836506d60c845238e5480570dac95385f300564c441b283e506421b3c72a4003846e000c0008019005200dc2f993170056010c036836506d6025c03681ad00b100de00c9317254d000e00c931700064a9c00193170032000410586f316ee00dc01491e10cd60d741b283bd25be2d6c0408a0d0676373c7218cdf03ce1b4a040c39b0a062dbc5b88d2d07c5000e01b80010052006411b85f3262e00ac021806d23c20d741b283bd25be000c14886870fba140c04b4003a62e17cc015836506d6000c1f29269064901ee29b8f8480b7010c1f740599f3a0c941124033a162209a014c0290032000437a93af1d4100a600c802900660064000820b00521bcc01b835d06ca0dac7508e5100b601648ee405fa41a129a02dd38b05e64b9a02cc66b041601643738ceb1c46376470085a501f50166750820b1c8a373c70b8cdf1bea38fc2d280650b9e016403d80f704de39341198d488053000400c823700be41cc1b2835d077a016c0148089076a1b9c711402984160dac1ae82f306ca146c3798529169e2d0c19180290109016e1ae820b06d600041798365077a0064040805b16850206199808880bf0d941ae83bd06d60c8402f8081011310ac7224081821a0c142158dae80bf148c28d8b4f151607642b48b5680b7021437a851b0de614a435a86470b7e1332014c64725ce1332011c503138900660118001006e082c1b7852d0dea0d7428d86f300be03a468e801923c21a14132805b00520204042933d08aa022404984231c7e0b5c73640938de62ddc59186a104963afa044c20b1ba637842118a1c8103082c1b7835d04ca2d1458e8423082e02041258dd3259e375a040ce67259e3a0202dc0b919ba2d1421184171c364b3c70f40298416337c66a8093010233ea00cc037000214a437986f501d2347428d80e10b6a132c2d886030d0600647118e330172386c66e84ab085a308200cc029262e0062014c20b06de0d7413286f523b600a49d7808900b6390c73c8dd71cb609c4744405b84160dc40888dcf19aa37646f38dd300b6069a088c24b164500a610580190052372a070c0110dee1bd407040e98022082c37b86f506ba0dac17a8e7b0cfe03860708d5f0b36178c2ef846b083a2f72070c58f0c01017e0118001006e082c1ae836506d60ef402f82f50cfe34f202fc0370002008c074836506ba0ef4105836f022203840d692750d0a0994984803d00be2e940ee8a1a822300dc000836506ba0ef469e83650de600dc00080e906ba0ef439481110b6a010c1f993690a0649d43418815042a0dbc1b282950ef2025c100806917b218f470b4111806e0d94000835d077a49d440a81150bbe178c0884115806e00041b2835d077a49d440a86f506d62cdc47d88ab02230dbc1b28683052a1a14105835d04ca19ac10085ad03fa00a2074c6f50de60b3468e8085007e03840d9857b27260212070c36506ba0ef469e40b98416385c6e582d71c6502262138e1e810b082c0428dcf1bce0b646ba4085a5420b5c16d8d8080bf082c02f8dcb1a2a094471540298bb6387a011c0010046398c01482368047082c723835d06d602146f48022810b082c6ee82d705aa3abc9c58d8a805300a41ec802a805300a41058ddd1c8e389c1ae836506d6022404282d51b1641cc6d99317077a38141908e9c811301bc1058e471c4e0d741b2836b05e600fc83980971b66480c98b8e0512f23a72042c6f506ca0dac98b80b91c0a391c1b2836b1d660c8c2ff402984163774723835d06d633bc01680e905ea3abc16b9373168a1dbc332802900464c5c17740239c4e082c6ee8023163a092c1248084805333bc7238e0500b2022475980e1005103a66778e47022203a498b8e0501c2165c75941119c8e389c1ae836502220ef4859411199de39f4177841b00763a52074c42d08463a5401d8e6281c31bd41b2836b017348fc2f583210d99021e56c861515b5021669391ed1d4d01461ea8a24800701b41b7836511a500060438001000500ee37a86f30b7e4852001ce27046e000c217842b084233747118e1b24ae4c449544033885e497a015d1ad0f0500a695384288007389c20a8e1e8003021c01b86f70dea148c1b2851b0de614a401d80230002010c01585bb23da1f749cd863f087a19ac3408237000601b44918097036e15a426786b524064b7a001c52d0a46146c29480031a4e0144215844924ae4c445c04003841614b4291851b0a5202140018ddd085610546ec80292845000e019824901c2381408a8277056e0ad400180b90f1d0386088810d098a071c6bc40859d5610ac20a8e9b1d0a495c9888bd680a3349c20a8d1e805708dc01b808700760004015802306de0d94042806d00de01a40b7829300a2038413a80e90496264474040e99742269406b8a9e81c303846ae4051805601bc036816f06de0d940348293004601440988b1b043609d46aa4051811a00ac1b7806d06ca) (ReplayFast.packedGroup 6 0xf2c48484f308d507fe260851b03fe14a444183cb09822424279846083ff146c27783cb0ae213cc21481ff08c222220ffc51b0a9607fc2b745718a36152c277891f03fe24aa2a5c555079e0f3429f854a83ff146c3618555079e0f2c3908d591f2a158434e8571188a08dc27984e10fce1f343d0881b0af6253444e89050fde07fc47b457b8bee1ba22b8c57109e613dc42e45718d8615541e783cb09c248bc41d8571240e11844474571913a073c436456f8a360f2c49588a109e61184214451b928e225c2608913124e146c49f84790a1a2542277c53d09de15861e783cd0aaa152e21487a509e620e43cf88868a531304484891309e610a228dc503039e219a214c3cf07960f342aa8428862b1c8418a450d8e4615b225ec4fb0979130611b839b0982074c44b450b8092199a27cc813080615fc00483f0898313cc26044ef924e11bc49f44c1879e0f2c26044d18d861f949bc44c18d864de42aa87e4894b1e9425243c98a7e0f241e7869f096912f629f83c9079e46cc34f929889731c8c6b644ab839611b2252c83926f1128e3d48c5e88c3118422444918aae0f3c1e583cd08531e94214446b8d861384230d22f10761e7a214c7e10851096612c821c88ab08d41ab82c504ca47fc0238024889f0afc47844498a1a142c214c6c309c1109e2a28710883b01146cc81588837030c1a841e78b72182c0154017802e079a189c0170625064600b819082c3005c0b04037802e00da200c01709f1004600b801087f7005c3be40e1802e038205cc0170171024e00b80928113005c0444085802e0212040c0170101018600b806087cf005c3fe402b802e00aa012c017004907660ec820e87c7018c9a043df9396074c4bf43d58a9635a20d3c3a523bd068625e8504833f186c02e40298a06361200bc19f10e6005c0e88846802f21cc0d080170052233c1c681a70e821c8c42a856d0a0622fca0788c2850b036c1188284877f0f8c1dbc82723a6507a1cfd1210f3d0dc634586090d19081e103810c82471c14091436b80860d960db87ac86bb16cc2d8870886a70d04367433585d6425a199c0410f590c4e05d80610126350a177c04f08b10bb60d984c10d950b9609e81c885c313bc0e78e651519079e1d6823505260884379839503ce01840e18d5283cf0e5437983ad046a338492e81e685bb15546c741d98416076210fc71d043d000e105800285af051449c42b980720f9a15bc41b229107362ae81cc81f70d8407d4111889a044213dc28104f50ace1b484a285630e2464e427184160b8212fc3a515e5087610582e483f30e7c18940fb86de03ea0bdc3a907f900a60bd8395005107de061886a806700cc8fb41f584be3f4c13a90e283e71bcc65f41a78b2a161c0fb81f304c61004577417b82f6067e45981d310e505ee0bd8721034105ee1c783c3119a4c542ca858f0cc20ea42cc88a91162193c3669198805318cc577402188ce00a200ecd850a823dca00bc599033e0ea42c786cd043a00741d5839903ea005c01081a7068605ec0fc88730aba22a442a86c502ca410413a8277286107e643988550d8a059482541a78b32067c1d4858f0d9a087400e835503f207cc17a82f30562163c2c381f50d8a43c40d38335209621540d49267013617f438f827110e50ac60f9819f06aa00740fc82f305ea0eac43988a9114a0a8c466942b04e3161c2cc86b302a61f4210ec19f075222c200ec19f075222c400e819f075622a443988a5115a15741c3821c803b00744394233865e1e8c3ca8232803b067c1d5801d115108ce0a082dc803b08cc0cf83ab07520e6413885990b1e1b342ca8017003a19a407982b111fa23fc32b80db0d863f42158c2bd1b62236c13588dc84e323b447788f304d7195c06d89c0846715740cf83a9073220e411988ed0d8a1c6c32b88ee8467067c1d48399046609ac13881cf10b109c63ce88390aba1b1438d83130cae2182135c19f075209ac41c855d033e0e647cd426b8b0e16644838d590e42298c35c42338aba075446f82331205097e324822d04f209dc7d0425b86fe1eaa123c4bb08a108ce1bf821d84621eaa0cfc001033e07dc0fc838f06e6009c30785750341086e7ae81c71fe1067e0cf821b04660e2c10e85870b3207cc35a88a52256092c86242338786086e0cf8873119e22940ea8615118e1c8c46641a1918e0754439419f804e48041c581a10776067a0d0c38b06ea0684456821b01360d0446788b10a7e1c0c41391d31fd622ea0d0c74110a9067e0cf809b0b2a161c0fa81f70b3222b446786b50d42433c87791510c7e1a0414a915504ee22a20cfc58f03ea16640fc88ad066222c43658322832f08cc0cb819f03423b7a119c2331e1606547724233833a064c7fb42278a864e9a112c225082e108c7fe42259dc6102c770421f8a8a113c31893fc843b22b410dc6a1119d08561aa83208407277c4d589b10c2626ca100d1491e1d03260098009019107fe0b883310d8e0e7c8f341fd857e0cfc17b41f189f60f6c29a84b883db0ddc1db41eb88c211943d288390e25079e11a9241052647fc2c6826283b3096c12f8372834f0c2418290c8832302840228010806f179491a8609006d05d603a840282df150c2b5416182ee05e427c413180921edc1fa81158b7e1c42088c60b014b029421d40118022091a086c0110fbd)) (q (ReplayFast.packedGroup 6 0x25ac4b183a7092b10d432b84948ac3158497989688ac31b6c2b087430a6618a423ac475142118a636193bd104e30944b5461792e6074450345618ac218464b481d113f518364ff81d112d9158626e87210c82327c07888030ac1137696d897089a7257c0e889ee80971b340258a170e46026c196856d09d2134c26e8a6913f629b436185a58f3e20e441d88290e6a1bbc2f98ca10d19137650b86cd00961c8c26e84b9075216944fe846f13f11696367817f046e1cf4361906f08de05c452544dd846e137423789fc89bb285c02586cd0e46134c11b83a70b4a40cc1c5873d0e262862269cbf707521c8c04d856d0a0a24c41a344958a6a1b0c834446d89ba11b219ec2d7274a3ce2142c5450e4215aa025c6cd142e012c14242598aaa1564538404b8c2209645358a7d140a2a0c53a8555074e14ec21a8389281e4de41cf8a7910721a7435085410eba20a43d28a43117a1254307804b09a50966308838d0c1a0eac9e882350c2e29a44fd8a6714da19341c4853f11020e7c30786a12456099451c8259067a05fc36788b91491185e30b8a0713fa28049de86c3184a209a30bc7430712184c29d873f1102209c32691d30e8118363068a6913f6299c5168a6d04d60e2429f8a49073e144c3508a388c1b183450389fd13e60e242ac8ca88c1b176c2ae8fef107220a430684730c51184634b872117ee03c41d4856114fa281453a8a3304d629422b0c6cf0bb647343618706850b1b3450b856114d6287c4fd8a6723b220e441e88290f120a14516869723de29b22b0c6410ac229f450286111505158635f86170e9a288c53f8561070e1d3e29d88808e9b18443a1c47314ed190634b85751ab21c8430f85b90c82164436580f10e8629f45028e3914ea28cc361865701b63ddc7e88ec3014203ca3a1c5db239a1b0c2398a708e8327f43cf8a708c230e9c3cf84811072184451347139a5a1c4a25bc497096d128e24b84a28d9b1b34505448189024de2025c391027a05340e480ad0252271c02544d389a6494c71447138a7649b49128a1a8d9b1c4c366473d88de29c2389ca1108de2832385c061212204a2384c1d314011c1e3628a4c8d8315743604703860249b236dc97108ea29d2369c64f11011b360e989fa8d8f14d425246c18cae036c0d346bf88e627f2185c30b039916962d286bf0d1217746c386008d7f1dc40cd46b98a82133a35bc06104cd19fe33f88128113022491a44a5892e1292353c2bf05f51a5e39093148d1f10249d98b328cff05d433941f3846a0eb40f942019d2610c410046738bce4c5c14b40b5816a02dc4b045db8c9e176a115c22b108119860b4816715a5197611d80248ca305a40b3897a8c9716243e4463d8b7616fc7f24639955a186c58c463384460d1a2ffc0e501ce0092105c20b0bfd18ae0928127007a033a0efc1df03aa27ca314ca7514ee0e2465445a58b4a1a32313c3a50ff516963b885a48c2f184c30b8a288c4b184c30b8aae8c47284c0a28a088c430e944f945cf8c9a2ad2026c04d0b9d0a16151828483b316f40ec45ab80724e0a048c06901210ae62d582b8843b4f4411a83ab19c20e3410e41eb8ab207aa30cc8eb0e9913c60c384f081030e4c040870c8c2320a49de460d946a4ef4519460b80c20492304c9e70c9e26da0c1c381030517fe11a85fe8163009c0588ce087eb16848d2418b80860fd202bc05703161cf22b3d2530ace09922cbd00d20121b8c7fa422d8a8e0fa426641f583ea08b208dc5970236042476e45ff84420bc403e83728bf71c1c31387be8163183c05842f1858e088c17845f98d462c3a2f7c0d91525087610e82628bb7193451745d98b6234922ebc515264d00ee1b3813b007517461a383bc8b9f4e6c9c587108b9b010c01f84cc8b5b03542d645cb9a9609a22e4c0431d71170e11a838d204248aa2d7c57f1f1516b606b8c048b4f070c3bb42398472099a2d2c68b06e219a22cfcc3b18720f6c61b459b8a2e1d0a2bdc6b10af5166632b8ab28b2f3e9c0818f04809709a4133804b0075165630680a90875163e97a8c1b0d3e306225bc69f096d16361cd83a51eb1161e0279097099515ee1f4902a83e70b140f94571a42643b2175c3fd0c661c7c385836104ca026c1758d188adf0e3c7f4456194fa1934538454f8d8a30f2277c6c518c1130626084ef1339152e3628b548a6726740e88a968a53160c9ed451b80d6061227ed20d23b113be0e88ae4898307844ce44bd8dea497225acd0f1601124609d802483ff07fc9a7446b8d8a3152214c42908c326740e88a0088ab17dc377442983b626721e7c3d909690f363628ad4879713f434f882123650bc6070845484db4714906941883ff07fc0ef81e503aa14cc1e783cd110621442a782f10f4e20e4418941910fe09b4450838923ee47948e2887b0d3a224c1c58f9e84db07fc0ea81df10a2079444183cf079a0bc441c941910fe0d041d4838f07824b3438f887904da22720ffc1ff11910cf619e8cf0879302840dd8835007a0092122c231034d01be0378245252507fe0ff853907920f2c39081ff0ac211ac49343c98ada13a41e489270922221a1e4c4610ad615342b684e908520f2c0ff83cf079a24fc23c846f12a224cc3f58f950fb60f244aa446183fe1514230846b897a2552230c56d09d210a21e5c4c1110613044898555079e) (ReplayFast.packedGroup 6 0x1a743f985a1234e1b948a64313865e0c4c217842322d51d6e0ea8a988eb31d645c786a1168d1d6634f86a316991d360ea8b648dc31b8487586e522151b8637186e121d118be35a862f1a311206550848115851d1e6168c290eb230c23a2d08f273d1d0e36183a728691d06276929705e10c0618086fe84fb0cc413e45ad83aa2d5a12fc1d5132901ee24b84ed00f508c6118825e825f04bc75a44bd83aa31f2105c235075a12f405c8235075a12f490f82230416038413240d99312036455f42af8b5a0aba06cc0d901aa2c1a39ec34701351a962f18326855f1a944de42a985520abc58d473b80d605f236dd41326091b460a0814514251aee1ab8ec68d5b3d9c0e390068c7718ec22f461180d6049a2fdc8290eba0e2445e81c90c1e02b412645cf8d5a173c55e45718d86152a026c549099e013426545478c6a15c406181f724b604940948439279107de31a81f70bf6030c83a439d89da0e7211fc547047d0b7e1c082de896f3b6436d42f18a6e12da110c22105e117ee17786ba82ab1ac40aa4551817e1b42165c5510c2107ce0e181f283bf077c5ea413982720b2a23bc6f30bf507560ea823708ee2a4a38fc3592061173e35685ce8c7b3e5438f863d07d91cc63988ddf049e34e2398d0b522b244320c8c19103811c4e1aa8d668e1f1c1c119c17704650b4611882d08c13182432b864d137518a615e83310c511c1e05586bf01ce1004a1080248cbf323c0b88c428b570ae491c85aa8cbb197464340ab8476039421c80bd015510de093812901ce1002218ca03012d0ade4578126841310dc32f415582aa08246fd42019d26080421882b7218d1b5692593b28da7105c8c240858be2021232ec64d18f1179e32e8cca81f74c5c14b8293243648642f380fa8da308d41c887448d9b05c473446c193ee27fc1df8a068d7f049c092808d0801053e047814e832306440df46ad8cae193c5824287820220e441e883f0f121dac14346a581b603544f44655825211f6092838780d2025a136c6690bba1a3212ac12526ea04a20f2c615070e1b4a0efc65503be09540f281d506860e2c7f48ab124060d7c1c4826d28322adc41c81531052507417b425583be079412a81d5157d095612a81d508f907960ea81e5156511f655e847d156919565e9847717a1194e2c58d2085971a64165454f8d86153a313c401025107ae0f584e08c2f38d43f04571818618d474181f689c71b0c2774491807a4baa177c0c30c6a0bbc0fb425783920b5412b42d18a7e0dfc05b849124da209c41887a30e720b42252c6a10dda206c40e87cd1052138a1d1c3a320d9128e0b082330801124630d80b719ae49b20ffc6530caa07fa1e7c08f036212421e2c2310d810b7e98f86a5028a0b7a1c2c1771ae50e0e29b84a2865f0c4c76640df86ae037a190cf0d03263fea189c41f085610b478942eb80e2496402941a78016245a02cc0590641014602881a7072a0bac46a430d86265082185c17902ee01820d3c8d5034e014431d80c304ce47ec12683c5025109ee2bf92190f91085e8ca81a322f1069e13d8b9680a301441c98217034e29ec34e86311a0a3e541978ae7190a0e9c29c830d19150a1e1d382310cae036c398830b050d0cbe0d3821700a20e4c53d869d0c6234141cd81d316162c4429c830d8aaa13b424b9379094a20e421987d9079e398212ac71f2851085e0d388d500a21c7ca1486bf006d07e667e81b880a32cac5a481f90a9201440d3866b11aa0ec438f838f01363e541fe9033184e3fa4196839916ae183c07a8b3d0d8a0af41bf82310c4e1e8c41c879d15322de43c283110aba02dc12a82171cee1c6a162c4c30bad0a7e07286ac85071b54845421586ae0852119c2c502964fa20fcc051034e235438f838f01363e541fe90331fd20cb41cc8b4903f22fec5ef8c07016e0af418641f984620dfc5ab82bd0f461e541c18b8a82f7074c565405180a205ec0d38e211f2a0e3c38f81f90a921c3434e86cd006e0dfc15e83a120661b44118823283f33e541c7871f0d9a0e8401b837f065e0af481986c50da208c43d181f90f2a0e0c585417b834e38847ca80370e0e069c0bd8a5684b70a7c59e423f8802185a0d3c1a7172d07e615e874703f1069e46a81a7071e4b3419686db1fd229745ab82831532356c5c841a796562cf446a86db04b60d0c11f838f077a0e64151864f04622d5c54c86c512360e142ae81a684b71b6c46a838f1fd22cac59e823115322d245ab855d04b50a0e5a482bd16ad09ee5bc84731705069e0d3883d0f120a0c13d857121e11c1e0e78ad68db71afc50b46cd8d9a2902368c1cf15751b360e78aca8d7f073c54c46418762226a314c2d70e760e0a22ac4f308a9185e22c845b07d610e401246118aae156c65c460d86e60a2c1954561a6e20caa23aca370e1e2982214c6c321c21b421c1c3811ac50c361c08dd10d461d7a12ccdd1274a0b5a0a7c08d0049012e0a4814f004900de50b86cd009600da05ac331070500de30884750ac210a4391895d12d600dc25c8c9f0752258c1358964806f25741d38037085212044b040378ac21c8c12c85410c2e344c1c7935d01de033405a8475133a25ac18689630d86195c7a280371e850966308856104b210a49f2832d0c1a13b430686c31bed18861d3862084b3158430b8d1304b2183423a899d12ba))) (q (q (ReplayFast.packedGroup 6 0x11ae67e81c085d311e42418c6c853b4de463d429b8ada3f2c2b442098cf2449a101c5f716e105f6361846a82af411439e4117809204a2085c78500a21e2207ec5550d8613dc25240eb823e0642062c6a10d3e2eb2058c1d10eb5027e2bf8cd281231b0c24b8af12462138203ed249041101963128aa50c2a2bfa027c63915f900d601a81c3009e17fc073807f001e0114200803702fa35c2027c35b07560ef4013860f006a0db41ad809f0162338413280911a2e01f4038807300ea013c1748d7109a5013e67080c5004e183c1b6835b04ca070c295826f1a9e013c10881571296167403284f10c4501960138d771af636246678679022e019204fc1c501d600d4013860f06b63ac414e85750ffa042c013860f01fa080a01ac7fb06820db41d5809f052a1f24039937b0e96178c0078049006a08da04fc35b004e183c04f87fb06860db40c082370536180c3f580351c4a013c1328ddb04961dca14dc7fb013e0eac1a0834307fa14d204fc36d075608dc04f829b03020a5214dc2370ff60d6c3fe860306820d0c292851d006a0a6c073856900120d6c281932f07e61f7421387c50eb214cc7688e8707f22d4a14dc7fb06b61ff43018237006a070c0e280250092003a01ac035036e0a6a04fc7fb06b61ff4301834103860714039937b004a003c024809e8ffb1c8c81947fb87560d6c1de46fb83964122190c8210df50676190819d032a3b9a3fcc6c30a651fde2da85bb0d191fce79e820d23051fc66f193048c2f19ec33a867d236114d63ad87710442125618185ac879f06ac1e743c1a30a068c8b54229811a08a212dc0c30c6a116206dc3930e1a1a7406d8c7f18ea11bc63440db89d20e4c12d80370686311468083c10e5e0e641d580db161a32dc65e8c5d04d6302206dc535092a036c57e846f15e912560788cb109de329422e83db2301036e2ad80db18a212545f040db88ea08dc06d846f17f914d65828cab193632ec62c853507b6125c30b8a3684b7454c12d87ed839e2c1212dc5390286073c5898afd0aa610d44b741d583aa096a028c1d500a100de0ea80368043075401047eb83aa2dca3f3c1d50fed1a6e0ea869a8e5b075439647e583aa2aea3f0c1d5181d1f7e0ea8cb28faf07545ef47d583aa30523e8c1d5187d1f360ea8c628f97075462d47c783aa32123e1c1d5180d1f060ea8bcc8f7f075465c47bd83aa2c423ddc1d5195d1ede0ea8c8a8f5f075466141e983aa07a23d5c1d515f51ea60ea8ad68f4f075456547a583aa2b9a3d0c1d519211e760ea8c728f2b0754619479183aa2a023c4c1d5135d1e160ea8bce8f0707545dc477d83aa2f2a3bcc1d5142d1dde0ea8b908eeb075459e477383aa2caa3b8c1d517311da60ea8b788e8f07545cb471983aa267a247c1d5091d1c3e0ea8cb48dff075462b46f783aa2e0a37ac1d51815197e0ea8c008caf07545f545f983aa29ca2d0c1d5160514ee0ea8c2a896b075458b44818a82140c049874488db378c3d7445582a61abc267444783aa00dc0ee81cf135a2b7c2398ae8876f028408f8d8287470dec0e889d286f7323c1bd8aea873b1da491782dc86f732042a98c6b07f20e7463b83a709e61b0c9bc883b107a20fc91787370ed6138416e8511092e0dec0b3865f19122fbc3878a5a873b31ac2378c8086f31bd437b802a861b0eb41c28706855b14ec2ab8241886a040441c883d107e1e9439b876b06f507c629f80b724da186c21a882f10621f2c39c8447235207220bdc77503e20754028846d03aa05ea0f8c1f104820ab40f68778848307c4120830d0ee6074c2aa839d153a4e042818a94861b07c412083b723ed0906120839b0d8615549bc883b245e0c340e98acd27022b14274850315823fb4563424186f2090429f86f907364de441c875d1052479445e81d30d3a0fd430784810a060b962a08227015a0b943a243778a86228a0f8c45503e20e8c1bb84b503a62c5225ac37723ee209c0e991d309690dde0ea833706ee19ac1cd86c303da4de441c883b10521cd42d081d3162e50943b845a18d421bf433c86ea874707540bd845503e20e8c3358727061a0e6c9bc883910524ef445e81d30c1e2b0c550841b883605ba0f8c45503e208840ea846d03a62c42236c1d5073634d40e98b16844307545a441f188aa07c43bb82210747074c564437b8aaa0e8c32b80db08d908862fc837b07364de441c88290eba0bbc11085030a8200a428f830d0a7e1bfc1be869d0c1e133c00e813d039202b4694430d83a62b3a110c221077e074c5634221873615543a341f188aa07c43b1839b1a6a074c55741f18b421df40f885031b0a15341cd81d3162a2c048fb882723a63fac38c810115aa192455c8233046a0eb49208295053e039c2ff8221061907c617781d307ea2be458a8b0923ee051441687db03e208da3bec39b1a6a074c54e47718aaa0e741cd8d3503a62c3a2d0c7710aaa0e74a12876e88ab168422a877983a62a223bbc1d31599115622a877583a62a5a22ac33707361b0c9bc883b0e6a11543b9c1d315351dc60e98b1288ab115411b476f83a62c323b1c1d3155116860ea805126ba4be49c0854d0a0616823afc63107aa175c28583508b4316842fcc1d3154116860e98aa9073a2a9a1fac3f5158e1a7c56743f58d4217e2043c08715450cbe19783f50b42452c36f91ba865f) (ReplayFast.packedGroup 6 0x2fdc03d86bd170e481c41c87d9153a088c0e78a1884471c1c1198b9505ae2e3a10dc3ab02b603145fb884c83334f9c90f40c580be1a84335815b07562fdc03d851304460c6c9f381990436177c329809f0189086e335821a84470eac0ad83bd06b24f443358bf700f64f9c14a822304374cfc36585830a5217f4062c617223219c4891405f8a262a2402f83410a26073c504405f82b60eac5fb807b0d7a144c9e883bd27ca0dd41ac8b4b109e017c10d828b175e129c41c88290e7e47945d4869d018a02ac240428b96961af425393e31699017e289815b27ca2d2c1d593d117ee01ec35e805f04372b3c55091ef104e474c9038ac480bf144c0ad93e516964f441d58bf700f61af40e78a4500be286a0adc15b0a2608820adc15b00f61af4432875a80bf017c8f7415b80a21dc203dc07b02b505060e784b480f701ec1d58bf705160d0407eca19039e2a7203dc28b0682144c16f81cf00f60a2c1a08323024a049c01e809680f7144c145834105be0eac5fb832d01ce0c8414880fd0cd601ec90d92190d6a2a2429f838902821a849128c3510620aec39c832b03923ebc056821b0cf6406a07ec3210522144c145834105be0cb425b87fd01be058c54b80fd151112de5a58b130d4213da190c51305160d04190807b0c0608dc7168a9b0c2e03b688a866d222d01ee1c485130a7e183c380882723a601ec0768b4a80f70e2429f860f0e0220c439c882d0e6a144c145834100f60b7c19681410d42072405684b7046e13a471686f081db2b240768ac486430eac19044b78a820a2c1a0832310661fac094432381ce184419143218ffa1c8c34483590d1616c414a86330c010b7e504853f07120cb435082df079629c41d391f7104e474c90b8fef14fa192439186890d1615b430785f309d20c821e5c6a1073d0b7e3508a0128720ac6279823684bb1514028415b85160d0425b407b80f6097428986f90516191c1a0815b05620b7c0a0902485bf1be4323902502861d3a158c07b0a261be40e783f480f7144c145834114121b44509807b14290976145834104ba1de4289828b04ba1be41a086470d36056c28484eb09e2405212ec28b0e460eec28986f90c8e0d040ad853f065a0eb413780f509fa2d2c3509225105a20c43cb873922fa0b7c15881451ba20aec7f88d931b220dcc12e8249046a0f2c51344fd8a261be4323834102b614fc196856109fa1d960e78a948e9f073c56344fd93fe28f491284fd14dd15868d9882723a615844f791d91421158634f83cb028619f47f844b18b0a025a1c7c65326090c8e14583410a2628ac073856085170a2c96683592062034c1d68357064a058c1c7809b09620c8c3a784b5039a1dac41f879f0f5d1d3e0b18723163207343b5883f0f3e3312191c4b106460a2c96683592062034c1d68357064a058c04d874f0e4647dc4138765039a2a6a3a7c28b259a0d641d68357064a40c4069832302c647dc4138765039a1d6a30acd350f7912c6191828b259a0d6481880d3075a0d5c1928163071e4f4425886150ece073230aca93150a19348f7882723a61ec454b44b1970e185454e432385164b341ac903101a60eb41ab832502c60e3c04d851306461c8c5a584b1159e185461644b18a262a24289809b06461c8c5a5828b259a0d6481880d3075a0d5c192816327a212c45d5861598924762258c51301360c8c3918b4b05164b341ac903101a60eb41ab91ef104e1d948e984b086470a2c96683592062034c1d68357064a058c28987a7039a1dac41f879f0f290a2e04d828b109e0eb4966835706460c941488615024e049401e8161012d1856966838d071e0dd432488490e461d3c309c61b0c262cbc5be46138c2a184c592461b96f62cb430d8b9a8e9f21445bd8b9b0e9e2a6a428c851152211cc54948519fde20e441488bd109b2df42398b8690934b341c7838d109a212402e86c30eed213e1d693de85170a2c9e6484d8d02190a424c7710ee6186c3b44561875a1582423c193031a3f82422cee903123bba421c141169520de41b8ffd201210948034837906e404c2069000906f106441b411587da387408a4209841219b433891b4906f103c7ff46d38da6105420591788da7459c21091948857464c2109164883f107c898842b2265107e20f842122891a9e0ad834b1ff10d263538348890f121c5c2464f8c9a193c59c4487890e2a6a217c413082a3caa209c42d0856104c78f442d885e10b4369442388462dea41ac1cf03ba2b7a213c4cf18ca109a419c517211d208e3ee82268d4f0e44353482185f60afc1a440d1898a034240ed31123f5202e26b84d920cd105e20b84211065201682a840b20a1200e11b8483100307740e78ae882cb19840b28af88fff0b6c5a547fb995a1b2462647eb8b9a025a3c4c47909062bda3c2c5bf084d108e327864d17f1105e20b842308163c7a20bcf13082e4582104d1c3041246e22adcbed18fe2ba4646826b188109065748c7f0ab62dec5f68c7f15d2323429e82408a332d745af847316cd112e28c844a8e9705ec2c7473d8a8605bc1a8852127ed122e28c848a8cf32b7c5f28c7118da09ac61c46399c5a383c72091448c4b073c01b4623962616765c68b7507362e142a983f909a313b424b84d089ef13dca1c44d3871214fc3508300894b1c946e2809b06a61fac12f8603237d)) (q (ReplayFast.packedGroup 6 0x4c20c8c051017e06449ae81290186111a0c8c191025102fe05f8128827f006c23b40bf827e0e541fc91fb017e09740288833084e04c46ac935d05c2054c0bd851887f309741ca87110c1e009c38691fb00a2158c09480bb026212ec23b413f84ba0e5409f84c327e604c4094413f84ba0e5409480c3026204fc35783f907fe06ec185834487ff0d2c1fcc0510e4215b2189c313046d0fde327848687b7120c11b43cb8a9e167427743c78ede321a19dc33b16cd0e862108ff286ff0b6c849436fa7361e141f843238a8a0a52190c3f9046d08ae11587e082af1c8c0ab4311823a44a2187d26b061e3d3c1258f68861f092412790a885bf10ac205841522ed0b5e4cd89a3077e264a15ec3930e3a0f1a15dc7f707e50ade6d387d302b50a5637c812085230f6c11b428d89ce143c272428b8aae1d0a144c4ff046d09f634f8300847b08f4804840b200108f620a823c84f73f647ee8fdb0e5a3de2121c1cf15c908f62108ffc845f08bc92192088477049c0f1422f87ee4824206841921ed08ae3f288e10de9080608c811d1e0505560aa8d3a806700cc0c2c0b10e3102d62d081010fc900ce02880330e4a02d49018361071a4d440908a5d0eea1bdc3ad8769055a1dda05acf9700a214d2019c0b10e320e341ff80512066026c1a1803303be1f943eb83030fc100ce04d834300a20e341ff80b500661f3205ac09b068601443b8853f016a0882019c7d500661bfa0aac6c507420cc415e91d30f3609f43d1871506221f941178fcc82731b0c4ce40fd81fa2d2a090c0b1024104d61aa829882431dc407dc0510e3103de1d8817a810f19cc1944045846a017c1d58001008a297407b8087115d03de1128001008a29741d5805f046a1c8c13d93d1071a00ac093803501ce0dcc09c80f701f606ec09a818481f7169c36b926304c503de07282350ac61594094853101861654325843a808b0eac02f8235044a1c8c13d93d100562fdc1a388250aa208740ac85ff018603dc4578cd1006e4acc6b886188057017c1d5802b046a4f4400080450a060d1c41285510bfe0ada022c225005608d439183ab008a03ec1128237000200ac9e88235071a1c8c02f83ab068e180c412821d00c2030c5018567040103ee1128723046e00ac3018a5d000200a409085250456021e047811f0b85011636a80fa805708dc12193c7044a1c8c1d5804506b20ef404382430c06158c02f828b04760dbc1b68bf700560494315803d06ca0a5c90c81550d9e15c43694155a5761142099c1331f66102c7dc4133884210547d8402b8c060a3414486cf047a0d9c2f881330bfe0d1c3548155005504ce0bf86cf093e4fa426281330da5090e043805f051605fc0228367044a049c094867f0486105c262804927d217fa121c7230c05021e1128723048620cc2a0805f051608941d5804506b20ef411d823d0e462fdc2e6817f068e127c2ff80250c5603ec03686030af618fc11b86cf1b3e38b4148829521aa46548c79055061e021a14ac80b152d0a46367918520be469c7e08f9307f2152a145c3ab008a0d641de823b06ce089439185031066090c04683ce848719fc111c60302a308dc090c413085a10bc78e4045808a1504112872307562fdc02f812114ba140c41984cf099a194c2df86b524361f22090c0450756017c0bf8121093e0542090c05f02fe048401b83ab17ee08943918045044604a409286d50bfe010c30182370c86073c0cc8e2d0f12062402790168447017c09083ab044a1c8c7618ccb0daa047c2ff804903cf180c0ad412180be089436780450e460eac5fb812114ba1aa40bf849f03ce030420085ff1406049a0f3c5410252280c111823f08ae1ecc04f81e68243090c0228541044a1c8c1d58bf70a061c1c41984cf03860004090822d0d6a089c6ce921b077603ac14c4243808a089439183ab17ee090c21b8a030446100411f8d570f65090e02f817f008a0eac0a8d3e906ae1742099c151026504866ab939f1296158c1214045808a048405583ab140600fc04980968243011409482250242049c00080e708020eac2d383bb098a1b549f6815a82a3073c0a6c6c3079904ce3618a4d140228fc1818a7e8243011409380e702521004099814d07561504112872317ee017ca0485230b4e0eec09092e51aae132a090c6cf0bae1324301832e808b0eac022815101ce280c0904151808a0eac02f8151272204a20a8c14b02a217fc66540458756017c0228ec3019e039466542258136055c11281b50ad9089604d83ab07860d5c0ab828b0ada140c0db8129062e049c0698bf700be19fc1d590450c8e0a441128295057605145a642bba53a1fca14aca9517122d1c4708b8e85232dbc5478b5108ea2dc2145c16f0e0e15b428f81af036a04ea111c043086106664028421082a413a0b2c1650cc2313a0abc3ab00be055a0adc417046d03160c68ee680f7160c865405f8756056c03d93e5018a017c5fb81988437194c99f419995362e4c4708b9a81fb1a843518cc080f7056c03d83ab063603f425c819881fb0d04196815b018a017c03d86bd043603f4350881f09d215b43918aed144d086e0ad832d00be01ec35e837f01fa1a8410d8341065a031402f85130a7e088c50283cb14f9088e0e784b684371c8c2b684e9103d03f61a0815b07562fdc07e40c58436056c062805f0756) (q (ReplayFast.packedGroup 6 0x37c042805b278e1b3c15584d527de1a1417183d715210b8e030811f052e33a47058fc515710aae042805b054b0f0425680af22bd037e2a08e5c810b0ac42078b0880f3078c0d581b70362150c03c808f011a502428f856d278e0b8c06f80f7067e37c415586cf029e100405587b507921d5c34086850d52021206fd4090a3e2b845728321054a100406f42e383c606dca0485250a46147c046808f0a8606ac0d883f506fe151c152814f080202ac3da83c9074e183c26781250d3a029c171833f02f6060c1bd86fd053b209c8e9829d0f3e04045f442e3868a0ebc17182e706e50fd60f181b7011a023c0d581b105550f2641184928557502428f92f104161004152cdf1111a0d12105c56d2812147c2a18493044e1c1426787dc80f301e407cc1d10e6501e60db91f912ea08f403c84c1278e0c841588f6701f23eda06fc2b10d5901e603c8975098206dc03c82df007a06ac9e382b10642037c0e5905280f3074403c40dfa12a4f1c15883211f6d01e60db81e3035606c403c833f01be082a11ec1e115c108b66518a9a841720cc6f884c10d9e0f2436181071f8d07b60f08ae280f306dc0f18079068a150c0d581b1065a15b441985690e3a22342a684c107921b0c06f81ed23f61a74a1a86ed0736206c5708c25056907b615581071f45037e15884c080f306dc0f181ab0362109ca0484c10a4a147c01e809500f2307c9e380130c6a175c21580df07ea191c1b7823d095a035a06fc34501be08b410582a5151207b4546442b8a8601ec10d874507e5109e0db92f103c5109687b910107a2442a1fdd0f507f643ca14ac9b5136e26e48eb89bc83c70a541a081e3052a0d0419f80f70e990a56213874d084a023414a872904be1ddc36786f708060c848cf44278686088409085ad09a61dda212c3b103c508de212823687bb0f7411b4423890a08da20fc47b046d106623c8236882f11bc11b440f89f608da206c489046d102e27a823687f7106411b43f9881e08da1e8c40d046d09062fa823681af090406b406589da019213ec53704f90f3e423884487970e6c26843b78a9211521d0c11f09210b261648da081a306a40684081864602021cad2f900a10dfe9c0805086f30dec4e942bd857a0a521b7c5b525290d3634b805083d715540f54349875a183219dc5550d8d0bb60d682ec86270de41fd42f1a78e3e3c18942af802a348a06cc2af01b107560ea877282b3069c0c8815885d3074c4e742df83a6273215ac1d115d10a9e0e88ade84c3480c1c5815306860d7c235425d9f8a136426b904a8483202c82f84df234d08f68ce918b20b2136c299422f849616a413a82b50f1e1e3440486650aed07ce01b850324c906668218fc509b6441a06bd055230a136c8ca40d581aa17bc54340d581aa035c59c406587a20bc434f8537069a1f6c653404f80ca013a0cbd2530e5e21dc25f86b107e217348f140ed8c2e03b43388677223d062e0ad81810d15052e96b814983ba04fe0e7897c82671b3c197411596c205145a1406b80d612c206dc1d3190502fe2ff8296809b07040cb8036802f014405f80db002e1c841ff81b70ad9005e026805126ba180c1a48237002e17dc08a82e9054e11e459c411581e2445c2418422809b02fc06d805126ba180c12e93c7009a0e541a48115046e02340478017008a04c400d81f30d9e1b4c2a7817b0292043409f81b7035a0bdc6f881990f1204cc28f87050ad504ce83a83b7039604ca09fc603046e023441983cf03a618e206dc13f069200dc00b80db046d04fe028814b0e420ffc5fb87ef027d052e282840a802b003400a8096826301842ff812481b707741744017869204c401b8017029601449ae825d10020ec439083ff17ee036c09fc3a9068d04c600b80bf0692052c028935d16f606dc11b83ff007e11bc63f403f83a6188a00bc0bf0692052c00b85c900a24d7412e83950de615a42b685250e421c1401f8801006e06c411b93c70c0615cc20f822f04ca0ed411a8240807f200401b8237278e180c117823d067600fc5a5817b026100fe3f1833f04820ed420f401782960d2402880bf26ba09741ca8d590e2218dc0c5813f002e00fc4008036807f08dc9e38603106e0b7c19d81fd06dd005e028825d027e052c05f8349072a1c4431b818b1ab24d7401f8801006e06c411b93c70c06107c117833b076a090400b81f30bfd04fe12e83950e22183c013870d02960d2405f80510ac6098401f81b302b23a5c09f426187f201441ca825d029602fc1a487110c6e062c6ac935d046e09840db93c705be08f419d844f06df2d2c69f837e86771b3c1e586d284c308dc01b833b04c211f40208dfb11690cee19d884306960e84353414b869201341fc8416809b0d2405f825d00a20e540148503011e023428f856d06de013422a84cd0d561c14108814b0d6d0d2605f80510e56207431d426184c20d2417c44218152049220bc05126ba00dc20b87211001105e02880bf26ba09741ca870d0ada1fbc98884c7046e4f1c421823c881701442b6872105c102fe093840b00a202fc9ae867f03cd10562e7816708b9102e20580bb0251102e07980750815104e0e785ce881702fc0ad83f980a24d743014191803600540794131828a321a05fc0bf07f2130c09840bf817e0ffc0c8812687ff0144390809a826304a412e83950186) (ReplayFast.packedGroup 6 0x2edc1438be883e32d8c5a188e11519078e5b1811503c62d820f4cb5d16be07c45904005839600143b681e8879b0f340d1816b1e350f36794820d22d10f061068f30875f1b0c9bc90c30dd10e0e382878a869f33b417c8de30c0109c602d809304e10cf65b18b5d16c22c8419e8b4285530aa48b2816b1e2d0aa610682a8869b154c1c140c5818a064c0c48eec818b03147ef4315882e26b215fc5e10d1d0a9e18b805b02510a8e15381ec83ab07543a6405180a21e8445e91b324da183c3e3879d046608fa12bc04b04ae05dc0b0814f0251095e19f82bf03f20d5402c41e5887209520abc1cf0bf102ce05981e50ef2285401b8f9514321b0c391856d09d24f9419685a48167284401b81e51f2a1de43918a01140e1b0c059895d02ae188469a89f506420af42af86cf233d02ce01b81e51f2a1de45038a010d861c8c05989f50abe1b3c08e912c816714fc1c486c3006e1a8469a91f7069e209c416882f1062474c39a87870e721ec432486890d1641dc30785f313e21bac0598256848b18d4391841a83cb1de401b854307460ebc4fe81e514420c5453b83890a7e07444b580450186176c12a83c1110107960f283af14e209144fe83a3054629dc8f7882723a612340e88a4b00be25aa151c1e5075e29c412289fd069a07444b5424593fa155c1d18a2f0546176c07886fb04890f0630787b483cb1de41d18037079a0794299804507810796230817f0752017c5fb8a2314fe28c429f81e514010f361d783cd07bf25ac0e889fc879b0ebc0bf83a900be144c5fb862114ee34d451d43c181860bac09243af88320e8e26e8747075e29d453e8a05074e0f04528826b146600ac1a68a7907462a0a1e0c7470752144c5fb8b4b1a6a2a0a1d7ca5903a628121d1d40f140908de21283fb07f208dc87f439f86aa4dba084c109073e0e8c26d84df1f6d0e8e1f08f82873f3efc7e384d91f110e763fb8ea487232d8434f8b6886f3091c737437386e6057406e8fb886e73edc2568fc085e7480c1c5835f1d3e0bcc0a9846c868b07442e7433b9bc60cba181d21907e50ad60f082b485d33c640d18f268553068c79242a1a7aa056a11ec1d104790a0e203828284570aa459f82a11659077e11581de85c72d9c3268b5e85bf1b243e842d984e6037477e42ab85be2602141d317064d022e141808b210a48a477842838116421405784ad20fe4204988840705064222045c2e321020ba4778808b034641fc99e836f00863f8c28180072072047c0e38f4a81170ba477882e32102068c83f82d90c060aac04542d985d23bc41719081034641fc9889089267a3f8c83e82f905b21e54140c3210a75022e1748ef126d241c402182e32102022c04b85dd00d2421c14b8f8d1f320a0432f42e985c605ac84042e3902a3bc410692cf20fd002600483f2857b4f1c0ba8126855b074c5524279a06e1e7a13ac46908ca0e740e6421f843e0ab413c8275207d0ab67bf82771f0d087e81e904905023e020f5c57900622f043cc41e38e8247120d5d3790f6d04fe4be83a7133a2734361813f139e125c276853926f220ec91781ea827f1c644be899d027e0de43cf88391052073c4b38503035504fe38c81e3055a273409f89670a06087c10142ad92fa0ab405682bd139e1c644ce897d0a060b8c05682bd139e1c64281938105cd0af617381e3133a25f4a07825906f20af44df42e7939a080e20c89a083c727344e5820303c60b9a101c9cd1396080c173c4731341080e4e5899d139a10d44be83a704060cec4e742038e3226744be813f12ce140c10182e386f21e7c90681aa84071c6409f89670a06267436189cd26ba269c05b82b106423d9c95e8f7083c71c644be8203139e078c28182ad839e259a101c9cd139610d44be83a7067626720f1c0ad13961c644ce897d0a3e033429e935d06f21e7c1c48839073e1d7434e81c9027a1ae20d5c7190a3e47948fb869d137e054c35c40d7982e1ae42f283e680770aac01d81ab068206dc1a982ad01ad06c61018b9281af00ec0db81e306a64f1c1558603068606c40d5834101ae0b9c171856d0e420ba45a58b1318c20c0c66242e981ba10640be919485cf180c9e380d70a650ab665182ad17250b8e8d39013079a071c3fa811f1ed90ab6158822d19461b345ac42ab8076078c0db850c854f15741d381d3241e0e8a01dc03b01bd07b60f682e9130507b60e881ec81f30f7c0f082a681bf03e406f897484e3010c0cf83ee81bf0784546407983a2074c701403b80f2078c0db81b1011e00ec07b80df10664f1c0cf874b00b6191c107c20f01ba068c8b8420fa31602748b2419f8a82372206fc37f0a3102fe14581d3045900ee0db81ab03c64f1c155833f011a023c03c81b1065a15b44198df101be053c02d81c5041e00ec26a86030d0a0dfc17380bf04e2074c367854f06f6067c33c427183a60dec5db8b9d16be0ab433c403b868a0b8c030803b02620e443438263075e09c2171c34506fe0b8a1a2c1d30d9e153c10b828b99462d9a107c34505c60dfc1c980f1243217fc10785e706be0bec0e9869d16c60ac41454345906615b400b806100760e445b592f085cf018401d91e885c7074c1bd8b6316ba2c843818b4e8557078c0db8833067e0234047807903c606ac0db81b11be215b406f8085278e1b3c1558603045a035c1e691a68557))))) (q (q (q (ReplayFast.packedGroup 6 0xf2415381f9011a100c12f80db06fe07e412f808f07920a9c09281ab014e023420186850fe2083c3a591e9215602141eb41ab824a07e404680290806147c01d808f01e606ac12f837f03ee1a141a8827106761fc4107874b009641d41a78ced04fd07de0d581f904be00a4046812501e6053c20185210a3e00ec047820b079207dc11981eb081e1b3c9338457076a2c842a790b904923dc2207c6cf02ba03746d5420b84e20cec06dc2a5010b0214158840f01b506ae046812501e6023c10583c9005606aa105c0290a3e023c046820b0677024c0cf420b811a00a428f8271024a03cc01d808f041633c4086804b059e005c1c98cda841703dc10582cf002e0cf2105c08d080600ec1ff86470eb2083a0d5c09304160b3a014c1ab08f60754191802900761a3c2f5833a88f720540d5444f830a1a3a0d5c1ab05de00ec01481d5054e0c8c15284710596113a238d139034644c2227c2a7089e11be87f81a321e9113e15283b508971fc41c8820e835703740d5443ba59a017c663839e806711c40194089811200ca21bd237006510d6633803284e309c401940d781ae00ca0f5c1eb0065067e0cf80328857305c0194245848a00ca0f9c1f300650b9617280328417082c0194031806200ca1e4c3c9006501160228032805700ac0194225844a00ca214c73d00650f162258032874b20cc01943a3891600ca14dc29b006500a6014803287031204019437786ee00ca142c28500650c9625c803285df50240194227844e00ca00ec01d006505be0b7803285bf356401942d38aea00ca168d35d00650b3e978803285974fb4019428da7ca00ca143c79900650a062b1803284db140c019426b8a8200ca130c71d0065097e391803284431c8401941f98ada00ca0efc56b006507562b48032839b159401941c98a8600ca0d5c0330356502401d8029013a00cc15390f302ba0ed48b093ed0392105c2078c6e8393103c63c41ab8066502401d80dd00520a9c0c8c09d225d05060a083a2830b187c00b85ae82e303748824163816604840abc3211359055615e815a8283106407d4121816610da085c66b0c0503ee05989ac81cf00cc2a08586816f02dc10680af1e6502de8bc92291e3102d608b815a816341448bc84df22c1021e215846f132d00ce3ad81cf0ef200cc05880fb094a226a028c3a923a23fa2019c051016a0e9c0e7808701ce04841c480b10e32097c16587790066297405b89d9104e46cc3be87c30f960a1c38740b7a4060d7c1a1838b02a6098417b81f90d3a058c0d691e5024e209c06993f8816b014404380e7071604843d486c5016a479434e84350d9e1ef415880b70fce05fc2839060816b01443d480b5104d039e02881210712021c07387a902aa1e9a073c0510242125402887d50d8a4fd441d922f01ce1e540b882810519039e1588794816f0d0c9e140b5a3a63fac2d0407384da1a22028c0510a2602c407d80510e32017c0ef83a50282088403980b502161f7c05b853d016203ec25a8381074a1ebc3cf88390eba36c40e482d3059e0ac421440b58c2a02d416888e10f7502d647087c080e7088405880fb00a21c6402f8073096a02d48fb4073844202c407d80510e32017c0ef83a90876039c41f83410ed60ef40398125024e1afc0b08185070901ce1ab80b10e32034c0c881cd02c6085419280730bda08a431340e7816203ec0ab81011072073c41491f70f21014671081410c821e0c0ea805101621e941d3871901ce049a028c7a5074e02c438c808d00a1039e073805180a248340d541d58c82195c0a087830f4a12f40ea83c4828305041358ea8828309ac058871905be0bbc02f8141089e1eac3d380b51b59113e058871905de18920a0c0b10e320bbc01b80fb02810b7e710826b8c823e5c3a6400380e6000a05ad20d0169062e3468127025247b40c5423b81ba439a043c75b03a61f4425e87a50f6e09ac32b82df089e02c407d872903561b3c41f876b14c2034c233823b010e467a23ccf3b02d6466a23bd0e902ba43aa0ccce6f022f010c08b41098212066218cc84106324932239c3a70aae1c6c41d883d245e1cdc270828d0a2212aa237c3db08562682236d11922221b9c87742b5856a26821ebc73107ae0ab2235c3cd2642062a234c6010ea21a92230c27301ba02747874457a28a12b489c418580760614046805f1f3a4daa044c71d0111008e234845713421c649f28343065a11843918719133a04e436782b1235e008c40f446988c2115c4d08037039e00dc4bd899d0d9e04e438c872302d205fc837446188ae268438c897508e2189222bc99708e60e2439f882723a626043cf899c88ab3ca41e69229232e045c73740898a8a0222227c3a707361e92222c3b5228510ee1d2884b02021c5c36187be886f1c2452a44358d3e2a5212ec69f1311066612e81988863047c22c8594885f10bc04e80dd22c510be8b681a3230d10b621680af0346463a216d173095a458a215c40d08462dea128c2510559013e0e7804e87a3441487d83d1221d00b601684451b69109e337860704ee175432c442584962f22156c2ad1765106e20d81a302d63c5220dd163041a3c82121c1dd04850d2e410834a87f73cbc914820d02d6468c8b7935723110fe6796816b230d0fd65b08b6304b22d0a1f3c1d3117a0dea0ddc46303750f8661e8c7b15ca) (ReplayFast.packedGroup 6 0x8640fe82f70d9e0b0c03b40a9811a06cc0db860f004e098414081cd03e21b3c03d82070d960bb42c88a0f029e182c0548312840f17b410a81fd01ed07c60d981b704da1a041308685050207340f880f700ef023c04682f91ca6086407085c103fa17c41af8207053e01da0f8c08d141e12840a7860b01ee02a41598e3c83d309b4307802704c20a040e685b90d66044434941c5838a02bc0d19192838b45942569176835743dc25690f28343018412f8171830e048e18a883481cf0184049c25f009a38740b8826d01cd0186043804d0222052c049817102b6183c0138281000201840d981a08223044421091d480c3052c049804d02e2056c030864304421c14091844683231064400412384da023c0db8a5f05f203dc19e4061802e1c9c00b87530322052c049804d030a0a040e68001008a1b2c0d58123008a0182091c38d002e1d4c0a5804d02e2056c13681b7024648141af85c10d861d6410b84ad233906ae0c2924902e206aa030c17102b614140308125034e025a030c60f004e04449b180608323052c049804d02e2056c3078027030a0a040e68001002601a404691d5024a00dc2828531093a3b0c0c8831924921b2c0cf81ab836211740d2d191034645d20cfc1cf0b9e08b48db919109be4192049c44f257a14cc27c93c71f1e1b0c05b404d833e180c0268092833f0134342809385e2024a075c2bd0125013692985bb23da12a402680eb033e08841dd82390c85067e25480eb1c3a09ac16783a5070503ae34280ea809b1d84254804c832f328c15a40eb81d605420c8c803106905c608b939a82971a14301413588160062099c6852439032e93283ed00b60fbc2bf80cb02a104be20f8417132d024e04982a4821b118406dc0db1e22068c78e40eb89f20bc2073c14b0f25036e0b5820d22bd035e11e82aa81770744582409d8cfa19ec8d0409584ce0f5a049c15d01ba02748b0400b8016004c04a408595c211fc57440798832107c4d0402f839207148fe402980f209740f6401d83f2023400e8085012600a401780bb04be0dfc0f8837a8177100c107402f812600ec01780eb011a100c042801d0c9202ec171868723da035c15240bb8e3e4b32014c08d0052100c042851f0a2a00bc00e8649012602ec152803b01d60dcc06b828d14ba0fda05dc03b01d6023c04691ed032e369c34380ed018602f4200810d009637c467e859302c20d541c582990ab5024e042801d0c9200ec01780eb011a00a420185150a3e023c07b80bb1b4e024c0cb80c3017a1004086804b1be233f42c98161026a50ba05dc2a5046e0ed406d4093803a192401d802f01d60a5c01480f70762021404684030a2a147c04780930416065c05d80a3046d024e00e8649007600bc075829701ee0ec4042808d018602f412b86cf0146499a042c01d0c9200ec01780eb011e02342f982cb010a204473785b5018602f420084a30702135434e82970c0618041bf865305820dd4049812f0146039c874412f8b1a0ebc1f040938126035c073c1d31c1d024e20180d7014608ea042c03b0596007401780eb011a100c04280d70125036e06e819081af0ac45b140938596192400c8b5e810b0234201803b010a036c237408581ee180c01d82cb03f200a428f808f0d0a02142eb80e6803b07e404680290806147c01d808f01260b2c9f786030d0a00740bd80d70bae0f4406d808501cf054c0cf40db876a11c206bc01d03f200bc049803b0596180c9f780eb011a100c40893690a8e0a5c06b80a3221d035e0b880a383a6382a00ec09303f200a4290802f00760b2c301868506fe4fbc075808d0806147c047837b003a151c01883891cde4da47a484a3052e153c1f082b12355007601d87e9003a0b2c2254093811a100c0fb803b005e03ac0fc808d0806023c049826107fe03c490c93e701460eb41c286bf07e2036c05f8d09042e03dc3618b62814702fc2b8840f234d024e01d802f01d607e4046809301e210ec39340938126023c046840303f2097c06d83f300f600ec333832e812707e412f802f0052145428f808f0146024c05e80bb033e054c07b818303d20dea049c65b011a00a420181f90d02097c335803b005e03ac1b985210a3e023c07a814f0416024c119803107d2035c66380b9081e1aa42b880f724ce469c84c90dc81470234014840303f2097c01785250a46147c01d8da9261a12bc051814f0466103c2b891a701cb12b48c640a38076023c05e80bb0146067c0d28153064e0e5c097402f83f202340148403011e04940d580a701ca04cc126837f01ce08c401781f6846307e428f868506a21fa400ec19f003a054c1c740e784be1494291851f007636a407f8681095e0d440cf81a502a60c9c073812f04ce0e5a017c24d0c921a1c307802f024a06ac07281f9049a097c1d3837f03a60a741f3402f83f204940d580e5049a097c017859915c100be01d802903f2093412f8133024a06ac07280d30a3e023c0bd8153033e151c40c847714ca1b740178a8704622a12126c12503560394046840301e2180c0fb820f88ba0ac4107910b230a119433a8b84841f328c93841f783ee0574256918883ef468c06e9190826704940d580e503ee03c404783c9054e0234201803b0c060a9404283ff0266190c076861b085d04ce01d808f0792180c0fc824d1f2e048c09941f7811e)) (q (ReplayFast.packedGroup 6 0x4040ae8f2c820300242618f37257a4952075c26d0013204c201857f0011032e06584ad015e3ff2065d0090346400202dc0cb00b602bc072c4ad22cd016e065828901ca03ac065818726220404086919d00b61b8c8a0405b80861f7402d8f9106d642bc86b910700ba19dc21e8105070e3efa086c4ad01950416082822e8203032c26280fd01d6062425683e520b503f6256900e81d7032c068c4ad24523c9a065c289234e46540658f33082245e40c6819320ce034480c40db85020042065d1950196419c0d191790512469c06d9019031e4ee48a640db8196062483340cb8512469c0d183e522f102760ae82731e6500360068603013902d6174820d02d6459a006c2bd0022045c15387dd07e60034214409d8106036c15e801102b602740d981ad023e02d40b786bf0a3e223405f86cf09c6085a05ac3c716f60a4405f917a813b00441e280db011e027421483ee813b0f1c04181b3050e2dec1488093817e48ea006c0930c060f14041800d006216fc2bf8583100205043658868801b024c01e860300220c5c5bd809d001a10dc0af8b4b078e02fc0a2829120010276049803d023e2dec90c80b5013a004404183650196036e4008140819715fc2c186cb045206b4323902d115502d6049811f0c06004418b8b7b243215fc2c180830b8a071404e83331156407436581ad07a603f204ec29703ea105c60140938c06004404c92190022056c15380c30126115204ccf910b6e056a04acefd1e42092c7794093841212b404991b5223a10948604093895a11948dc4083812a024c00e80370246020c04a80cb03f2024c02183f1003a00dc9e3801904be00ac90c841303ed025604a8093003a0a2405a4095887a024c9e380190106010c00e80db023e47b404c918721fe02743d68da701290266075801901264f1c06d811f06e6020c8f681f9003a026412f84ad2216027423387ec81d7036c04191ed01264f1c00c801d02821a1c0b1864903f2050413080b321fe03ec09086c30f6211cc8c6883913ee281c36085010eba0ecc29f82e481b7024c0418043003a11f200cc01901b6484200cc093003a040409082b10202024c00e808300861eb4408860301d60a5c40a8ce9003228ba080c093003a020c02187ad1022180c075829701ce2054080840b026a33a455a81d717cd040630180e7048503ae08f81f90d0a089a073c25f03f1036e34181f88127024c093409581ea3edc87f90a5045e434a049c08303f2045c09480a123da0af40a885b50fd210f4049866b0d06025406d816b2312039c95790d281cf020c8f6918721fe15f41258da72149036e07a8eff1e5a3cbc78e86070ba6119424787cf101a109c32c8ef704de23a204ac08302520af416c81f90126097c08b81510fd2030c8f6827301ba3c8404a824b1b4e3bca05ac2b1024102561588763176d024e15e8222810703ac30180eb074607e43428031012600dc1448083057e036a049c01d057e0432041c3a3006207e412f81870d062054041809518260492041c187023e26b409a8242801b003400d8017019d01de64682591695018e1ad836d01060994761401183f209b400880b300c601ae0e78a9680c7018c54981f904da00440e780b280c707e4136801101660c84031816703f20af4136801100d64172031c1f9064209b4008806b01660af482e8169031a06247949011055e157c545401183f2018c1368077016a2b94570801113ed01de0fc826d04d6077c07380930282064403b40e783f203261368171006d02d60fc826d016a032401b40b581ce090c05a80e783f2039c262806304da0af4274814114aa294c3618321202211cc0e386491ed647b434440e7878a07e4031837b04da00c430780c904f22952064c243016b01dc19080b480230c840fc82bd0d8600448cf818900f640442629169015e1d448cb401183f209b4031841715be13a419082dd245e20ec36182bd233e417456881010f6216149b3831f156619248a180ab052e06540089010816b07e427481670d8609d423940a9839e2c0204cc1570485018e1d8826b03be15340fc826d057a13a40ee839b02c626b40909109088a1b0ca0f83b50766467c41c883b0d9e4d9c18d81ef245e1cd417f905d21b21384377806325f6126c24c82410ef61dfc0ff82fd08e605ca049c631058a0f5203bc187135901ae11282eb00d6049a030c129024e028400b80cf1d86100c05a404d801a1c2a005c0010c1e01340e682810016018403b939b012606140a58027101e056c08881ad0a6204dc39d40938016118c03b800b009a275c030939b03cd01de030800b009a01dc0d6808700c2002c0c2814b101e02d203bc5850015018603080290c1e009c342800b009a0a040e680010126056c03b873b026e044429840778d0a0184049815b00520262030c463001500a6342800b009a09b40d68e1d02b648fc05b8175024e1fe2005c04d05020734030825f0d0a098407381a1006e09b403b8533015203240d981b704da002c6c18029262e101c6ff832705f20b5c2b88759062100a60e280290e9207a617c875880533d0401440c98c1e009c2dc86b30d26002c8ea40a980c201340d0803700ee14cc07382610d0a097c0ad826d05ae044c064840280ef0af402681a1006e09b403080e70d020984342825f02b606dc0d9808f03d20714054858f05f2) (q (ReplayFast.packedGroup 6 0x6b414181ab0072047c0494039807212b4116904f03963ec201cd13320a23ecc1da81cb151900c6094812702b64c5c03a84090bd60c9c0b0830b00c206143098018800b00c41368005054e06dc01c4031836e09b400282a700aa0afc018833f0d9e15c405a4055824e056c0c5818100161a1a018c26d000a0a9c0db82bf02160f32002c1b7025202b413680c1000a0d0c018845300ba015412f82ba806300140db83530682049c018825f08d500c630180098ae202da002c1b702520304061826d00123e4452f8004801306dc094800923da00c401cc60302a900c600481b7025247b401882bf0d0a0f32018c1b702a900260db81290182030c056826d000a39bc062800901ee00340c582610306078c1bd400d81ee09b403b83c6801306dc09480c104da0fcc2858e6f036a06bc19f87c5001200342a781d30299003607a80d120ce40648dd8f3300ae42fa002c1b70252030c0d7826d0062166c1e282bd02b60404085833f1be21c1c051902f0a9e02d2001c26d07b2068c106800d057a000c22c845f0b3600140db81af0202043c6f883430e0e0adc0518095164100161ec800d000600c41e2843308b2030405e859b08be00e413682bd041a068c002801902b604040878f0927de19ec16683b51e46181c048808905a60a34179409187b242ac0ad40899de60254102861d176e2ed41c4834c800b02b413681b3035a053c09d8df106ae0d7c07b83bd07e9000e01c800d057a02bc0d183d9000610b40ad9101036e19ec89d8b7b076a0a345ae4003807209b400682bd041a068c1ec80050252000c0da8ee3012202241a1810e81230f640238ded066a351c05a82a9067e12cc3fd4089800606d40d1800d04da0af401c8005041a0f6404a82ad002e043c3f88e28800700e40d1800d04da0af404883d9000a040433d8b7b041a03d4784828d076a31bc1ee80031de602544f68db4800700e40d1800d04da0af404883d9000a040433d8b7b051a083478483b518e204a409380a119ca011c04481b91dd602642cf830500063bd204cc1a3001a09b415e8039000a049c09480a101220f64080867b16f60a341068f09076a31c40238089013211a2044cc6f01a601c40128adf02ee11d42cf4005836e06b41658005208632648264005836e0b2c0d9826d0222160c2bf85b319da046409081b70596180c04781ad011a09b4817818701ea0c9c35d8807011209bc1d680f70e9600141c285ff1f790486608859f189a0cdc351913e82330bfc26a87c5023104460db82cb0c0606b413686010ea211a42ee85e30d120984088811982320c2418290d6823323d486641118b3e313462783bf18a5024600c9103036e44f41658c98807309b400682bd034610fc220829100323da40d6811f20ae3eec0e58a94801b0af40068129022210f410681a307b2061c04882a902323b8c01c82b909661ee43aa8121035e3bac0968147059a0b6c1098ef282433b8c0938129087a061c0dc8f0900e216ac0958400823300341ec8091055208340d181b51e120f640ad85b1023204cc36c80b482330f641e64091801a0f640ad81110252030c136828f07990036088843d015e068c1ec826d030e06dc0d981ad057a024430180cb20aa44ec09685ab038a003404d83ff263a191c0618a5d03ca0dda006c603023202bc0d1910122760ed41ec80cb001a46549aa86d92325003605781a322020f649f391910cea197400684b326860712048c11103660f6415e808f035a06dc21e80af034613a4318862d0c6a0a3452f81212202032c89d90a7076a05b41bd8b2116c62d7c2ac8090824309b423487f10ea20d3c0bd874b0a9e4672088c26d0222105c1488b7e8223002c057820d07b2044479a82bf079904460058111057a046605781a3232d044600581b703460afc04d9109088a2d72087c1550346042c15f8454821b04340d1820d1e110436783816b225d042e09393210332180c1308647020b1d6415441018202068c1068efc82033bec0b590f2818b006433b867b01da3c040b593d52201017602e810b01da049c0c0815b021603b4335811706050176062805d021610b49e280ec81bb440c0d190f880bb0174062c36f01da010c1f9866b2431017608580ed0cf619dc87b81a3278a440202acb4b00932e3412c8b928033041402e841b003249940e48e6f00920d44062805503bd0316062805d04e60fe202ac10500ba106c00c9265039239bc024845b0a5a3e440628055020205ac7b4810f01b90066062816b00320314082805d083609cc1fc933d04da402c2998119032602cc4b3896b00f2154c361941b08f220e441d8261105248bc4b9844906f90376133830f1315006602e841b020a015400c810d1d020372086c16b018903760808010818b041402e841b00aa3c8467980dd07f2031408080110331040614081990252045c25d84510fd1031602e841b020a3c8406e83f9267a33cc02a80c51e760a04080804906f1031602e841b020a3c8406e83f9267a07cc3f48533030e03140ce9301063a42da082c05d020a3c842568f30820b48a40b5918e8207008c4c441019db6071c773405d9f1e017405783c080bb0404082810d1f1e044495e805d262e437c231906307c61e04985800902ea13147e490170206198a088c273234104360808f8f22e504160808f15259e3cc2080d2291e2a) (ReplayFast.packedGroup 6 0x8742d14013871a03bc0d382550bb204a400980a704d2005400c80e7215a0a3200cc1850bf900561228602801f061c0bf865102721824835400d87da01ec36180d11e6605ac8ca40078a0a0006000826d000e0032005cf8f257a02da000c00104da257c0008009839e25d2003c1db016500160e781028003002406d826d04d6000400882bd001e049c092801501861cec0028007089a14c424e82e101660884015825f1b4a027c30186cb033e01aa003c0db001200040078125000a091c13682bd05c20494093803d002a1cec04b806d002202cc015825f01e2180c0768007001610540d24007843e073c55e4005801e0494093803d04da005439d809700da002406182bd00220da41b1835b06da14bc013829303d6183c0038a4f1d7a130c00282fb069602cc12f860301e249e4076800b169609ec16d8dbc801f0af4004826d001e0d6c0e1852f004e01fc3078129149e3af411f80c3056e130c0028071069635c4059400f8012000415e801104da0034015825f0c06003c0d38654801f036c08f824702b5003613682e0801706c40b3822c80130044005800101b609ac00680090976494c08b83f10b02018c052853080130af400880c904be180c005826d006e10b40ad80150e76002428986cf00b6138c1ed86770cf60594823400981920034008825f0c06056c01e826d012e004c067838d00da005408f873b0056002c1698037055e032c0ca818900120d1c1dc800f04223eac03d80ed043e067c606400f82b6001c13283670656086c41581c501da1ffa006c011001609b401b8129024a19540348041022e013400780210032007c15e800c803f002c169825f009d0066005808b2176007c221801904be2dea010c1170022002c15e842c803f3d4c0578f4c801f00440058129024a01a41368655009a045c0208603057e097c006808b001e00647a681a31e9d0066221824f0559003e85081a32151003608b81290022002c0928069009a00dc006800f04920062007c00d006e003c1258019855a105c0ee8bb4801f3d940d18f68801b003406e844304a100367aa81a31ead001606d800d07d6131425d84c304da000432a8da708a2030c17c8027067235fc70a8e4f1b9a001416d824b1749003606d84bb26c200ac0008451005e0952004c055034602bc89d400584da3992001c26d000600140068009057e003c00c81b309aa4e1c2b88199226e007c1da90fc803f0a3433580f5003e171c2ee85df2302459c868806721fa09dc947401f8c024c142db803119da011a00cc005001e0a3400482bf04da06640068101021a0ed42a786cf0169003e3018009801a001413680090366023c0078f910cce01bc3ee929505f21f1407b805d00322d2c5ac8b930c522e3200cc28d022a153c07e9018801f0af4002800f051a003400181ab00961b3c2a780e522f1003e00481ad03660034002800304da003c00c811f08b20af40d5842d0cf62dec2218f63095a3d7a00cc26d000600140068009036606b400782bd01ea06ac216867b0d9e138c7da91790042459a007c00f024a2f0400c82bd018606ac02a804b003e026c1ff931d03d2071200fc28b1c1e3ecc0e59050801f047c00780198016061404d83290356012c28c400f857a0a1c0d580550196149c21c804b029e04ec6f8835706be34fc1de80bf0072427a004c15504da00340048129015a3e4408b86670fba0314024803f1696007c5b34009824e061c07a86cf00123e4408b87dd0d0e00640c080e30ae2034485f8ef9223600b479940098d9e0022006c025000a0034146800304da015c02c8155011a06cc0d6808f050606ac02a80cb0096003c28b851d064607240e6888d0d1a1a2c1b8814f0c8a00a407080e90bca0c9a007c26d00b205540d6808f03660234146800f0a3e1494140888d0d1a1a2c1b8814f005203a425783268053162c1638da901560eb42ff8131141e07640408039000d003e047808d00b200041ca81df00be00a4343800f00c20b2403b89d5276a053a03bc52b0d321a546d486bb0691018605c84af13d60c9a007c125001e10c407f853118460c9a02fc28d04b609fc02f82870a4e10e4446814e80bf023408f8401000e0b2440b803880b3045c1f94057804a0034002826d00ae04a4093807b02aa0a9c2dd8161280a1a1a02bc5810afe00940068005000609b40d981ad0652015c15385bb0d0e19a403d830c80af032c0d5804b00aa015c25686dd00f6459a02bc28d00ae16e4343850101622d8a02bc583051a45dc02b85bd0d0e1a3425782610d7607f42c74057a13e0be401c4055a26612b4897404ba0f20ed42569132804b0014006828d000609b40cc8025036606b423485b319da16dc01880f7008f163c80190a3226a00e616a8b4280630c8c130835c804b0afc1368199000a00341468101021a0ed401284690b6216cc154839104c210d2012c26d03320afc0808005021a0ed40948127014202b4006828d035205e40bb8025008e0fd47eb8393069d00363018005001a3fa41d4805f06ae00e4018808d035a016201ccfe904da0a9c08b83f300f61aec0d6816102510036002826d00723e4415381170cce1f7402a8129024e031405680bd02c200340dc8e9f1556012a02ac26d022e1f743338f91036601bc17c80f700ba2d2c63f83c7191a051419085968073001400180310366)))) (q (q (ReplayFast.packedGroup 5 0x17ec4c5401fa4060d7c1a1809b04420004078838b001646ac8ab86e70dca46dc8e58e7b19f1005e367910f21da1b7c8924015868a1822005c01502a609b400f80170076002a00fc26d074a0eda00bc15304da07041a1801700021c9a00bc01904da020c0a980010a66007c1a1803b0376005a00fc26d010614cc00c800123c64f1c04d80168033000430140178106065c06b83210562461200ac26d02a60e942154013844227a41c4853f0026270c1a1838b0a26480c4e4835f04fa0c045fa89e2802723844c0400f801e004436180131386157c5f886cf075603c430491cc8027004c36180150ade260447089e8802b2724367833122b9004e19683430682270c4e49277130100460018082801f000400783df001e076c453400f8022005c3b280170286003c00980650151004e00b81cf160d003e191801303be153400a84e9001e0a341fe82df065a0e641d4869d02fa50d2008c0130021005e00080fa802b07e4009c25f001f26b4000c0010106039c06f400d8106037a005c0830382010c0de4001801e000c0008013002d0006007800304da000400a84c1001600340ad400b89821b0c00540158002003c12f801f05421a2a000c00f000609b40c381f31f1e005412f828d06861b6c16f8001019a044c4e282a8802b000c2608f8f030e07cc136801504c2006200ac0030029007e007800304da18f400b401981f207b406b8291064245a2007c00f000606dc1468015898209b436180d7083e0052007c00304da0c8c13081df0ebe04bc00740178a661b0c00b82010d9e00cc20f80d6801703ac00540178a6609b4756401581ae07b42aa832107960a8c4be401384da0724130875f03bd003e007898108462bda007c1d11331001601189e880030e3404d83c306c20ea400083470b96061c01d85b103f207cc96383cc800307e404d838d07860ea400a801327a600049088307071a0f0c1d4809b068600dc64f85330236003a000c2d1013600541a18037002600047a080048003026c00a93d306860e341e183a902fe000401b841d079d00560098045024a00542db8bc1003e180c300858900e500560098127024a030c01e8017071a005400c801f84be180a00cc03b03f200441e190ad0fe2342c1d48e19068d00561c6828d077a10142d880188027005407780130142014c08f80f300ea007c061860301ce0a3412f8001068605641e78036803f030c00b838d003e162c01085cb030a039c12f862f00020e74082401f803e00861b083250c05007e1c6819b0b950056009838d008a0eac01a82351a0e00547bd8d4e802b08d41d58cf11ef61862009c38d0026011411a8dd504c6) (ReplayFast.packedGroup 4 0x2e00c801d0076026c11085330016005c2898014802f006400e800b0076026c09c86cf002e00044d085330442182407891ab22ae03bc7e8801301b2481c37291c8802f006400e800b007633c404d85330442007400ac975134623844c7400b804607240ea801900760074000802501e2002c1c68fe9023a005400b400b803200ec04d80250016088400d821b003a03bc00f85df01aa3ea200fc0190076026c00d80250016088410d80010d96007c11586e108d9006e00c803b0136007401280ef1e8200f4063801b00160884013851b00a240742f18020804f006400e802501de14cc9e38108804b0eac011801900760ef49e88cf10136072400e82210002009c1d08713073e4f9c2f49219243601f435a8024804f0eac011801900760ef41ac93d119e2026c290822100020a1c11385bb2446355c294809f1eb61b2c012d369065d008e00c801d0002021a00cc01902a2008c00c8001080601d4093867f27aa005436783fb0ae20272011c019068206fc0a8923f262e0142010c653065d007e2c18cf48017020c0008015010603bc00080f1001604740838fa48017020c3fc80010686020c4d0920307320d7c077809b0442144c078838b0016007c302869105ea04f40fd80211f5a3f3c3728fc28043026c11080d90e2a20e414a853f04a6)) (q (ReplayFast.packedGroup 2 0x76c0054001801e0b840008013002a021409f4015801e004c0f089748027074400781d3027d0046008800f0002004c0a4895e8027000496b401184be001c0fc400b801602ca003c003000d003e00880070105000e00180df0017002c0008079001e103405d400b8006002a007c013001e2672009c0131339) (q (ReplayFast.packedGroup 1 0xc00480130009000e008800f00060b9a009c011001e080a001ce65000200441d8800305350026000800705dd0006009800f0002002400540138002) (ReplayFast.packedGroup 0 0x1c006800b03b600040018285001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32424 : (runProg 6 (evenMask 217) (s32424,get4 s32424 0) p32424).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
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
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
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
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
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
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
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
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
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
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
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
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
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
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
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
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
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
  intro h14 h16 h20 h40 h60 h63 h64 h78 h79 h80 h84 h88 h100 h103 h104 h107 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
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
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s32424 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3794,Z7251,(R u1 Z3 1)⟩,⟨(R Z906 u20 20),(R (R Z4931 u79 79) u107 107),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R (R Z1812 u100 100) u103 103) u107 107),(R Z5561 u103 103),(R (R (R Z1812 u100 100) u103 103) u107 107),(R (R (R Z1812 u100 100) u103 103) u107 107)⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),Z6424,(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R Z162 u20 20),(R Z4208 u79 79),(R Z7503 u88 88),(R Z162 u20 20)⟩,⟨Z1167,Z5049,Z1167,Z1167⟩,⟨(R u40 Z2041 40),(R Z5730 u103 103),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z2868,Z6584,Z2868,Z2868⟩⟩,⟨⟨Z359,(R Z4492 u107 107),(R Z7654 u88 88),Z359⟩,⟨Z1362,(R (R (R Z5286 u79 79) u103 103) u107 107),Z1362,Z1362⟩,⟨Z2264,(R Z6026 u64 64),Z2264,Z2264⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z6823 u88 88),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R Z562 u107 107),(R (R Z4776 u79 79) u103 103),Z7764,(R Z562 u107 107)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R (R (R Z5391 u20 20) u84 84) u103 103) u107 107),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2507 113),Z6192,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3505,(R Z7056 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,Z7288,(R u65 Z31 65)⟩,⟨Z979,(R Z4958 u103 103),Z979,Z979⟩,⟨(R u40 Z1830 40),(R Z5610 u100 100),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2762,(R Z6466 u88 88),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z221 65),(R Z4247 u79 79),Z7526,(R u65 Z221 65)⟩,⟨Z1204,(R Z5209 u79 79),Z1204,Z1204⟩,⟨(R u109 Z2128 109),(R Z5772 u100 100),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z2959 60),Z6648,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4556 u100 100),(R Z7680 u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1407,(R (R Z5316 u20 20) u84 84),Z1407,Z1407⟩,⟨(R u109 Z2319 109),Z6074,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3306,Z6851,Z3306,Z3306⟩⟩,⟨⟨(R u16 Z584 16),(R (R Z4795 u20 20) u84 84),Z7818,(R u16 Z584 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5423 u103 103),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2524 49),(R Z6246 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3579,(R Z7106 u64 64),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3886,Z7330,(R u65 Z64 65)⟩,⟨Z1095,Z4986,Z1095,Z1095⟩,⟨(R u40 Z1937 40),Z5659,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2783,Z6498,Z2783,Z2783⟩⟩,⟨⟨Z286,(R (R Z4288 u20 20) u84 84),(R Z7556 u64 64),Z286⟩,⟨(R u93 Z1286 93),(R (R Z5237 u79 79) u100 100),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2175,Z5848,Z2175,Z2175⟩,⟨(R u60 Z3003 60),Z6682,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u14 Z471 14),(R (R Z4628 u103 103) u107 107),Z7703,(R u14 Z471 14)⟩,⟨Z1445,(R (R Z5340 u20 20) u84 84),Z1445,Z1445⟩,⟨(R u109 Z2356 109),Z6116,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3353,(R Z6889 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R Z617 u80 80),(R Z4828 u100 100),Z7844,(R Z617 u80 80)⟩,⟨(R Z1655 u80 80),(R Z5473 u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2557 113),Z6288,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3644,Z7152,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4090 u103 103),Z7381,(R u1 Z101 1)⟩,⟨Z1140,(R Z5016 u100 100),Z1140,Z1140⟩,⟨(R u40 Z1978 40),(R Z5694 u107 107),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R Z2835 u127 127),Z6546,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z323,Z4352,Z7625,Z323⟩,⟨Z1335,(R (R Z5260 u79 79) u103 103),Z1335,Z1335⟩,⟨Z2210,Z5990,Z2210,Z2210⟩,⟨(R u60 Z3066 60),Z6754,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z511 u78 78),Z4736,Z7735,(R Z511 u78 78)⟩,⟨(R u93 Z1490 93),(R (R Z5366 u20 20) u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u40 (R u16 Z2453 16) 40),Z6152,(R u40 (R u16 Z2453 16) 40),(R u40 (R u16 Z2453 16) 40)⟩,⟨Z3456,Z6994,Z3456,Z3456⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),Z4874,(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1734,Z5528,Z1734,Z1734⟩,⟨(R u113 Z2604 113),Z6384,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3718,(R Z7187 u64 64),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3811,Z7259,(R u65 Z19 65)⟩,⟨Z929,(R (R Z4939 u20 20) u84 84),Z929,Z929⟩,⟨(R (R Z1817 u103 103) u107 107),Z5568,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u113 Z2708 113),Z6432,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z166 u20 20),(R Z4219 u79 79),(R Z7509 u88 88),(R Z166 u20 20)⟩,⟨Z1186,(R (R (R Z5195 u20 20) u79 79) u84 84),Z1186,Z1186⟩,⟨(R u40 Z2049 40),Z5736,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R (R Z2890 u88 88) u104 104),Z6592,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u40 Z363 40),(R Z4515 u100 100),(R (R Z7659 u64 64) u88 88),(R u40 Z363 40)⟩,⟨Z1370,(R (R Z5292 u79 79) u107 107),Z1370,Z1370⟩,⟨(R (R Z2294 u100 100) u124 124),Z6038,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3205,Z6830,Z3205,Z3205⟩⟩,⟨⟨(R u16 Z566 16),(R Z4782 u79 79),Z7778,(R u16 Z566 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R (R Z5397 u20 20) u84 84) u107 107),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2511 113),Z6210,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3540,Z7066,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3874,Z7307,(R u1 Z36 1)⟩,⟨(R Z985 u84 84),Z4964,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1834,Z5623,Z1834,Z1834⟩,⟨Z2770,(R Z6474 u88 88),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4258 u20 20) u84 84),Z7534,(R u65 Z233 65)⟩,⟨Z1211,(R (R Z5216 u79 79) u107 107),Z1211,Z1211⟩,⟨Z2146,(R Z5784 u100 100),Z2146,Z2146⟩,⟨Z2982,Z6658,Z2982,Z2982⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z4568 u100 100) u107 107),(R Z7685 u88 88),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1411,(R (R (R Z5321 u20 20) u84 84) u107 107),Z1411,Z1411⟩,⟨(R u109 Z2323 109),Z6082,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z6855 u64 64),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z595,(R Z4803 u100 100),Z7825,Z595⟩,⟨(R u93 Z1580 93),Z5434,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2529 49),Z6258,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3595,Z7121,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4004,(R Z7339 u88 88),(R u65 Z68 65)⟩,⟨Z1107,Z4993,Z1107,Z1107⟩,⟨Z1956,(R Z5668 u100 100),Z1956,Z1956⟩,⟨Z2787,Z6514,Z2787,Z2787⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4295 u20 20) u84 84),(R Z7576 u88 88),(R Z295 u78 78)⟩,⟨(R u93 Z1299 93),(R (R Z5241 u79 79) u107 107),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2182,Z5956,Z2182,Z2182⟩,⟨(R u63 Z3018 63),Z6692,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z488,(R Z4652 u107 107),Z7716,Z488⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z5347 u20 20) u84 84),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2361 109),(R Z6124 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3373,Z6918,Z3373,Z3373⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4841 u103 103),(R Z7848 u64 64),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5484 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2576 49),(R Z6354 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3651,Z7158,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4100 u107 107),Z7390,(R u65 Z115 65)⟩,⟨(R Z1145 u88 88),(R Z5023 u107 107),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u40 Z1987 40),(R Z5713 u100 100),(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6554,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z347 u79 79),(R Z4390 u103 103),(R Z7636 u88 88),(R Z347 u79 79)⟩,⟨Z1347,(R Z5264 u79 79),Z1347,Z1347⟩,⟨Z2242,Z6002,Z2242,Z2242⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z6763 u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z522,Z4742,(R Z7740 u64 64),Z522⟩,⟨(R u93 Z1494 93),(R (R Z5371 u20 20) u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6162,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3463,Z7004,Z3463,Z3463⟩⟩,⟨⟨(R u16 Z802 16),(R Z4881 u103 103),(R u16 Z802 16),(R u16 Z802 16)⟩,⟨Z1755,(R Z5536 u107 107),Z1755,Z1755⟩,⟨(R u113 Z2614 113),Z6394,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3729,Z7206,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3821,(R Z7264 u64 64),(R u65 Z23 65)⟩,⟨(R Z933 u84 84),(R (R (R Z4944 u20 20) u84 84) u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1822,Z5589,Z1822,Z1822⟩,⟨Z2743,Z6444,Z2743,Z2743⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4224 u79 79) u103 103),Z7515,(R Z188 u84 84)⟩,⟨Z1193,(R (R (R Z5199 u20 20) u79 79) u84 84),Z1193,Z1193⟩,⟨(R u40 Z2055 40),Z5745,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u113 Z2921 113),(R Z6600 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z367 16),Z4528,(R Z7670 u88 88),(R u16 Z367 16)⟩,⟨Z1382,(R (R Z5298 u79 79) u107 107),Z1382,Z1382⟩,⟨(R u45 Z2306 45),Z6052,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3209,Z6841,Z3209,Z3209⟩⟩,⟨⟨Z573,(R (R Z4787 u20 20) u84 84),Z7783,Z573⟩,⟨(R u93 Z1531 93),(R (R (R Z5403 u20 20) u84 84) u107 107),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2515 113),Z6222,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3547,Z7085,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3878,Z7311,(R u1 Z40 1)⟩,⟨(R u29 Z1044 29),(R Z4973 u107 107),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1838,Z5636,Z1838,Z1838⟩,⟨Z2774,(R Z6482 u88 88),Z2774,Z2774⟩⟩,⟨⟨(R u14 Z256 14),(R (R Z4266 u20 20) u84 84),(R Z7538 u64 64),(R u14 Z256 14)⟩,⟨(R Z1222 u20 20),(R Z5223 u79 79),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2155,(R Z5803 u107 107),Z2155,Z2155⟩,⟨Z2992,Z6666,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z440 65),Z4596,Z7690,(R u65 Z440 65)⟩,⟨(R u60 Z1417 60),(R (R Z5328 u20 20) u84 84),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2328 109),Z6090,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3323,Z6869,Z3323,Z3323⟩⟩,⟨⟨Z605,Z4809,Z7833,Z605⟩,⟨Z1606,Z5445,Z1606,Z1606⟩,⟨(R u113 Z2549 113),Z6270,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3620,Z7128,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z87,(R Z4055 u79 79),Z7356,Z87⟩,⟨Z1114,Z4998,Z1114,Z1114⟩,⟨Z1968,Z5676,Z1968,Z1968⟩,⟨Z2797,Z6524,Z2797,Z2797⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4308 u20 20) u84 84),Z7595,(R Z299 u78 78)⟩,⟨Z1315,(R Z5247 u79 79),Z1315,Z1315⟩,⟨Z2186,Z5966,Z2186,Z2186⟩,⟨(R (R Z3049 u107 107) u124 124),Z6702,(R (R Z3049 u107 107) u124 124),(R (R Z3049 u107 107) u124 124)⟩⟩,⟨⟨Z500,(R Z4679 u107 107),Z7724,Z500⟩,⟨(R u29 Z1477 29),(R (R (R Z5353 u20 20) u84 84) u100 100),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2386 45),Z6132,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3390,Z6952,Z3390,Z3390⟩⟩,⟨⟨(R u16 (R u14 Z779 14) 16),Z4854,(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5511 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2586 49),Z6362,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3690,Z7168,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4116,(R Z7489 u88 88),(R u65 Z125 65)⟩,⟨Z1149,(R (R Z5030 u103 103) u107 107),Z1149,Z1149⟩,⟨(R u40 Z2032 40),(R Z5719 u107 107),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u40 Z2846 40),Z6564,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4444,(R Z7641 u88 88),(R (R Z351 u79 79) u103 103)⟩,⟨Z1353,(R (R (R Z5271 u79 79) u100 100) u107 107),Z1353,Z1353⟩,⟨Z2249,Z6010,Z2249,Z2249⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z6794 u88 88),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z531,Z4747,Z7751,Z531⟩,⟨(R u93 Z1498 93),(R (R (R (R Z5376 u20 20) u84 84) u100 100) u107 107),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2490 49),Z6170,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3489,Z7020,Z3489,Z3489⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4922 u79 79),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1761 u100 100),(R (R Z5543 u100 100) u103 103),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2626,(R Z6402 u88 88),Z2626,Z2626⟩,⟨Z3739,(R Z7235 u88 88),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3854,Z7281,(R u65 Z27 65)⟩,⟨(R Z957 u20 20),(R (R Z4950 u20 20) u84 84),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1826,Z5601,Z1826,Z1826⟩,⟨Z2752,(R Z6454 u88 88),Z2752,Z2752⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R (R Z4232 u79 79) u107 107),(R Z7521 u64 64),(R (R Z192 u84 84) u100 100)⟩,⟨(R Z1198 u88 88),(R (R (R Z5203 u20 20) u79 79) u84 84),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u45 Z2095 45),(R (R Z5763 u100 100) u103 103),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u113 Z2939 113),Z6636,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u40 (R u16 Z371 16) 40),Z4540,(R Z7675 u88 88),(R u40 (R u16 Z371 16) 40)⟩,⟨Z1394,(R Z5308 u79 79),Z1394,Z1394⟩,⟨(R u109 Z2315 109),Z6062,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6846,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z579,(R (R (R Z4791 u20 20) u84 84) u103 103),Z7789,Z579⟩,⟨Z1553,(R (R Z5410 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u113 Z2519 113),Z6238,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3570,Z7091,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,Z7317,(R u1 Z44 1)⟩,⟨(R u93 Z1077 93),Z4982,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1906 109),Z5654,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2779,(R (R Z6490 u64 64) u88 88),Z2779,Z2779⟩⟩,⟨⟨Z270,(R (R Z4280 u20 20) u84 84),Z7550,Z270⟩,⟨(R Z1227 u20 20),(R (R Z5229 u79 79) u107 107),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2162,(R (R Z5823 u103 103) u107 107),Z2162,Z2162⟩,⟨(R Z2996 u124 124),Z6674,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u65 Z452 65),Z4608,Z7698,(R u65 Z452 65)⟩,⟨(R u60 Z1429 60),(R (R (R Z5332 u20 20) u84 84) u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6102,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3337,Z6876,Z3337,Z3337⟩⟩,⟨⟨(R Z612 u80 80),Z4819,(R Z7839 u64 64),(R Z612 u80 80)⟩,⟨Z1639,Z5459,Z1639,Z1639⟩,⟨(R u113 Z2553 113),Z6278,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3637,Z7139,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4074,Z7367,(R u1 Z91 1)⟩,⟨Z1127,Z5008,Z1127,Z1127⟩,⟨(R Z1973 u104 104),(R Z5683 u103 103),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2810,Z6534,Z2810,Z2810⟩⟩,⟨⟨Z310,Z4336,(R Z7604 u64 64),Z310⟩,⟨Z1323,(R Z5254 u79 79),Z1323,Z1323⟩,⟨Z2198,Z5980,Z2198,Z2198⟩,⟨(R u60 Z3056 60),(R Z6719 u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z507 u78 78),Z4704,Z7730,(R Z507 u78 78)⟩,⟨(R u93 Z1486 93),(R (R Z5359 u20 20) u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6144,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3424,(R Z6975 u88 88),Z3424,Z3424⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4862 u100 100) u107 107),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1712,(R Z5522 u100 100),Z1712,Z1712⟩,⟨(R u49 Z2590 49),Z6376,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3708,(R Z7176 u88 88),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4199 u79 79),Z7494,(R u65 Z129 65)⟩,⟨Z1158,Z5038,Z1158,Z1158⟩,⟨(R u40 Z2036 40),(R Z5725 u103 103),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2853,Z6576,Z2853,Z2853⟩⟩,⟨⟨(R u16 Z355 16),Z4464,(R Z7647 u88 88),(R u16 Z355 16)⟩,⟨Z1357,(R (R Z5279 u79 79) u107 107),Z1357,Z1357⟩,⟨Z2255,Z6018,Z2255,Z2255⟩,⟨Z3158,Z6812,Z3158,Z3158⟩⟩,⟨⟨Z546,(R Z4770 u79 79),Z7757,Z546⟩,⟨(R u29 Z1502 29),(R (R Z5385 u20 20) u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2497 49),Z6184,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3498,Z7037,Z3498,Z3498⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4927 u79 79) u100 100),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1770,(R Z5551 u103 103),Z1770,Z1770⟩,⟨(R Z2651 u20 20),Z6412,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3767,Z7242,Z3767,Z3767⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3795,Z7254,(R u1 Z8 1)⟩,⟨(R Z907 u20 20),(R Z4932 u79 79),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),(R Z5562 u103 103),(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R (R (R Z2679 u84 84) u100 100) u124 124),Z6426,(R (R (R Z2679 u84 84) u100 100) u124 124),(R (R (R Z2679 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z163,(R Z4211 u79 79),(R Z7505 u88 88),Z163⟩,⟨Z1170,Z5052,Z1170,Z1170⟩,⟨(R u40 Z2042 40),(R Z5732 u107 107),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z2871,Z6586,Z2871,Z2871⟩⟩,⟨⟨(R u40 Z360 40),Z4494,(R Z7655 u88 88),(R u40 Z360 40)⟩,⟨Z1363,(R (R Z5287 u79 79) u103 103),Z1363,Z1363⟩,⟨Z2281,(R Z6028 u64 64),Z2281,Z2281⟩,⟨(R Z3183 u61 61),(R Z6827 u88 88),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R (R Z563 u79 79) u107 107),(R Z4777 u79 79),(R Z7767 u64 64),(R (R Z563 u79 79) u107 107)⟩,⟨(R u29 Z1507 29),(R (R (R Z5392 u20 20) u84 84) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2508 113),Z6194,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3506,Z7059,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,Z7290,(R u65 Z32 65)⟩,⟨Z980,(R Z4960 u107 107),Z980,Z980⟩,⟨(R u40 Z1831 40),(R Z5612 u100 100),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2763,(R Z6468 u88 88),Z2763,Z2763⟩⟩,⟨⟨(R u65 Z226 65),(R Z4248 u79 79),Z7528,(R u65 Z226 65)⟩,⟨Z1205,(R Z5210 u79 79),Z1205,Z1205⟩,⟨(R Z2133 u107 107),(R (R Z5774 u100 100) u107 107),(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨(R u60 Z2962 60),(R Z6652 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4557 u100 100) u103 103),(R Z7682 u88 88),(R (R Z402 u88 88) u104 104)⟩,⟨Z1408,(R (R (R Z5317 u20 20) u84 84) u100 100),Z1408,Z1408⟩,⟨(R u109 Z2320 109),Z6076,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3310,Z6852,Z3310,Z3310⟩⟩,⟨⟨Z585,(R (R Z4797 u20 20) u84 84),Z7819,Z585⟩,⟨(R u29 Z1567 29),Z5427,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2525 49),(R Z6248 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3589,(R Z7111 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3976,(R Z7334 u88 88),(R u65 Z65 65)⟩,⟨Z1096,Z4987,Z1096,Z1096⟩,⟨(R u40 Z1940 40),Z5661,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2784,Z6500,Z2784,Z2784⟩⟩,⟨⟨Z289,(R (R (R Z4290 u20 20) u84 84) u107 107),Z7559,Z289⟩,⟨(R u93 Z1287 93),(R Z5238 u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2176,(R Z5855 u107 107),Z2176,Z2176⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6684,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u14 Z472 14),(R Z4636 u103 103),(R Z7704 u64 64),(R u14 Z472 14)⟩,⟨Z1451,(R (R Z5341 u20 20) u84 84),Z1451,Z1451⟩,⟨(R u109 Z2357 109),Z6118,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3357,Z6897,Z3357,Z3357⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4830 u103 103),(R Z7845 u64 64),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5474,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2558 113),(R Z6292 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3645,Z7154,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4092 u103 103),Z7383,(R u1 Z102 1)⟩,⟨(R Z1142 u88 88),(R Z5017 u100 100),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u40 Z1982 40),Z5700,(R u40 Z1982 40),(R u40 Z1982 40)⟩,⟨(R Z2836 u103 103),Z6548,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z325,Z4356,(R Z7629 u64 64),Z325⟩,⟨Z1337,(R Z5261 u79 79),Z1337,Z1337⟩,⟨Z2212,Z5992,Z2212,Z2212⟩,⟨(R u60 Z3067 60),Z6755,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z512,Z4737,Z7736,Z512⟩,⟨(R u93 Z1491 93),(R (R (R Z5367 u20 20) u84 84) u107 107),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2467,Z6154,Z2467,Z2467⟩,⟨Z3458,Z6995,Z3458,Z3458⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),(R Z4876 u103 103),(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨Z1735,(R Z5532 u100 100),Z1735,Z1735⟩,⟨(R u113 Z2605 113),Z6386,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3719,(R Z7203 u88 88),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3813,Z7260,(R u65 Z20 65)⟩,⟨(R Z930 u84 84),(R (R Z4941 u20 20) u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u40 Z1819 40),(R Z5572 u107 107),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2713 113),Z6434,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z167 u20 20),(R Z4220 u79 79),(R Z7510 u88 88),(R Z167 u20 20)⟩,⟨Z1187,(R (R (R Z5196 u20 20) u79 79) u84 84),Z1187,Z1187⟩,⟨(R u40 Z2052 40),(R Z5738 u107 107),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R (R Z2891 u88 88) u104 104),Z6594,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u16 Z364 16),(R Z4516 u100 100),(R Z7667 u88 88),(R u16 Z364 16)⟩,⟨Z1374,(R Z5293 u79 79),Z1374,Z1374⟩,⟨(R u45 Z2297 45),Z6046,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3206,Z6832,Z3206,Z3206⟩⟩,⟨⟨Z567,(R (R Z4784 u20 20) u84 84),Z7779,Z567⟩,⟨(R u93 Z1527 93),(R (R Z5398 u20 20) u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2512 113),Z6212,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3543,Z7082,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,(R Z7308 u88 88),(R u1 Z37 1)⟩,⟨(R Z986 u84 84),(R Z4969 u100 100),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u40 Z1835 40),(R Z5627 u103 103),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2771,(R Z6476 u88 88),Z2771,Z2771⟩⟩,⟨⟨Z244,(R (R Z4260 u20 20) u84 84),Z7535,Z244⟩,⟨Z1215,(R Z5217 u79 79),Z1215,Z1215⟩,⟨Z2150,(R Z5792 u103 103),Z2150,Z2150⟩,⟨Z2989,Z6660,Z2989,Z2989⟩⟩,⟨⟨Z406,(R Z4583 u100 100),(R (R Z7686 u64 64) u88 88),Z406⟩,⟨Z1412,(R (R Z5322 u20 20) u84 84),Z1412,Z1412⟩,⟨(R u109 Z2324 109),Z6084,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3317,Z6863,Z3317,Z3317⟩⟩,⟨⟨Z599,Z4804,Z7828,Z599⟩,⟨(R u93 Z1581 93),(R Z5435 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2530 49),Z6260,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3596,Z7122,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4016,(R Z7341 u88 88),(R u65 Z69 65)⟩,⟨Z1108,(R Z4994 u103 103),Z1108,Z1108⟩,⟨Z1957,(R Z5670 u100 100),Z1957,Z1957⟩,⟨(R u63 Z2792 63),Z6516,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z296,(R (R Z4296 u20 20) u84 84),(R (R Z7577 u64 64) u88 88),Z296⟩,⟨Z1304,(R Z5242 u79 79),Z1304,Z1304⟩,⟨Z2183,Z5958,Z2183,Z2183⟩,⟨(R (R (R Z3046 u107 107) u124 124) u127 127),Z6696,(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R (R Z3046 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z489,Z4656,Z7720,Z489⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z5348 u20 20) u84 84),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2363 109),Z6126,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3375,(R Z6947 u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u16 Z729 16),Z4850,Z7849,(R u16 Z729 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5489,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2577 49),(R Z6356 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3675,Z7160,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4104,Z7393,(R u65 Z116 65)⟩,⟨Z1146,Z5025,Z1146,Z1146⟩,⟨Z1996,(R Z5715 u100 100),Z1996,Z1996⟩,⟨Z2840,Z6556,Z2840,Z2840⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4416,(R Z7637 u88 88),(R (R Z348 u79 79) u103 103)⟩,⟨Z1348,(R Z5266 u79 79),Z1348,Z1348⟩,⟨Z2243,Z6004,Z2243,Z2243⟩,⟨(R (R u60 Z3074 60) u64 64),Z6770,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z524,(R Z4743 u103 103),Z7748,Z524⟩,⟨(R u93 Z1495 93),(R (R (R Z5373 u20 20) u84 84) u100 100),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6164,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3465,(R Z7008 u64 64),Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4887,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1756,Z5537,Z1756,Z1756⟩,⟨(R u113 Z2615 113),Z6396,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3733,Z7208,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,Z7272,(R u65 Z24 65)⟩,⟨Z934,(R (R Z4945 u20 20) u84 84),Z934,Z934⟩,⟨(R u40 Z1823 40),(R Z5590 u103 103),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2748,(R Z6448 u64 64),Z2748,Z2748⟩⟩,⟨⟨(R Z189 u100 100),(R Z4227 u79 79),Z7516,(R Z189 u100 100)⟩,⟨(R Z1195 u88 88),(R (R (R (R Z5200 u20 20) u79 79) u84 84) u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u40 Z2056 40),(R (R Z5753 u100 100) u103 103),(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨(R u113 Z2927 113),Z6630,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u40 (R u16 Z368 16) 40),(R Z4531 u107 107),(R Z7671 u88 88),(R u40 (R u16 Z368 16) 40)⟩,⟨Z1383,(R (R Z5299 u79 79) u107 107),Z1383,Z1383⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R Z6054 u88 88),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6842,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4788 u20 20) u84 84),Z7784,(R u16 Z576 16)⟩,⟨(R u93 Z1533 93),(R (R (R Z5404 u20 20) u84 84) u107 107),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2516 113),Z6224,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3550,Z7086,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,Z7313,(R u1 Z41 1)⟩,⟨(R u29 Z1056 29),Z4975,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1871,(R Z5638 u107 107),Z1871,Z1871⟩,⟨Z2775,(R Z6484 u88 88),Z2775,Z2775⟩⟩,⟨⟨(R u14 Z261 14),(R (R Z4270 u20 20) u84 84),Z7546,(R u14 Z261 14)⟩,⟨(R Z1223 u20 20),(R Z5224 u79 79),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2156,Z5809,Z2156,Z2156⟩,⟨(R Z2993 u124 124),Z6668,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4599 u107 107),Z7691,(R u65 Z441 65)⟩,⟨(R u60 Z1420 60),(R (R Z5329 u20 20) u84 84),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6092,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3328,Z6872,Z3328,Z3328⟩⟩,⟨⟨Z606,Z4811,Z7835,Z606⟩,⟨(R u16 Z1620 16),Z5455,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u113 Z2550 113),Z6272,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3632,Z7131,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z88,(R Z4056 u79 79),Z7363,Z88⟩,⟨Z1117,(R Z5004 u103 103),Z1117,Z1117⟩,⟨Z1969,Z5678,Z1969,Z1969⟩,⟨(R u63 Z2801 63),Z6526,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z300,Z4314,Z7598,Z300⟩,⟨Z1317,(R Z5249 u79 79),Z1317,Z1317⟩,⟨Z2187,Z5974,Z2187,Z2187⟩,⟨(R (R (R Z3050 u107 107) u124 124) u127 127),Z6704,(R (R (R Z3050 u107 107) u124 124) u127 127),(R (R (R Z3050 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z501,(R Z4680 u107 107),Z7725,Z501⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R (R Z5355 u20 20) u84 84) u103 103),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u45 Z2393 45),Z6134,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3413,Z6953,Z3413,Z3413⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),Z4857,(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5513 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2587 49),Z6364,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3691,(R Z7169 u64 64),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4190 u20 20) u79 79) u84 84),Z7490,(R u65 Z126 65)⟩,⟨Z1153,(R Z5031 u103 103),Z1153,Z1153⟩,⟨(R u40 Z2033 40),Z5720,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2847,(R Z6566 u64 64),Z2847,Z2847⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4446 u107 107),(R Z7643 u88 88),(R (R Z352 u79 79) u103 103)⟩,⟨Z1354,(R (R Z5272 u79 79) u100 100),Z1354,Z1354⟩,⟨(R u60 Z2250 60),Z6012,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6797,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z533,Z4749,Z7754,Z533⟩,⟨(R u93 Z1499 93),(R (R (R Z5377 u20 20) u84 84) u100 100),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2491 49),Z6178,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3491,Z7029,Z3491,Z3491⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4923 u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1762 u100 100),(R Z5544 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2628,(R Z6404 u88 88),Z2628,Z2628⟩,⟨Z3741,Z7238,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3858,Z7284,(R u65 Z28 65)⟩,⟨(R Z959 u20 20),Z4953,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1827,Z5606,Z1827,Z1827⟩,⟨Z2754,(R Z6456 u88 88),Z2754,Z2754⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),(R Z4236 u79 79),Z7522,(R (R Z193 u84 84) u100 100)⟩,⟨(R Z1199 u88 88),(R (R (R Z5204 u20 20) u79 79) u84 84),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u45 Z2096 45),(R (R Z5764 u100 100) u103 103),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2942,Z6640,Z2942,Z2942⟩⟩,⟨⟨(R u40 Z372 40),(R Z4553 u100 100),(R Z7676 u88 88),(R u40 Z372 40)⟩,⟨Z1395,(R (R Z5313 u20 20) u84 84),Z1395,Z1395⟩,⟨(R u109 Z2316 109),Z6064,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z6847 u64 64),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z580,(R (R Z4792 u20 20) u84 84),(R Z7790 u64 64),Z580⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5413 u20 20) u84 84),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2521 113),Z6240,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3572,Z7092,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,Z7318,(R u1 Z45 1)⟩,⟨(R u93 Z1082 93),(R Z4983 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1920 u103 103),Z5656,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2780,(R (R Z6492 u64 64) u88 88),Z2780,Z2780⟩⟩,⟨⟨Z276,(R (R (R Z4282 u20 20) u84 84) u103 103),Z7552,Z276⟩,⟨Z1254,(R Z5230 u79 79),Z1254,Z1254⟩,⟨Z2164,(R (R Z5824 u103 103) u107 107),Z2164,Z2164⟩,⟨(R Z2998 u124 124),Z6676,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z455,Z4616,Z7699,Z455⟩,⟨(R u60 Z1432 60),(R (R (R Z5334 u20 20) u84 84) u107 107),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2337 45),Z6106,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3339,(R Z6877 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R Z613 u80 80),Z4822,Z7840,(R Z613 u80 80)⟩,⟨Z1645,(R Z5464 u100 100),Z1645,Z1645⟩,⟨(R u113 Z2554 113),Z6280,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3639,Z7140,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4080,Z7368,(R u1 Z92 1)⟩,⟨Z1128,Z5010,Z1128,Z1128⟩,⟨(R Z1974 u104 104),Z5688,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2817,Z6536,Z2817,Z2817⟩⟩,⟨⟨Z320,(R Z4338 u103 103),Z7614,Z320⟩,⟨Z1327,(R Z5256 u79 79),Z1327,Z1327⟩,⟨Z2199,(R Z5982 u88 88),Z2199,Z2199⟩,⟨(R u60 Z3060 60),Z6726,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z508 u78 78),Z4716,(R Z7731 u64 64),(R Z508 u78 78)⟩,⟨(R u93 Z1487 93),(R (R (R Z5363 u20 20) u84 84) u100 100),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2397 45),Z6146,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3427,(R Z6976 u88 88),Z3427,Z3427⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(R Z4863 u100 100),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨Z1723,(R Z5524 u103 103),Z1723,Z1723⟩,⟨(R u49 Z2591 49),Z6378,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3710,Z7179,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4203 u79 79),Z7495,(R u65 Z130 65)⟩,⟨Z1160,(R Z5042 u107 107),Z1160,Z1160⟩,⟨(R u40 Z2037 40),(R (R Z5726 u103 103) u107 107),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u40 Z2856 40),Z6578,(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨Z356,(R Z4474 u100 100),(R Z7648 u88 88),Z356⟩,⟨Z1358,(R Z5280 u79 79),Z1358,Z1358⟩,⟨(R u60 Z2256 60),Z6020,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z6819 u88 88),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R Z559 u79 79),(R Z4772 u79 79),(R Z7758 u64 64),(R Z559 u79 79)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z5386 u20 20) u84 84),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2498 49),(R Z6186 u88 88),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3500,Z7039,Z3500,Z3500⟩⟩,⟨⟨Z883,(R Z4928 u79 79),Z883,Z883⟩,⟨Z1788,Z5554,Z1788,Z1788⟩,⟨(R (R Z2675 u100 100) u124 124),Z6414,(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩,⟨Z3773,Z7243,Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3799,(R Z7256 u64 64),(R u1 Z12 1)⟩,⟨Z908,(R Z4933 u79 79),Z908,Z908⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5564 u103 103),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R (R (R Z2680 u84 84) u100 100) u124 124),Z6428,(R (R (R Z2680 u84 84) u100 100) u124 124),(R (R (R Z2680 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R Z164 u20 20),(R Z4212 u79 79),(R Z7506 u88 88),(R Z164 u20 20)⟩,⟨Z1172,(R (R (R Z5193 u20 20) u79 79) u84 84),Z1172,Z1172⟩,⟨(R u40 Z2043 40),Z5733,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨Z2877,Z6588,Z2877,Z2877⟩⟩,⟨⟨(R u16 Z361 16),Z4499,(R Z7656 u88 88),(R u16 Z361 16)⟩,⟨Z1368,(R (R Z5288 u79 79) u103 103),Z1368,Z1368⟩,⟨(R (R (R Z2292 u100 100) u107 107) u124 124),Z6030,(R (R (R Z2292 u100 100) u107 107) u124 124),(R (R (R Z2292 u100 100) u107 107) u124 124)⟩,⟨Z3195,(R (R Z6828 u64 64) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R (R Z564 u79 79) u107 107),(R Z4779 u79 79),Z7776,(R (R Z564 u79 79) u107 107)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R (R Z5393 u20 20) u84 84) u103 103),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2509 113),Z6196,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3527,Z7061,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R Z7291 u64 64),(R u65 Z34 65)⟩,⟨(R Z983 u84 84),Z4961,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1832,(R Z5613 u100 100),Z1832,Z1832⟩,⟨Z2764,(R Z6470 u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4254 u20 20) u84 84),Z7532,(R u65 Z227 65)⟩,⟨Z1209,(R Z5213 u79 79),Z1209,Z1209⟩,⟨Z2136,(R (R Z5775 u100 100) u107 107),Z2136,Z2136⟩,⟨Z2965,Z6654,Z2965,Z2965⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4560 u100 100) u103 103),(R Z7683 u88 88),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1409,(R (R Z5318 u20 20) u84 84),Z1409,Z1409⟩,⟨(R u109 Z2321 109),Z6078,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3311 u124 124) u127 127),Z6853,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨Z593,Z4799,Z7820,Z593⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5432,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2526 49),Z6254,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3591,(R Z7114 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3984 u79 79),(R Z7336 u88 88),(R u65 Z66 65)⟩,⟨Z1098,Z4989,Z1098,Z1098⟩,⟨Z1943,(R (R Z5664 u100 100) u103 103),Z1943,Z1943⟩,⟨Z2785,Z6508,Z2785,Z2785⟩⟩,⟨⟨Z292,(R (R (R Z4292 u20 20) u84 84) u107 107),(R Z7565 u64 64),Z292⟩,⟨(R u93 Z1292 93),(R (R Z5239 u79 79) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2177,(R Z5858 u107 107),Z2177,Z2177⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z6688 u64 64),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u14 Z478 14),(R Z4644 u103 103),Z7712,(R u14 Z478 14)⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R (R Z5342 u20 20) u84 84) u100 100),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2358 109),Z6120,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3359,Z6899,Z3359,Z3359⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4831,Z7846,(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5477,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2574,Z6350,Z2574,Z2574⟩,⟨Z3647,Z7155,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4096,Z7384,(R u1 Z103 1)⟩,⟨(R Z1143 u88 88),(R Z5019 u100 100),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u40 Z1983 40),(R (R Z5709 u100 100) u103 103),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R (R Z2837 u103 103) u127 127),Z6550,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z329,Z4364,(R Z7632 u64 64),Z329⟩,⟨Z1344,(R (R Z5262 u79 79) u107 107),Z1344,Z1344⟩,⟨Z2213,Z5994,Z2213,Z2213⟩,⟨(R u60 Z3068 60),Z6757,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z518,Z4739,Z7738,Z518⟩,⟨(R u93 Z1492 93),(R (R Z5368 u20 20) u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2473,Z6156,Z2473,Z2473⟩,⟨Z3460,Z6996,Z3460,Z3460⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),(R (R Z4877 u103 103) u107 107),(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨Z1736,Z5533,Z1736,Z1736⟩,⟨(R u113 Z2612 113),Z6388,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3722,Z7204,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3818,Z7262,(R u65 Z21 65)⟩,⟨(R Z931 u84 84),(R (R (R Z4942 u20 20) u84 84) u100 100),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1820,(R Z5573 u107 107),Z1820,Z1820⟩,⟨(R u113 Z2719 113),Z6436,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z172,(R (R Z4222 u79 79) u103 103),Z7512,Z172⟩,⟨Z1190,(R (R (R Z5197 u20 20) u79 79) u84 84),Z1190,Z1190⟩,⟨(R u40 Z2053 40),(R Z5739 u107 107),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R (R Z2892 u88 88) u104 104),Z6596,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z365,Z4520,(R Z7668 u88 88),Z365⟩,⟨Z1377,(R Z5294 u79 79),Z1377,Z1377⟩,⟨(R u45 Z2298 45),Z6048,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3207,Z6834,Z3207,Z3207⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4785 u20 20) u84 84),Z7780,(R u16 Z570 16)⟩,⟨(R u93 Z1528 93),(R (R Z5399 u20 20) u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2513 113),Z6214,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3545,(R Z7083 u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3876,Z7309,(R u1 Z38 1)⟩,⟨Z988,Z4970,Z988,Z988⟩,⟨(R u40 Z1836 40),(R Z5630 u103 103),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2772,(R Z6478 u88 88),Z2772,Z2772⟩⟩,⟨⟨Z247,(R (R Z4262 u20 20) u84 84),Z7536,Z247⟩,⟨Z1216,(R Z5218 u79 79),Z1216,Z1216⟩,⟨Z2151,(R Z5796 u107 107),Z2151,Z2151⟩,⟨Z2990,Z6662,Z2990,Z2990⟩⟩,⟨⟨(R u1 Z408 1),(R Z4590 u103 103),(R (R Z7687 u64 64) u88 88),(R u1 Z408 1)⟩,⟨Z1413,(R (R Z5323 u20 20) u84 84),Z1413,Z1413⟩,⟨(R u109 Z2325 109),Z6086,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3319,Z6864,Z3319,Z3319⟩⟩,⟨⟨Z600,(R Z4805 u103 103),Z7830,Z600⟩,⟨(R u93 Z1590 93),Z5436,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2531 49),Z6266,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3613,Z7124,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4020 u103 103),Z7344,(R u65 Z70 65)⟩,⟨Z1109,(R Z4996 u107 107),Z1109,Z1109⟩,⟨Z1960,Z5673,Z1960,Z1960⟩,⟨(R u63 Z2795 63),Z6520,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4298 u20 20) u84 84),Z7579,(R Z297 u78 78)⟩,⟨Z1307,(R Z5243 u79 79),Z1307,Z1307⟩,⟨Z2184,Z5960,Z2184,Z2184⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6698 u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z495,Z4659,Z7721,Z495⟩,⟨(R u29 Z1468 29),(R (R Z5350 u20 20) u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2382,Z6128,Z2382,Z2382⟩,⟨Z3382,Z6949,Z3382,Z3382⟩⟩,⟨⟨(R Z750 u13 13),(R Z4851 u103 103),(R Z7851 u64 64),(R Z750 u13 13)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5494 u107 107),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2578 49),Z6358,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3684,Z7165,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4107,Z7395,(R u65 Z117 65)⟩,⟨(R Z1147 u88 88),Z5027,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2003,(R Z5717 u103 103),Z2003,Z2003⟩,⟨(R u40 Z2843 40),Z6560,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R Z349 u103 103),Z4422,(R Z7639 u88 88),(R Z349 u103 103)⟩,⟨Z1349,(R (R (R Z5269 u79 79) u100 100) u103 103),Z1349,Z1349⟩,⟨(R u60 Z2245 60),Z6006,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R u60 Z3075 60) u64 64),Z6774,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z525,Z4744,Z7749,Z525⟩,⟨(R u93 Z1496 93),(R (R (R (R Z5374 u20 20) u84 84) u100 100) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6166 u64 64),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3469,Z7016,Z3469,Z3469⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4899,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1759 u100 100),Z5538,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2616 113),(R Z6398 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3735,Z7209,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3825,Z7275,(R u65 Z25 65)⟩,⟨Z936,(R (R (R Z4946 u20 20) u84 84) u107 107),Z936,Z936⟩,⟨(R u40 Z1824 40),Z5593,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2749,(R Z6450 u88 88),Z2749,Z2749⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z4228 u79 79),Z7517,(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1196 u88 88),(R (R (R Z5201 u20 20) u79 79) u84 84),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2083,(R Z5757 u100 100),Z2083,Z2083⟩,⟨(R u113 Z2933 113),Z6632,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u40 Z369 40),(R Z4532 u107 107),(R Z7673 u88 88),(R u40 Z369 40)⟩,⟨Z1388,(R (R Z5301 u79 79) u107 107),Z1388,Z1388⟩,⟨(R u109 Z2313 109),(R Z6056 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6843,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 Z577 16),(R (R (R Z4789 u20 20) u84 84) u100 100),Z7785,(R u16 Z577 16)⟩,⟨(R u93 Z1535 93),(R (R (R Z5406 u20 20) u84 84) u107 107),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2517 113),(R Z6230 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3563,Z7088,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,Z7314,(R u1 Z42 1)⟩,⟨(R u93 Z1070 93),Z4977,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z1873 45),Z5645,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2776,(R Z6486 u88 88),Z2776,Z2776⟩⟩,⟨⟨(R u14 Z262 14),(R (R Z4272 u20 20) u84 84),Z7547,(R u14 Z262 14)⟩,⟨(R Z1224 u20 20),(R (R Z5227 u79 79) u103 103),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2157,(R Z5818 u103 103),Z2157,Z2157⟩,⟨(R Z2994 u124 124),(R Z6670 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4600 u107 107),Z7694,(R u65 Z446 65)⟩,⟨(R u60 Z1423 60),(R (R (R Z5330 u20 20) u84 84) u100 100),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2334 45),Z6094,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3333,(R Z6873 u64 64),Z3333,Z3333⟩⟩,⟨⟨Z607,Z4814,(R Z7836 u64 64),Z607⟩,⟨(R u16 Z1623 16),(R Z5456 u103 103),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2551 113),Z6274,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3633,Z7135,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4058 u20 20) u84 84),Z7364,(R u1 Z89 1)⟩,⟨Z1119,(R Z5006 u107 107),Z1119,Z1119⟩,⟨(R Z1971 u104 104),(R (R Z5681 u103 103) u107 107),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u63 Z2804 63),Z6528,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z308,Z4318,Z7599,Z308⟩,⟨Z1321,(R (R Z5252 u79 79) u107 107),Z1321,Z1321⟩,⟨Z2188,Z5976,Z2188,Z2188⟩,⟨(R u60 Z3054 60),(R Z6708 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z505,(R Z4687 u107 107),Z7727,Z505⟩,⟨(R u93 Z1484 93),(R (R (R Z5357 u20 20) u84 84) u107 107),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6136,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3417,(R Z6972 u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u16 (R u14 Z781 14) 16),(R Z4859 u100 100),(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5516,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2588 49),Z6366,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3696,(R Z7172 u64 64),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4192 u20 20) u79 79) u84 84),Z7491,(R u65 Z127 65)⟩,⟨Z1154,(R Z5032 u103 103),Z1154,Z1154⟩,⟨(R u40 Z2034 40),Z5721,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u40 Z2850 40),(R Z6568 u64 64),(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨Z353,(R Z4448 u107 107),(R Z7645 u88 88),Z353⟩,⟨Z1355,(R (R Z5273 u79 79) u100 100),Z1355,Z1355⟩,⟨Z2251,Z6014,Z2251,Z2251⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6809,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z536,(R (R (R Z4768 u20 20) u79 79) u84 84),Z7755,Z536⟩,⟨Z1500,(R (R (R Z5378 u20 20) u84 84) u100 100),Z1500,Z1500⟩,⟨(R u49 Z2494 49),Z6180,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3495,(R Z7030 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4924 u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1763,(R Z5547 u100 100),Z1763,Z1763⟩,⟨(R u60 Z2642 60),Z6408,(R u60 Z2642 60),(R u60 Z2642 60)⟩,⟨Z3756,Z7239,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3859,Z7285,(R u65 Z29 65)⟩,⟨(R Z960 u20 20),(R Z4956 u100 100),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1828,(R Z5608 u100 100),Z1828,Z1828⟩,⟨Z2756,(R Z6458 u88 88),Z2756,Z2756⟩⟩,⟨⟨(R u1 Z195 1),(R Z4239 u79 79),Z7524,(R u1 Z195 1)⟩,⟨Z1200,(R (R (R Z5206 u20 20) u79 79) u84 84),Z1200,Z1200⟩,⟨(R u109 Z2115 109),(R (R Z5766 u100 100) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2946,Z6644,Z2946,Z2946⟩⟩,⟨⟨(R u40 (R u16 Z373 16) 40),(R Z4554 u100 100),(R (R Z7677 u64 64) u88 88),(R u40 (R u16 Z373 16) 40)⟩,⟨Z1396,(R (R Z5314 u20 20) u84 84),Z1396,Z1396⟩,⟨(R u109 Z2317 109),Z6066,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3304,Z6849,Z3304,Z3304⟩⟩,⟨⟨(R u16 Z582 16),(R (R (R Z4793 u20 20) u84 84) u107 107),Z7794,(R u16 Z582 16)⟩,⟨(R u29 Z1564 29),Z5420,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2522,Z6242,Z2522,Z2522⟩,⟨Z3574,Z7093,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3884,(R Z7320 u88 88),(R u65 Z62 65)⟩,⟨(R u93 Z1083 93),Z4984,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1924,(R Z5657 u107 107),Z1924,Z1924⟩,⟨Z2781,Z6494,Z2781,Z2781⟩⟩,⟨⟨Z277,(R (R (R Z4284 u20 20) u84 84) u103 103),Z7554,Z277⟩,⟨(R u29 Z1255 29),(R Z5231 u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2166,(R Z5839 u107 107),Z2166,Z2166⟩,⟨Z2999,Z6678,Z2999,Z2999⟩⟩,⟨⟨Z459,(R Z4624 u103 103),Z7700,Z459⟩,⟨Z1440,(R (R Z5335 u20 20) u84 84),Z1440,Z1440⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6108,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3351,(R Z6882 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R Z614 u80 80),Z4824,(R Z7841 u64 64),(R Z614 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5465 u100 100) u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2555 113),Z6282,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3641,Z7142,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4083 u100 100),(R Z7369 u64 64),(R u1 Z99 1)⟩,⟨Z1138,(R (R Z5013 u100 100) u103 103),Z1138,Z1138⟩,⟨Z1975,Z5689,Z1975,Z1975⟩,⟨Z2820,Z6542,Z2820,Z2820⟩⟩,⟨⟨Z321,(R Z4346 u107 107),Z7616,Z321⟩,⟨Z1330,(R (R Z5258 u79 79) u100 100),Z1330,Z1330⟩,⟨Z2204,(R Z5984 u88 88),Z2204,Z2204⟩,⟨(R u60 Z3061 60),(R Z6747 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z509,(R Z4734 u79 79),(R Z7732 u64 64),Z509⟩,⟨(R u93 Z1488 93),(R (R Z5364 u20 20) u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6148,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3452,(R Z6979 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),(R Z4868 u103 103),(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨Z1727,(R Z5526 u107 107),Z1727,Z1727⟩,⟨(R u113 Z2602 113),Z6380,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3715,Z7182,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z139,(R Z4204 u79 79),(R Z7501 u88 88),Z139⟩,⟨Z1161,(R Z5043 u107 107),Z1161,Z1161⟩,⟨(R u40 Z2038 40),(R Z5727 u103 103),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u40 Z2859 40),Z6580,(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R u40 Z357 40),(R Z4482 u103 103),(R Z7650 u88 88),(R u40 Z357 40)⟩,⟨Z1359,(R Z5281 u79 79),Z1359,Z1359⟩,⟨(R u60 Z2258 60),Z6022,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z6820 u88 88),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z560 u79 79) u107 107),(R Z4773 u79 79),Z7761,(R (R Z560 u79 79) u107 107)⟩,⟨(R u29 Z1504 29),(R (R Z5388 u20 20) u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2505 49),(R Z6188 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3501,Z7054,Z3501,Z3501⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4929 u79 79) u103 103),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1789,Z5555,Z1789,Z1789⟩,⟨(R (R Z2676 u84 84) u124 124),Z6416,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,⟨Z3774,Z7248,Z3774,Z3774⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3800,Z7258,(R u1 Z18 1)⟩,⟨Z926,(R Z4935 u79 79),Z926,Z926⟩,⟨(R (R Z1815 u100 100) u107 107),Z5567,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u49 Z2682 49),Z6430,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z165 u20 20),(R (R Z4215 u79 79) u100 100),(R Z7508 u88 88),(R Z165 u20 20)⟩,⟨Z1174,(R (R (R Z5194 u20 20) u79 79) u84 84),Z1174,Z1174⟩,⟨(R u40 Z2046 40),Z5734,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R (R Z2889 u88 88) u104 104),Z6590,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u40 (R u16 Z362 16) 40),Z4506,(R Z7658 u88 88),(R u40 (R u16 Z362 16) 40)⟩,⟨Z1369,(R (R Z5290 u79 79) u103 103),Z1369,Z1369⟩,⟨(R (R (R Z2293 u100 100) u107 107) u124 124),Z6034,(R (R (R Z2293 u100 100) u107 107) u124 124),(R (R (R Z2293 u100 100) u107 107) u124 124)⟩,⟨Z3198,Z6829,Z3198,Z3198⟩⟩,⟨⟨Z565,(R Z4780 u79 79),Z7777,Z565⟩,⟨(R u29 Z1509 29),(R (R (R Z5395 u20 20) u84 84) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2510 113),Z6198,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3531,Z7064,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z35,Z3873,(R Z7292 u64 64),Z35⟩,⟨(R Z984 u84 84),Z4962,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1833,(R Z5615 u100 100),Z1833,Z1833⟩,⟨Z2769,(R Z6472 u88 88),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4256 u20 20) u84 84),Z7533,(R u65 Z232 65)⟩,⟨Z1210,(R Z5215 u79 79),Z1210,Z1210⟩,⟨Z2145,(R (R Z5777 u100 100) u107 107),Z2145,Z2145⟩,⟨Z2979,Z6656,Z2979,Z2979⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4567 u100 100) u107 107),(R (R Z7684 u64 64) u88 88),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1410,(R (R (R Z5319 u20 20) u84 84) u103 103),Z1410,Z1410⟩,⟨(R u109 Z2322 109),Z6080,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3312 u124 124) u127 127),Z6854,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨Z594,Z4802,Z7821,Z594⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5433 u100 100),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2528 49),Z6256,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3593,(R (R Z7117 u64 64) u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3986 u20 20) u84 84),(R Z7337 u88 88),(R u65 Z67 65)⟩,⟨Z1106,(R Z4992 u100 100),Z1106,Z1106⟩,⟨Z1949,(R (R Z5666 u100 100) u107 107),Z1949,Z1949⟩,⟨Z2786,Z6512,Z2786,Z2786⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4294 u20 20) u84 84),(R Z7571 u88 88),(R Z294 u78 78)⟩,⟨(R u93 Z1293 93),(R Z5240 u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2178,Z5954,Z2178,Z2178⟩,⟨(R u60 Z3009 60),Z6690,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z483,(R Z4651 u107 107),Z7715,Z483⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z5345 u20 20) u84 84),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2360 109),(R Z6122 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3368,(R Z6916 u64 64),Z3368,Z3368⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z4836,(R Z7847 u64 64),(R u16 (R u14 Z682 14) 16)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5479,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2575,Z6352,Z2575,Z2575⟩,⟨Z3649,Z7156,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4099 u107 107),Z7386,(R u1 Z104 1)⟩,⟨(R Z1144 u88 88),(R Z5021 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u40 Z1984 40),(R Z5712 u100 100),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R (R Z2838 u103 103) u127 127),Z6552,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z332,Z4388,(R Z7634 u88 88),Z332⟩,⟨Z1346,(R Z5263 u79 79),Z1346,Z1346⟩,⟨Z2214,Z5996,Z2214,Z2214⟩,⟨(R u60 Z3072 60),Z6759,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z519,Z4740,Z7739,Z519⟩,⟨(R u93 Z1493 93),(R (R Z5369 u20 20) u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2482 u104 104),Z6158,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3462,Z7002,Z3462,Z3462⟩⟩,⟨⟨(R u16 Z794 16),(R Z4879 u103 103),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1737,(R Z5534 u103 103),Z1737,Z1737⟩,⟨(R u113 Z2613 113),Z6392,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3724,Z7205,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3820,Z7263,(R u65 Z22 65)⟩,⟨(R Z932 u84 84),(R (R Z4943 u20 20) u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1821,Z5579,Z1821,Z1821⟩,⟨Z2734,Z6442,Z2734,Z2734⟩⟩,⟨⟨Z178,(R (R Z4223 u79 79) u103 103),Z7513,Z178⟩,⟨Z1192,(R (R (R (R Z5198 u20 20) u79 79) u84 84) u100 100),Z1192,Z1192⟩,⟨(R u40 Z2054 40),(R Z5741 u107 107),(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R u49 Z2895 49),(R Z6598 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4524 u103 103),(R Z7669 u88 88),(R u40 Z366 40)⟩,⟨Z1380,(R Z5296 u79 79),Z1380,Z1380⟩,⟨(R u45 Z2302 45),Z6050,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3208,Z6839,Z3208,Z3208⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z4786 u20 20) u84 84),Z7782,(R u16 Z571 16)⟩,⟨(R u93 Z1530 93),(R (R Z5401 u20 20) u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2514 113),Z6218,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3546,Z7084,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3877,Z7310,(R u1 Z39 1)⟩,⟨Z1042,(R Z4971 u103 103),Z1042,Z1042⟩,⟨(R u40 Z1837 40),Z5633,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2773,(R Z6480 u88 88),Z2773,Z2773⟩⟩,⟨⟨(R u14 Z255 14),(R (R Z4265 u20 20) u84 84),Z7537,(R u14 Z255 14)⟩,⟨Z1217,(R Z5220 u79 79),Z1217,Z1217⟩,⟨Z2154,(R Z5802 u107 107),Z2154,Z2154⟩,⟨Z2991,Z6664,Z2991,Z2991⟩⟩,⟨⟨(R u65 Z434 65),(R Z4592 u103 103),Z7688,(R u65 Z434 65)⟩,⟨Z1416,(R (R Z5325 u20 20) u84 84),Z1416,Z1416⟩,⟨(R u109 Z2326 109),Z6088,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3320,Z6865,Z3320,Z3320⟩⟩,⟨⟨Z601,Z4808,(R Z7832 u64 64),Z601⟩,⟨(R (R Z1604 u79 79) u127 127),Z5441,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u49 Z2532 49),Z6268,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3619,Z7125,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4028 u107 107),Z7353,(R u65 Z71 65)⟩,⟨Z1111,Z4997,Z1111,Z1111⟩,⟨Z1967,(R Z5674 u107 107),Z1967,Z1967⟩,⟨(R u63 Z2796 63),Z6522,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4306 u20 20) u84 84),Z7585,(R Z298 u78 78)⟩,⟨Z1310,(R Z5245 u79 79),Z1310,Z1310⟩,⟨Z2185,Z5962,Z2185,Z2185⟩,⟨(R (R (R Z3048 u107 107) u124 124) u127 127),(R Z6700 u64 64),(R (R (R Z3048 u107 107) u124 124) u127 127),(R (R (R Z3048 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z499,Z4668,(R Z7722 u64 64),Z499⟩,⟨(R u29 Z1474 29),(R (R Z5352 u20 20) u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6130,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3385,Z6950,Z3385,Z3385⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),Z4852,(R Z7852 u64 64),(R u16 (R u14 Z778 14) 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5501,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2579 49),Z6360,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3689,Z7167,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4108,(R Z7397 u64 64),(R u65 Z118 65)⟩,⟨Z1148,(R Z5029 u103 103),Z1148,Z1148⟩,⟨(R u40 Z2031 40),Z5718,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2844,Z6562,Z2844,Z2844⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R Z4438 u103 103),(R Z7640 u88 88),(R (R Z350 u79 79) u103 103)⟩,⟨Z1350,(R (R Z5270 u79 79) u100 100),Z1350,Z1350⟩,⟨Z2246,Z6008,Z2246,Z2246⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z6778 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z528,Z4746,Z7750,Z528⟩,⟨(R u93 Z1497 93),(R (R (R Z5375 u20 20) u84 84) u100 100),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6168 u64 64),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3488,Z7017,Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4921 u20 20) u79 79) u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1760 u100 100),Z5540,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2617 113),(R Z6400 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3737,(R Z7232 u88 88),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,Z7278,(R u65 Z26 65)⟩,⟨Z953,(R (R Z4947 u20 20) u84 84),Z953,Z953⟩,⟨(R u40 Z1825 40),(R Z5598 u100 100),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2750,(R Z6452 u88 88),Z2750,Z2750⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z4231 u79 79) u107 107),Z7518,(R (R Z191 u84 84) u100 100)⟩,⟨(R Z1197 u88 88),(R (R (R (R Z5202 u20 20) u79 79) u84 84) u107 107),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z2084 45),(R (R (R Z5762 u100 100) u103 103) u107 107),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2934 113),Z6634,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z370 16),Z4536,(R Z7674 u88 88),(R u16 Z370 16)⟩,⟨Z1391,(R Z5305 u79 79),Z1391,Z1391⟩,⟨(R u109 Z2314 109),Z6058,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6845,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 Z578 16),(R (R Z4790 u20 20) u84 84),(R Z7786 u64 64),(R u16 Z578 16)⟩,⟨(R Z1552 u78 78),(R (R Z5408 u20 20) u84 84),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2518 113),(R Z6232 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3566,Z7089,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,Z7316,(R u1 Z43 1)⟩,⟨(R u93 Z1076 93),(R Z4981 u100 100),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1905 109),(R Z5653 u100 100),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2778,(R Z6488 u88 88),Z2778,Z2778⟩⟩,⟨⟨(R u14 Z267 14),(R (R (R Z4274 u20 20) u84 84) u100 100),Z7548,(R u14 Z267 14)⟩,⟨(R Z1226 u20 20),(R Z5228 u79 79),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2159,(R Z5819 u103 103),Z2159,Z2159⟩,⟨(R Z2995 u124 124),(R Z6672 u64 64),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4604,Z7695,(R u65 Z447 65)⟩,⟨(R u60 Z1426 60),(R (R Z5331 u20 20) u84 84),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2335 45),Z6096,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3335,Z6875,Z3335,Z3335⟩⟩,⟨⟨Z611,(R Z4818 u103 103),Z7838,Z611⟩,⟨(R Z1628 u64 64),(R Z5458 u107 107),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2552 113),Z6276,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3635,Z7138,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4064,Z7365,(R u1 Z90 1)⟩,⟨Z1120,Z5007,Z1120,Z1120⟩,⟨(R Z1972 u104 104),(R Z5682 u103 103),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u63 Z2807 63),(R Z6532 u64 64),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z309,Z4334,Z7603,Z309⟩,⟨Z1322,(R Z5253 u79 79),Z1322,Z1322⟩,⟨Z2197,Z5978,Z2197,Z2197⟩,⟨(R u60 Z3055 60),(R Z6712 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4688 u107 107),Z7728,(R Z506 u78 78)⟩,⟨(R u93 Z1485 93),(R (R Z5358 u20 20) u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2395 45),Z6142,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3422,(R Z6973 u88 88),Z3422,Z3422⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4860 u100 100) u103 103),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5521,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2589 49),Z6368,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3707,Z7174,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4198 u79 79),Z7492,(R u65 Z128 65)⟩,⟨Z1155,(R Z5034 u103 103),Z1155,Z1155⟩,⟨(R u40 Z2035 40),Z5723,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u40 Z2852 40),Z6574,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨Z354,Z4455,(R Z7646 u88 88),Z354⟩,⟨Z1356,(R (R Z5277 u79 79) u103 103),Z1356,Z1356⟩,⟨(R u60 Z2252 60),Z6016,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6811,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z541,(R Z4769 u79 79),Z7756,Z541⟩,⟨(R u29 Z1501 29),(R (R (R Z5380 u20 20) u84 84) u100 100),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2495 49),Z6182,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3496,Z7032,Z3496,Z3496⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4926 u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1765,(R Z5549 u100 100),Z1765,Z1765⟩,⟨(R u60 Z2645 60),Z6410,(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3763,Z7241,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3860,(R Z7286 u64 64),(R u65 Z30 65)⟩,⟨Z962,Z4957,Z962,Z962⟩,⟨(R u40 Z1829 40),(R (R Z5609 u100 100) u103 103),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2757,(R Z6460 u88 88),Z2757,Z2757⟩⟩,⟨⟨(R Z218 u13 13),(R Z4240 u79 79),Z7525,(R Z218 u13 13)⟩,⟨Z1203,(R Z5208 u79 79),Z1203,Z1203⟩,⟨(R u109 Z2116 109),(R Z5770 u100 100),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z2958 60),Z6646,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z380,(R Z4555 u100 100),(R Z7678 u88 88),Z380⟩,⟨Z1406,(R (R Z5315 u20 20) u84 84),Z1406,Z1406⟩,⟨(R u109 Z2318 109),Z6068,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3305,Z6850,Z3305,Z3305⟩⟩,⟨⟨(R u16 Z583 16),(R (R Z4794 u20 20) u84 84),(R Z7796 u64 64),(R u16 Z583 16)⟩,⟨(R u29 Z1565 29),Z5422,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2523 49),Z6244,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3575,Z7100,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3885,Z7328,(R u65 Z63 65)⟩,⟨Z1091,(R Z4985 u107 107),Z1091,Z1091⟩,⟨(R u40 Z1936 40),Z5658,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2782,Z6496,Z2782,Z2782⟩⟩,⟨⟨Z285,(R (R Z4286 u20 20) u84 84),Z7555,Z285⟩,⟨(R u93 Z1281 93),(R Z5233 u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2170,Z5845,Z2170,Z2170⟩,⟨(R u63 (R u60 Z3000 60) 63),Z6680,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u14 Z466 14),(R (R Z4627 u103 103) u107 107),Z7702,(R u14 Z466 14)⟩,⟨Z1442,(R (R Z5336 u20 20) u84 84),Z1442,Z1442⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6114,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3352,Z6887,Z3352,Z3352⟩⟩,⟨⟨(R Z616 u80 80),Z4827,(R Z7842 u64 64),(R Z616 u80 80)⟩,⟨(R Z1654 u88 88),(R Z5469 u100 100),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2556 113),Z6286,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3642,Z7143,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4088,Z7377,(R u1 Z100 1)⟩,⟨Z1139,(R (R Z5015 u100 100) u107 107),Z1139,Z1139⟩,⟨(R Z1976 u104 104),(R Z5693 u107 107),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2834 u103 103) u127 127),Z6544,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z322,Z4350,Z7618,Z322⟩,⟨Z1333,(R Z5259 u79 79),Z1333,Z1333⟩,⟨Z2209,Z5988,Z2209,Z2209⟩,⟨(R u60 Z3062 60),Z6753,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4735 u20 20) u84 84),Z7734,(R Z510 u78 78)⟩,⟨(R u93 Z1489 93),(R (R (R Z5365 u20 20) u84 84) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2435,Z6150,Z2435,Z2435⟩,⟨Z3454,Z6992,Z3454,Z3454⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),Z4872,(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨Z1733,Z5527,Z1733,Z1733⟩,⟨(R u113 Z2603 113),Z6382,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3716,Z7183,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z141,(R Z4207 u79 79),(R Z7502 u88 88),Z141⟩,⟨Z1165,(R Z5045 u107 107),Z1165,Z1165⟩,⟨(R u40 Z2040 40),(R Z5728 u103 103),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2867,Z6582,Z2867,Z2867⟩⟩,⟨⟨(R u16 Z358 16),(R Z4490 u107 107),(R Z7653 u88 88),(R u16 Z358 16)⟩,⟨Z1360,(R Z5283 u79 79),Z1360,Z1360⟩,⟨(R u60 Z2262 60),Z6024,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z6822 u88 88),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z561 u79 79) u107 107),(R Z4775 u79 79),(R Z7762 u64 64),(R (R Z561 u79 79) u107 107)⟩,⟨(R u29 Z1505 29),(R (R (R Z5390 u20 20) u84 84) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2506 113),Z6190,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3503,Z7055,Z3503,Z3503⟩⟩,⟨⟨(R Z905 u20 20),(R Z4930 u79 79),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1791,(R (R Z5560 u103 103) u107 107),Z1791,Z1791⟩,⟨(R (R Z2677 u84 84) u100 100),Z6422,(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩,⟨Z3793,Z7250,Z3793,Z3793⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32424 ok32424)
