import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s17400 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 963865986225324078) (lf 286739) (lf 286739)) (lf 90068884478223274941366282) (lf 16443613413) (lf 1597536)) (node (node (lf 13624270987) (lf 14362083414) (lf 13624270987) (lf 13624270987)) (lf 31339772796951) (lf 16443547861) (lf 702645111196188696)) (node (lf 114358941237384) (lf 8412634141899923931268) (lf 3277107) (lf 7527055294175667142684)) (node (lf 1261038683667218452) (lf 16309199059) (lf 3473789) (lf 7896125284738862252062))) (node (node (node (lf 10000343173) (lf 963882482523619404) (lf 10000343173) (lf 10000343173)) (lf 1062952877763674252) (lf 16577781959) (lf 702640711002193936)) (node (node (lf 112711552835723) (lf 107761669537806) (lf 112711552835723) (lf 112711552835723)) (lf 101717107974297) (lf 16577781943) (lf 774702707247513624)) (node (lf 86321931657363) (lf 5436416071) (lf 3162443) (lf 819740900531290140)) (node (lf 120958896808084) (lf 1098995421161226388) (lf 819738698689306648) (lf 98967590010924))) (node (node (node (lf 11208302727) (lf 109963377180726) (lf 11208302727) (lf 11208302727)) (lf 1071961176664260750) (lf 7315693613) (lf 95667175669776)) (node (node (lf 7527046286980976582788) (lf 129755526299716) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 104466222563498) (lf 3227907) (lf 10201071640)) (node (lf 7822122132367603810436) (lf 15772262603) (lf 3162467) (lf 6715389548831227346974)) (node (lf 1351843) (lf 1827027) (lf 918828887084204067) (lf 116559775957036))) (node (node (node (lf 84122371432581) (lf 14362001472) (lf 84122371432581) (lf 84122371432581)) (lf 99517816152213) (lf 131407344877742) (lf 954842291477413904)) (node (lf 783713206245908618) (lf 614467) (lf 3375389) (lf 711654507326717980)) (node (lf 100615582834823) (lf 8707854107422429315212) (lf 3342703) (lf 918833290633904158)) (node (lf 10847144907794593103878) (lf 1990885) (lf 117659824472099) (lf 11677466670)))) (node (node (node (node (lf 1204357) (lf 12215287862) (lf 1204357) (lf 1204357)) (lf 11745452171) (lf 16443547813) (lf 5829855753602429288464)) (node (node (lf 24740957888523) (lf 114358336749576) (lf 24740957888523) (lf 24740957888523)) (lf 135802102669479) (lf 1103514964915290292) (lf 6715326495137909162008)) (node (lf 3422740499) (lf 12027736542807803314182) (lf 3391803) (lf 783712103512260636)) (node (lf 828746454143238280) (lf 1744981) (lf 3383707) (lf 10604232734))) (node (node (node (lf 11074117765) (lf 14362771542) (lf 11074117765) (lf 11074117765)) (lf 3154468879) (lf 197918938923080) (lf 810734804009205776)) (node (node (lf 95118293082253) (lf 130851414065166) (lf 95118293082253) (lf 95118293082253)) (lf 12416639129) (lf 2007225) (lf 7822203197156533583896)) (node (lf 117108525670547) (lf 5436416009) (lf 3391829) (lf 10469507100)) (node (lf 19193389078) (lf 65426781003799) (lf 98966986522652) (lf 100067101294636))) (node (node (node (lf 13355835527) (lf 918834387998048310) (lf 13355835527) (lf 13355835527)) (lf 4362461201) (lf 15906726061) (lf 12080775184)) (node (node (lf 25840603766799) (lf 130855172161606) (lf 25840603766799) (lf 25840603766799)) (lf 4094009373) (lf 3514795) (lf 83571339952152)) (node (lf 30238650343447) (lf 59928551710789) (lf 3309923) (lf 774706003769131038)) (node (lf 10773348923200854310916) (lf 14832804045) (lf 107213927465004) (lf 954857687458938924))) (node (node (node (lf 110511187370117) (lf 8456503360) (lf 110511187370117) (lf 110511187370117)) (lf 103916265447573) (lf 15973843152) (lf 918813497277120528)) (node (lf 1140973581) (lf 1663171) (lf 3359007) (lf 711654511487467548)) (node (lf 118208171532435) (lf 44535388905489) (lf 3162487) (lf 819741997895434270)) (node (lf 12282290311) (lf 1892547) (lf 107214598553654) (lf 900815589428756526)))) (node (node (node (node (lf 1335431) (lf 109963242963008) (lf 1335431) (lf 1335431)) (lf 7315234859) (lf 974951) (lf 6715299469142098378768)) (node (node (lf 42334217707533) (lf 114358336749576) (lf 42334217707533) (lf 42334217707533)) (lf 9076653869361651925142) (lf 69826975162455) (lf 7895918115857467949080)) (node (lf 945853788350218387) (lf 1035945575462789314) (lf 3375425) (lf 918833290499686428)) (node (lf 101165338640520) (lf 1531270608053633044) (lf 3539327) (lf 7822203208151649861676))) (node (node (node (lf 13221798021) (lf 117659824554070) (lf 13221798021) (lf 13221798021)) (lf 7449468943) (lf 7449976939) (lf 711647914417700880)) (node (node (lf 112710479093893) (lf 1343524) (lf 112710479093893) (lf 112710479093893)) (lf 1515673) (lf 25502318652) (lf 98966247833624)) (node (lf 117108525703317) (lf 936859236700815496) (lf 3318163) (lf 112160655638556)) (node (lf 122056462221454) (lf 999917328870719638) (lf 107212853723164) (lf 11543248940))) (node (node (node (lf 1122313) (lf 963870384271835190) (lf 1122313) (lf 1122313)) (lf 12282405043) (lf 15906480301) (lf 7379517363785671557136)) (node (node (lf 87420906365067) (lf 1998964) (lf 87420906365067) (lf 87420906365067)) (lf 12685058205) (lf 3326223) (lf 117657945423896)) (node (lf 47832447049751) (lf 59928551661581) (lf 3178861) (lf 783713200876404766)) (node (lf 15369347237) (lf 23623114832) (lf 107214061436974) (lf 954862088726675502))) (node (node (node (lf 13490069641) (lf 116561923440716) (lf 13490069641) (lf 13490069641)) (lf 134702322458773) (lf 16443662515) (lf 954842294296150032)) (node (lf 5435957257) (lf 97926681079912863791333380) (lf 3195173) (lf 774704902110019612)) (node (lf 118209782210711) (lf 114912724066449) (lf 3277175) (lf 918821190502973470)) (node (lf 8486322024707295297670) (lf 1990819) (lf 13423370312) (lf 918829987938271278)))) (node (node (node (node (lf 1409392645) (lf 12080382016) (lf 1409392645) (lf 1409392645)) (lf 130303739076749) (lf 7449927719) (lf 5829873768000938803216)) (node (node (lf 95117487743115) (lf 1146892) (lf 95117487743115) (lf 95117487743115)) (lf 1515577) (lf 13798700558169410289718) (lf 6715389545532692463640)) (node (lf 15944596496389) (lf 1035945575395639430) (lf 3522881) (lf 819740898383806492)) (node (lf 156134677913612) (lf 134704470204565) (lf 918823943845543952) (lf 819754099771097132))) (node (node (node (lf 4765048839) (lf 12214337590) (lf 4765048839) (lf 4765048839)) (lf 131403384938639) (lf 1941613) (lf 94567664025616)) (node (node (lf 7526974222789667537028) (lf 1507384) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 1548459) (lf 25636626542) (lf 7822239225953552613400)) (node (lf 117108525670533) (lf 1663051) (lf 3473761) (lf 10469769244)) (node (lf 303139) (lf 23220338762) (lf 783720896249823267) (lf 94566456229932))) (node (node (node (lf 110510650499207) (lf 954875276826345536) (lf 110510650499207) (lf 110510650499207)) (lf 16308953267) (lf 69826438291503) (lf 819734305474789392)) (node (node (lf 96217938927759) (lf 114362497499206) (lf 96217938927759) (lf 96217938927759)) (lf 12819226783) (lf 3277079) (lf 963853891597418520)) (node (lf 118207768879251) (lf 8707854109071898132676) (lf 3244399) (lf 783713203023888414)) (node (lf 125906229502117) (lf 23623114832) (lf 112162266964044) (lf 100067235512366))) (node (node (node (lf 2885804043) (lf 7896161338824648720460) (lf 2885804043) (lf 2885804043)) (lf 9002839869819446395028) (lf 7852564565) (lf 6715317487938654404632)) (node (lf 114908697043081) (lf 125908377247941) (lf 3178801) (lf 810743600907665436)) (node (lf 1253401) (lf 1728595) (lf 3219847) (lf 86869874835486)) (node (lf 11141415048) (lf 827461) (lf 112163273293900) (lf 11677974574))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 95665968119854) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 11745468587) (lf 15906676933) (lf 1597566)) (node (node (lf 909820592747806859) (lf 14362329174) (lf 909820592747806859) (lf 909820592747806859)) (lf 65424767508531) (lf 16443547829) (lf 702645113209454616)) (node (lf 114358941221000) (lf 8412670170696942895236) (lf 3211577) (lf 95667980976156)) (node (lf 1261038683667218440) (lf 14295916691) (lf 3506557) (lf 918821193858514974))) (node (node (node (lf 11074084997) (lf 112162266415180) (lf 11074084997) (lf 11074084997)) (lf 8707709974640019669132) (lf 16577781927) (lf 702640715162943504)) (node (node (lf 86321394720901) (lf 108861181181966) (lf 86321394720901) (lf 86321394720901)) (lf 12416639157) (lf 16577650871) (lf 810743600639229976)) (node (lf 99516071190675) (lf 4899528713) (lf 3244363) (lf 819740902544556060)) (node (lf 120958896808076) (lf 9003002017000365523092) (lf 107212585041944) (lf 98967590256684))) (node (node (node (lf 13355786375) (lf 112162400469046) (lf 13355786375) (lf 13355786375)) (lf 1071961176664227982) (lf 7315497005) (lf 783705508455759888)) (node (node (lf 1171471) (lf 130855037943876) (lf 1171471) (lf 1171471)) (lf 4362575917) (lf 3260675) (lf 954846689523925016)) (node (lf 7822230218758660702340) (lf 13758980235) (lf 3195235) (lf 774706001621647390)) (node (lf 1368227) (lf 1827019) (lf 11544059948) (lf 117659287601196))) (node (node (node (lf 9731907717) (lf 786496) (lf 9731907717) (lf 9731907717)) (lf 134702322573477) (lf 1958125) (lf 79173293441040)) (node (lf 783713206245908614) (lf 680003) (lf 3391773) (lf 7526983236581629083676)) (node (lf 118207768879239) (lf 8707854109071898083468) (lf 3482023) (lf 12080889886)) (node (lf 12282355879) (lf 1876131) (lf 12080381987) (lf 954858784151830574)))) (node (node (node (node (lf 1335429) (lf 963870387895713846) (lf 1335429) (lf 1335429)) (lf 15772016811) (lf 15369543845) (lf 6346364587667236257808)) (node (node (lf 42333143932939) (lf 1114120) (lf 42333143932939) (lf 42333143932939)) (lf 135801968320663) (lf 2023543) (lf 711652308303462424)) (node (lf 10134659219) (lf 127008023060679) (lf 3506491) (lf 783712105525526556)) (node (lf 84122707067016) (lf 64327135158293) (lf 3408255) (lf 963857190132301854))) (node (node (node (lf 13221601413) (lf 1474656) (lf 13221601413) (lf 13221601413)) (lf 7449468971) (lf 24160026724) (lf 6715326490739862650896)) (node (node (lf 112710479126669) (lf 1212436) (lf 112710479126669) (lf 112710479126669)) (lf 12416622745) (lf 16510779576) (lf 783709904489005080)) (node (lf 117110136283283) (lf 110514274869385) (lf 3359063) (lf 963856087936139292)) (node (lf 19193389070) (lf 1540278906820018198) (lf 13087506460) (lf 7896026213243641315372))) (node (node (node (lf 11208417415) (lf 116560447045686) (lf 11208417415) (lf 11208417415)) (lf 4362444817) (lf 130307900154029) (lf 954862086713409552)) (node (node (lf 25840603750411) (lf 1704016) (lf 25840603750411) (lf 25840603750411)) (lf 499757) (lf 3547567) (lf 109961363914776)) (node (lf 47830836387863) (lf 59928551710733) (lf 3178857) (lf 774706005782396958)) (node (lf 1315106069256880132) (lf 14832803997) (lf 98967723819043) (lf 94566456492076))) (node (node (node (lf 13490004101) (lf 918844283602698312) (lf 13490004101) (lf 13490004101)) (lf 101716973625493) (lf 7986913395) (lf 117657408552976)) (node (lf 1140973577) (lf 46734412161093) (lf 3408159) (lf 6420241642551826022428)) (node (lf 118209782145171) (lf 53331750395921) (lf 3211639) (lf 100066161770526)) (node (lf 15503646887) (lf 1892515) (lf 524323) (lf 112161863598126)))) (node (node (node (node (lf 1204363) (lf 112162266251328) (lf 1204363) (lf 1204363)) (lf 59926403964941) (lf 843847) (lf 7526956208386795044880)) (node (node (lf 24740957888517) (lf 101164465455116) (lf 24740957888517) (lf 24740957888517)) (lf 9076626847213796245654) (lf 69826975162423) (lf 711652310450946072)) (node (lf 1220629) (lf 963880284776317062) (lf 3408193) (lf 12080873500)) (node (lf 101165338624136) (lf 1531287650685304852) (lf 774708755769425936) (lf 7895990184446622285868))) (node (node (node (lf 4764803079) (lf 117659824799830) (lf 4764803079) (lf 4764803079)) (lf 61026049810447) (lf 7315742795) (lf 810742500590714896)) (node (node (lf 112711552835717) (lf 108862791794726) (lf 112711552835717) (lf 112711552835717)) (lf 172627352502314) (lf 25502253116) (lf 98966248079384)) (node (lf 99516071190661) (lf 110514207752328) (lf 3375457) (lf 7896125283639350624284)) (node (lf 122058542669974) (lf 1108007568553951382) (lf 783713199668355102) (lf 954857684640202796))) (node (node (node (lf 40133852274697) (lf 13422362688) (lf 40133852274697) (lf 40133852274697)) (lf 12148170899) (lf 1067481769849749676) (lf 7527091316375616405520)) (node (node (lf 96216999387275) (lf 2015350) (lf 96216999387275) (lf 96216999387275)) (lf 12684992669) (lf 3457297) (lf 10201333784)) (node (lf 84023517546404981246148614) (lf 12249124497688531337228) (lf 3195245) (lf 7527055295275178770462)) (node (lf 12148056197) (lf 23623114832) (lf 107214061682734) (lf 963869287981432878))) (node (node (node (lf 13490135177) (lf 117661435084876) (lf 13490135177) (lf 13490135177)) (lf 6936804533563976614036) (lf 1108019665060905138) (lf 5829873772398985314328)) (node (lf 10035389073414974177288) (lf 117111747322053) (lf 3162407) (lf 7527046286976412385308)) (node (lf 118209782145159) (lf 14027432081) (lf 3342711) (lf 10603724830)) (node (lf 11208532105) (lf 8929278100447367282850) (lf 13691805772) (lf 918829989951537198)))) (node (node (node (node (lf 2483134469) (lf 12080627776) (lf 2483134469) (lf 2483134469)) (lf 846771849111306380) (lf 16577847527) (lf 6420169578360718196752)) (node (node (lf 112709673787531) (lf 129751768203276) (lf 112709673787531) (lf 112709673787531)) (lf 35737953558553) (lf 16577880279) (lf 774702703086764056)) (node (lf 46731190542357) (lf 1646665) (lf 3547567) (lf 7379517370382741323804)) (node (lf 103914386137229) (lf 1098999269653364932) (lf 107212048416784) (lf 98967589748780))) (node (node (node (lf 79187223900077411688054791) (lf 954863182198341686) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 855780147877691534) (lf 7315742797) (lf 774698309201002512)) (node (node (lf 7527046280383705464964) (lf 108864805060676) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 1564851) (lf 210015244697710) (lf 7896026202248525037592)) (node (lf 117110136348821) (lf 7181279307) (lf 3490145) (lf 10470015004)) (node (lf 319523) (lf 1827037) (lf 98967590559788) (lf 112161729380396))) (node (node (node (lf 10268778631) (lf 963882476215304256) (lf 10268778631) (lf 10268778631)) (lf 8929043885775664726162) (lf 1648378493627318318) (lf 900799095143661584)) (node (lf 96217938911371) (lf 175926223011896) (lf 3326231) (lf 6420178592157042720796)) (node (lf 87421443301511) (lf 8117504253868195217548) (lf 3260783) (lf 783713205037154334)) (node (lf 125906229436549) (lf 106994141370981130044981282) (lf 1474595) (lf 7822239238048180518958))) (node (node (node (lf 5033287691) (lf 963882478899740748) (lf 5033287691) (lf 5033287691)) (lf 9002857884217955877012) (lf 1675403390463279188) (lf 702645109048705048)) (node (lf 79724123619464) (lf 117111747289221) (lf 3211569) (lf 6715398554930970476572)) (node (lf 31337759301653) (lf 5839167571) (lf 3375485) (lf 7527172388865490616350)) (node (lf 12349390984) (lf 827429) (lf 14228676692) (lf 7896161322331974303790))))) (node (node (node (node (node (lf 1106053) (lf 100067638247478) (lf 1106053) (lf 1106053)) (lf 11611234443) (lf 15906676901) (lf 117660831187030)) (node (node (lf 1155085) (lf 1032288) (lf 1155085) (lf 1155085)) (lf 65424767508503) (lf 16443416757) (lf 6346391613663047041048)) (node (lf 1543675923) (lf 8412670172895966150788) (lf 3277113) (lf 7822203199355556839452)) (node (lf 1261038683667202056) (lf 16309215443) (lf 3539325) (lf 117658348077086))) (node (node (node (lf 13221568645) (lf 112162266660940) (lf 13221568645) (lf 13221568645)) (lf 1062952877763625100) (lf 15503777959) (lf 6346391609265000529936)) (node (node (lf 95117487743109) (lf 114358739402766) (lf 95117487743109) (lf 95117487743109)) (lf 12416639129) (lf 1112522164304265398) (lf 7527055291976643887128)) (node (lf 117108257235091) (lf 5436416069) (lf 3293515) (lf 900805692213428252)) (node (lf 990895282651824268) (lf 1098999269653250196) (lf 83571339714584) (lf 819749694476828716))) (node (node (node (lf 10134610055) (lf 7896125297933001785398) (lf 10134610055) (lf 10134610055)) (lf 4362461229) (lf 13429720636300764741676) (lf 819754097892048912)) (node (node (lf 17043571204107) (lf 114362497499206) (lf 17043571204107) (lf 17043571204107)) (lf 4362575901) (lf 3293443) (lf 963853888912883736)) (node (lf 1237015) (lf 1679437) (lf 3228003) (lf 7527046288075924013086)) (node (lf 1400995) (lf 1728715) (lf 13087637548) (lf 11543511084))) (node (node (node (lf 110510650499205) (lf 1032256) (lf 110510650499205) (lf 110510650499205)) (lf 134702322573461) (lf 1958097) (lf 109960827043856)) (node (lf 783713206178758790) (lf 1614019) (lf 3490077) (lf 86871887822876)) (node (lf 118209782161559) (lf 1712209) (lf 3178869) (lf 98966650486814)) (node (lf 11745419399) (lf 1925351) (lf 100059853537315) (lf 963865983540789294)))) (node (node (node (node (lf 1138823) (lf 100067638509622) (lf 1138823) (lf 1138823)) (lf 1417261) (lf 1892455) (lf 6420151563962208682000)) (node (node (lf 24740957921293) (lf 107761266884616) (lf 24740957921293) (lf 24740957921293)) (lf 7010591510958326464662) (lf 69826975260759) (lf 7526983234382605828120)) (node (lf 12013707411) (lf 118210990497927) (lf 3522875) (lf 819754098697355292)) (node (lf 101165338640532) (lf 64327135043605) (lf 3441023) (lf 6715398563727063498796))) (node (node (node (lf 11074183301) (lf 1474686) (lf 11074183301) (lf 11074183301)) (lf 3154436111) (lf 197918938923080) (lf 711647910256951312)) (node (node (lf 112711552868493) (lf 129752305074196) (lf 112711552868493) (lf 112711552868493)) (lf 1515701) (lf 25502318700) (lf 783709906502271000)) (node (lf 86321931657349) (lf 114912455614601) (lf 3359067) (lf 85770363207708)) (node (lf 105014031999119) (lf 1540295949585891350) (lf 89620667432988) (lf 819749696624312364))) (node (node (node (lf 13355901063) (lf 12214599734) (lf 13355901063) (lf 13355901063)) (lf 167128854790160) (lf 15906676941) (lf 98965711208464)) (node (node (lf 25840603750407) (lf 1933420) (lf 25840603750407) (lf 25840603750407)) (lf 499741) (lf 3358983) (lf 112160387203096)) (node (lf 47832447000599) (lf 44535388872717) (lf 3211625) (lf 810743601041883166)) (node (lf 12148121765) (lf 14832738461) (lf 819750793317302307) (lf 918833291707645998))) (node (node (node (lf 10268844169) (lf 13422559304) (lf 10268844169) (lf 10268844169)) (lf 103915996881045) (lf 7852679219) (lf 9664462864)) (node (lf 5435957263) (lf 55531042086981) (lf 3490079) (lf 810742501396021276)) (node (lf 100615985488007) (lf 53331750363153) (lf 3228023) (lf 819742002056183838)) (node (lf 100617059360903) (lf 1990891) (lf 1335360) (lf 7822338317239982850094)))) (node (node (node (node (lf 1335443) (lf 1474624) (lf 1335443) (lf 1335443)) (lf 3020201997) (lf 843815) (lf 83572547584016)) (node (node (lf 42334217805837) (lf 108861046964236) (lf 42334217805837) (lf 42334217805837)) (lf 9076653869361651826838) (lf 69826975031351) (lf 711652312464211992)) (node (lf 15944596496403) (lf 1035937878814244998) (lf 3440961) (lf 98966516269084)) (node (lf 1286173) (lf 134704470319301) (lf 783705503086960656) (lf 783720899605282860))) (node (node (node (lf 1543626759) (lf 12080627808) (lf 1543626759) (lf 1543626759)) (lf 96218744414351) (lf 7449960523) (lf 6715389541134645952528)) (node (node (lf 112711552966797) (lf 1359910) (lf 112711552966797) (lf 112711552966797)) (lf 1564861) (lf 210015244697710) (lf 819738699360550936)) (node (lf 117110136316053) (lf 114362699792520) (lf 3408225) (lf 918820094346887196)) (node (lf 122058542669966) (lf 1108003719927611542) (lf 98966649987102) (lf 963864884029161516))) (node (node (node (lf 84122371432583) (lf 963880277192015936) (lf 84122371432583) (lf 84122371432583)) (lf 16308936883) (lf 1957999) (lf 100065222246416)) (node (node (lf 87420906365063) (lf 134156257230956) (lf 87420906365063) (lf 87420906365063)) (lf 12819292335) (lf 3277077) (lf 10201579544)) (node (lf 87421443301523) (lf 114912724033677) (lf 3244397) (lf 95668115193886)) (node (lf 15369412773) (lf 2883681) (lf 109963243708488) (lf 98967724474414))) (node (node (node (lf 7379382255801213173892) (lf 13690994764) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 9002857885867424759972) (lf 2007157) (lf 6346382606463792283672)) (node (lf 79724190736521) (lf 112713432342661) (lf 3195179) (lf 94568469331996)) (node (lf 7896026202252887867526) (lf 14027399313) (lf 3449251) (lf 954849988058808350)) (node (lf 101166211170440) (lf 893029) (lf 954875284275494988) (lf 117659421818926)))) (node (node (node (node (lf 4630618117) (lf 13423247432) (lf 4630618117) (lf 4630618117)) (lf 1062952877763674276) (lf 16040911047) (lf 810733704497561616)) (node (node (lf 95118293049483) (lf 130851279847436) (lf 95118293049483) (lf 95118293049483)) (lf 171527639580696) (lf 16577880247) (lf 7527046284777389129752)) (node (lf 46731190509573) (lf 4899528773) (lf 3195205) (lf 7527091322972686172188)) (node (lf 103364630315148) (lf 990909030104334484) (lf 783709901133471768) (lf 12081004588))) (node (node (node (lf 9597689991) (lf 100062001102902) (lf 9597689991) (lf 9597689991)) (lf 1071961176664260774) (lf 7315742765) (lf 810743600102359056)) (node (node (lf 7527046286980976582794) (lf 114362363281476) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 1564843) (lf 3162371) (lf 819738703521300504)) (node (lf 117110136283269) (lf 5167996939) (lf 3514795) (lf 6420241643651337650206)) (node (lf 352291) (lf 1810643) (lf 94562295316515) (lf 7896125292435443646508))) (node (node (node (lf 110511187370119) (lf 112158642372672) (lf 110511187370119) (lf 110511187370119)) (lf 101716973740197) (lf 16040943791) (lf 918813493921579024)) (node (lf 96217938911367) (lf 565315) (lf 3424537) (lf 810734804814512156)) (node (lf 100615985504407) (lf 8707800064226900869260) (lf 3285391) (lf 819754098831573022)) (node (lf 8412526040113556504708) (lf 1892581) (lf 1474723) (lf 819750796135940142))) (node (node (node (lf 9597722763) (lf 112158642536524) (lf 9597722763) (lf 9597722763)) (lf 9002857885867424645268) (lf 16443662549) (lf 7526974227183351070744)) (node (lf 936828446616682632) (lf 8412670172896167502018) (lf 3162419) (lf 783712101364776988)) (node (lf 31337759285257) (lf 7718232147) (lf 3391869) (lf 112160789856286)) (node (lf 12349374600) (lf 7852630117) (lf 786467) (lf 954858784957300782))))) (node (node (node (node (node (lf 1138821) (lf 918834391621926966) (lf 1138821) (lf 1138821)) (lf 15772000427) (lf 16443547845) (lf 5756068777307456864272)) (node (node (lf 15944059559947) (lf 78074452492296) (lf 15944059559947) (lf 15944059559947)) (lf 65424633258007) (lf 134705544077493) (lf 6420178589958019465240)) (node (lf 3422724115) (lf 56630687883271) (lf 3359035) (lf 7895990175650529263644)) (node (lf 84122774184073) (lf 14430134419) (lf 3359103) (lf 10603986974))) (node (node (node (lf 10000375941) (lf 14228553812) (lf 10000375941) (lf 10000375941)) (lf 1433647) (lf 1108016365720617126) (lf 6420178585559972954128)) (node (node (lf 112709673787525) (lf 1163278) (lf 112709673787525) (lf 112709673787525)) (lf 1515703) (lf 2023669) (lf 95667712540696)) (node (lf 99516339626131) (lf 4899512329) (lf 3457357) (lf 918820090991345692)) (node (lf 1302559) (lf 1761367) (lf 107212585287704) (lf 7527091331768779194412))) (node (node (node (lf 11208351879) (lf 918834385984782390) (lf 11208351879) (lf 11208351879)) (lf 3154485265) (lf 15906726093) (lf 98965710700560)) (node (node (lf 17043571204103) (lf 1622086) (lf 17043571204103) (lf 17043571204103)) (lf 532541) (lf 3416479) (lf 83569326686232)) (node (lf 17044108140563) (lf 59928820162635) (lf 3260771) (lf 94568603549726)) (node (lf 1466531) (lf 122060556353738) (lf 94566456066083) (lf 11543756844))) (node (node (node (lf 10268778629) (lf 963886874261880896) (lf 10268778629) (lf 10268778629)) (lf 103916265447589) (lf 1941713) (lf 900799098767605776)) (node (lf 1187857) (lf 1630403) (lf 3522845) (lf 711654509474201628)) (node (lf 100615985488019) (lf 53331750395977) (lf 3277173) (lf 98966650732574)) (node (lf 15503581351) (lf 1990887) (lf 107214598307894) (lf 95663954591790)))) (node (node (node (node (lf 1204359) (lf 100067638755382) (lf 1204359) (lf 1204359)) (lf 3020251149) (lf 909415) (lf 810731505474273296)) (node (node (lf 42333143965709) (lf 108860778528776) (lf 42333143965709) (lf 42333143965709)) (lf 9076653869361651925158) (lf 69826975260727) (lf 86871619387416)) (node (lf 12013723795) (lf 127008023044231) (lf 3350935) (lf 98966516006940)) (node (lf 828746454143238280) (lf 1531287650685304900) (lf 3506559) (lf 95669054717996))) (node (node (node (lf 13221666949) (lf 963886880570130516) (lf 13221666949) (lf 13221666949)) (lf 7449468967) (lf 197918938923080) (lf 86871082516496)) (node (node (lf 95118293049477) (lf 108862657576996) (lf 95118293049477) (lf 95118293049477)) (lf 12416622745) (lf 208914994790460) (lf 12080840728)) (node (lf 99516339658901) (lf 114362699792580) (lf 3391835) (lf 109961632350236)) (node (lf 104464276177038) (lf 135804116066455) (lf 107212853477404) (lf 819749698637578284))) (node (node (node (lf 13356032135) (lf 12214845494) (lf 13356032135) (lf 13356032135)) (lf 11289920813158002606098) (lf 15906676909) (lf 819734301314039824)) (node (node (lf 9961448974183116652550) (lf 1949806) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 12685058221) (lf 3244303) (lf 918817895323631640)) (node (lf 47830836371475) (lf 59928820162573) (lf 3260777) (lf 6715398556030482104350)) (node (lf 11611185285) (lf 14967038111) (lf 918829986595848227) (lf 12081020974))) (node (node (node (lf 110511187435657) (lf 13422805064) (lf 110511187435657) (lf 110511187435657)) (lf 134702859460773) (lf 16443662547) (lf 9664708624)) (node (lf 5435957261) (lf 46734412128261) (lf 3522847) (lf 6715389547731715719196)) (node (lf 118208171532423) (lf 14027432137) (lf 3252619) (lf 900806791725056030)) (node (lf 127005875364007) (lf 1925283) (lf 1597504) (lf 7896125293534955274286)))) (node (node (node (node (lf 7158066364012550996100) (lf 116560312827968) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 7315234829) (lf 7986864231) (lf 684626316653428752)) (node (node (lf 86321394720907) (lf 114358605185036) (lf 86321394720907) (lf 86321394720907)) (lf 9076653868811560468630) (lf 13798732086116386390070) (lf 6420241640352802766872)) (node (lf 46731190509587) (lf 8486466154191170060422) (lf 3506497) (lf 98966516514844)) (node (lf 156134677913620) (lf 134705007206597) (lf 98966986424336) (lf 783720901618548780))) (node (node (node (lf 2617368583) (lf 918834384642506806) (lf 2617368583) (lf 2617368583)) (lf 105015105872015) (lf 1071986469458493610) (lf 774698305040252944)) (node (node (lf 6346382602072256233604) (lf 130853024677926) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 1548467) (lf 25636626550) (lf 100065759117336)) (node (lf 99516339626117) (lf 114362699776136) (lf 3440993) (lf 117658213859356)) (node (lf 999903581552427150) (lf 1108007568553853078) (lf 107212987695134) (lf 94564442964012))) (node (node (node (lf 9731907719) (lf 13690830912) (lf 9731907719) (lf 9731907719)) (lf 12282388627) (lf 69826438324271) (lf 7822239221555506102288)) (node (node (lf 96216999387271) (lf 108864805060676) (lf 96216999387271) (lf 96216999387271)) (lf 12819292319) (lf 3211543) (lf 954846692342661144)) (node (lf 100615582834835) (lf 130305886822541) (lf 3211631) (lf 7895990176750040891422)) (node (lf 99517413499013) (lf 23623114832) (lf 112162266251299) (lf 7527091332868290822190))) (node (node (node (lf 1006739467) (lf 13691240524) (lf 1006739467) (lf 1006739467)) (lf 9002857885867424759956) (lf 7852679253) (lf 6420169582758764707864)) (node (lf 114908697059465) (lf 117111478853765) (lf 3244331) (lf 774704906270769180)) (node (lf 7896026205551422750854) (lf 114912656949392) (lf 3187075) (lf 963857187447767070)) (node (lf 12349391012) (lf 958565) (lf 963882476215304227) (lf 11677728814)))) (node (node (node (node (lf 4630814725) (lf 13691682892) (lf 4630814725) (lf 4630814725)) (lf 1062944631225090188) (lf 16040911015) (lf 6715317483540607893520)) (node (node (lf 112710479093899) (lf 91268994875406) (lf 112710479093899) (lf 112710479093899)) (lf 12416639157) (lf 16577781975) (lf 94568200896536)) (node (lf 10182981044251920580612) (lf 40136939708425) (lf 3293511) (lf 100066027552796)) (node (lf 120956816359564) (lf 1098999269653364884) (lf 98966986489880) (lf 963869287847215148))) (node (node (node (lf 10134560903) (lf 100064014368822) (lf 10134560903) (lf 10134560903)) (lf 1071952929991475342) (lf 7315693645) (lf 6715398548333900709904)) (node (node (lf 7527046286980775231620) (lf 1605700) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 1466539) (lf 3187075) (lf 918817891968090136)) (node (lf 6641530511650192507012) (lf 12175328511995280900106) (lf 3539297) (lf 810742501530239006)) (node (lf 417827) (lf 1810635) (lf 94568939257900) (lf 918828890439909420))) (node (node (node (lf 13490004103) (lf 14227767360) (lf 13490004103) (lf 13490004103)) (lf 101716973740181) (lf 16040911023) (lf 9664200720)) (node (lf 783705509597364358) (lf 581699) (lf 3490073) (lf 6715326497336932417564)) (node (lf 118208171548823) (lf 8707854109071898132620) (lf 3309935) (lf 98966650224670)) (node (lf 56628003266567) (lf 1925349) (lf 116560313475156) (lf 819750798149206062))) (node (node (node (lf 13624254603) (lf 14227865684) (lf 13624254603) (lf 13624254603)) (lf 1499191) (lf 16443662517) (lf 85772107743256)) (node (lf 114358941237388) (lf 7822338331541218279556) (lf 3195187) (lf 7379481341585722294300)) (node (lf 1261021641035644936) (lf 14430150867) (lf 3416479) (lf 7822338308443889827870)) (node (lf 3154485291) (lf 6778560549) (lf 786499) (lf 954858786970566702))))))
set_option maxRecDepth 524288 in
private def p17400 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x113c22483f2932b11d448e4991814a26424c9c1cd04e5264604c8016931f07340fa498d84a209da4c5c3c306bd26262018302930f122c0a28292851b07a4146439f826a0e7a4c2c3830221260e1668981887212ca4bfc12f04ed25f60e6827492f70dfc1d8497988ea09da4bbc0a9033925d609a82769263011c00b491180b607f2487c451015a0882478c2bf0439162609d81a08aff125425b457981b209022bbc421062915c605481a28adf051424582908ac7078c11d455d809a0c4a21bc04511e10d36023834c876f102c1db425b88e2096a1fdc02b05fd006e1fd801a8833102c018830488270fec207893100350ede0188302852b00bc14a434188320eda0e4c341086d06e612882908037006c10a81c8803f007c18e84130371156612882d5052115261dd83b28a8f0b3c485454582b20442209c4f10a9a104a29ec2450c1514ee097836385a20f340d0435d86ba0efc1b1441f88a211a21a6c239083e24aa00ec34d003914c616b82908a5f0f5428085348417082c1f9439987320c12296c4e311bd149e15c81a28a0b141414e42dd8256044200ec01d05b9130626080ce8a3b094c08844cf84ae0442260c4cf09810d6e1ce83c506b50a561cc8294885b010c18943f98686020a1a6c51d07f210b216ec34d05b9149604b801689ab1354001451b8ab2116a145c04b051507861e4891083970f3448741b98372072a0ddc1bb03c1139e28d84e68a1f14f429d44df8a7a137a268c50f09a113f629884fc898b14c4262451f8a62147a291c5630a4d134e2b184d28a0315fc28044f78afe13da1dcc589077100ee2c4803a899b157426645218aba15c219fc56f067d08062b78200849f15e412744c38af2130a27fc57709fd13d62bb84f4897b15dc25e43db8a920f6a285c54707b514262a283da877314b41dc45018a5e0ee219fc523067d13fe290833e89fb149419f42b38a160aca27bc5090565093e27f824e89eb13f412744cd8a02093a100c4f70401130e27a82008077133401d40038986000a260c4c1000512f625e8002898b1314001496385ce258a4aec1c112b924fe172893e83bb07040ee42ff85ca0bfa182c2e506090c5e173831684b7071c12d491d859a12c2180c2e506010bf617282fc809f013c48e492785ca249a4b9c2bf057a0a3a112c155002d087e10f82b9044925c619584ee9203010c18c442f85aa2402145c10b051605d2071c0e3085d25be00380de92bf0f344af496d871e14d4294c57f0a51247e027891e876f06ec1db457380fe0f1a2a1c45b07b6155c2bc85428ab70f241cf431585ce010c18a44db8ae215742ad4001882e10c424c856b0ae615e4287854309b60f6c00081528aa715e42a945598ade1562134c2690499141e2c4850705650e96251829287430e841de83a489f3128c1da430385ca0c0a279c3cb033d09a627c84f284bf09a412f82c092d710c422249698af2150c1ed496784160b024b2c3c306b115061fa842e876f08bc0f043b5876a0f041db4425809e109214ac2e50a810a4e14982bb0529133e2b784ce86230b9c18844d98aba13624b1c049062909f60e9813d04f309f415b827892c312dc2b4c4ed0351152e0af83cf0765125e16382cb0f3510a645c817d1155104620883f708d610a42a585770ad2125a4afc013013e23e2209c413085d257620581dc92b701f405b495988c211a24abc2d505192556085814292a704ec13b40bb80fa02ea211c12912a507c60e1842303e11436159851b0a19254e1e581a08173087411282050171254603e80b8929f0e042394309838a081400b42df85be0c222b3c55d0acd15f612882c081c7038c2a544f98aee13e2263c57d098e253629a83d492970b1416d42f1858e12ba0e4c1b903910b7616e83f9064a0bc2237c46f078d050608581409293057c060c3cf036d02f605e8007018123ce16b88f2928f0f24179835a928b05240d449438596110c25949418a7614f428b493f805e0bfa49ec3d70aeb12e426ec5870a650e5e2ba84dc872b0e541cb83c692770964160493987920d7a49bc485095524d6128828e8a0b1574282493386fe0f1a498c42f09e21532493c40b00620c02278c57909e10c4e173831289df0b9c18a442585ce1092131c263081211c424444cb89de0f5c265853e89d3249c274492f88aa0902496c53307ad109621283149257070c0f8492985a62382493c5890a65249609c8129002d248e101824091c30f2c470431985ce0c62490c91907ad247e1738425063124760e1842503e113562ae84d48aab15bc2aa452b8b1214aa48dc4e30a692466476853491c70f34471451d8a3a15e42a64917840608f248ac4c90b05244e04284391215244609e82fb0749243e05881a2921b07140e382c09217080c110490991fa0b6a483c51309c715fc2714905839a0b3c10d43ad86f60eb2481c11308ea0e7a480c25111ff080c16782c091fb23b428948fb85a204bc0d048f98346067c168814291ef0a940c848f5826a064a479c15d03651506203830281c715dc27940e181c2003407145198996146225fc4bf0a820f6a478c10b002d23be1bf839e91db15fc2be48eb8a2223a62c484e889db163c29e84ec8b0f16242c348e7810a0882472c2cf0439238e05a84e585a6068a264c4c909c9238609881a091bf0b140cb48dd80e6064a46dc34106b1) (q (ReplayFast.packedGroup 6 0x70c39084af125604dc09383e9002e0c2452f4721853e094451c47098796286a1a7c34f09651a06340842f04a209241678709039a0a7c16382750ffa09ca340c36914661a043908a4b84062752390c2c70872114425985830b0a132428c872113170a6c16d4681858e080c1678681039a241410e80850872262a519c24906d21aac3ee829b058e073438482cf05b6144c27188ed149628cc22889d69467065c48e8113146528e651c897c94c70b1c2584a6183e608ea52fc09d120929760af818c94b7121409a8278942f106c25249fb932e11fc4fd44bb88aa12ea4d6c1cd043d24be24181d504f11b9e228821e8c0b074c13945b7858a0e621b4c2af06d116b650b85908adf058c18683b488e312dc2b781a886d30da412587c488030ef41e28360838f071c51b4369910a0b3c1b485ad025e10041288992880304bc10182cf058e073448284af135a087413980af0af616142008449038e0aec2c3851908e20b6c2f389e70afe16dc4e186048b5b0b3c2d68251039a078c4ab8273030e07d22d7c4b9125e06aa2d6c203059e0b1c0e68905043a021421c84510892113c259857b0b06161426485190b121c8416d85af0b5a279c4f282d90dcd262e2598929922a1622488c8ed09c6162425980850872151a423c3bb13150da63ca836904a20b3c423812f1325211e1b48251058e09243848a5b12fa1ff60898475108d1fc610382c083b30b3c0ec848304e90da61b487948fd3115423445818af61614273c9e7142d08960ad822486d30b3c16384e7025e14ec49489a3010a09243f887fd039a27dc25782730fd216044eb836905d6148c21c835289cf0b1c12487091222296c08981970956139c2c28a3894b7073416784af04e6160c4eb84c908a2292a52cca390966295e21c88f0895f0b3c0e684ae946b02d451a4a5583b2120c13c44af84e609e44eb8475087212ba488c1cd14a624440f84a53839a07da528c085127123fe12988fe949f0b34423c847032d290606e8a40949b075c0998278937304dc4dc4847922a2472390c7210732211a525c70907321fc2524c127026e005a4a9c2d112a5291e0428588948b0afc15c820a94870afc15c82749483036c00b4a3f8246005a51ec251147511ce12a84729477078c14744df89be145a51cc475096128de129801693ab0b3c4ea4a0987920bcc504839a946b0f340d24a3388ea09ea518c1e501ba08fa517c127002d082e486820b05811e56124824b0f2928b60e681f8945709541604a2985ca0b9c1974a27819206aa500ca0104f528960ec821e944709344a24a2180560c1250fc01302e9240619b8901065d2876179835884bb09741604a1b82760692135c2cf079a02d40d2826b043d27ce1e589f29433081c0e44a178a320b6a50ac91d022611d41d04a1385a602d41104a1185ae0b02507c1cd13ae09ca506c145031909961688264941705440d44a09878a0d62503c135074128160ea81fc94070fcc4fe81ef051d280615f822293ff11dc4b449fd893a12841f949fb92fa0aec4f2453184a214c24fcc2d1034127de03989cd839a07f24afc2cf03b21506101821c880f117422f83f287ff0b1c4e6401f87fe007a003c00712bd0a56203829485bf103c2a0403380660b7a4bfc2d112fd25f6167897c89eb06fc27a44cd837e1332127c1bf049d08060de8200898706f4261433f85c20cfa27ec2e109f913fe17084fe889b0b242264589859a06622b8c2d30ae109961e5858883bb10140ee410d84ca04320ddc40703752576018895c93eb23a42c384b70352122c0a283b293e706840d1807d124927c609c81a493df15ec4f6c8e90b0e06ac11884b892f30b3427188ed032e25e448e49eb823627a6166819692af078c4ab429585fa0f3414a49e791d2161c0d48285096d27964f083f304aa23fa4f1c0a9134527860f3845f122d11c609782ab04f209cc238825307e6117c49848e185a2238208fc0770032047a4efc14b035127761ea89db89ba12da2b1c2d50ac527661dd83c1073f12141cf49d7857e0adc4eac1cd043924c611e824100fa24c2478c2cf055a0734478897c808f011c0f84921879a068a1ccc08f0331096e05482d3039a0ab448281fd057e015c0318273024e0c220eec02904320772086c10d04b506ee0178398821700fc085818702e9038e07181ba91d700a40fc44f1924212ca16fc31f05bd0076192801c89ab011c0724341859a12ca126c8eb05b5006e00d84f1049909a611782690681047e26a811e93a707040e181f689f7075c10d44f189e213ea4e8c0710661273e0f281e70631113604a8198888f111c22683f2939b242425943c7879e128c0b883b281030f2c04083c685eb0dbc17a8336939705a40b7801693930b5c1e781710365271e16b815d035d27161e7815f0361270e1e7815f0365270616b816d035d023604689bf92360f524dec08d1377246c1eb430b86160cba14ac407052a0c0c4dcc0b1034926de1e283c3076526d60d589b389d20f52046c2c9011a06624d8c1e3047d26be04280c301fd0e4e1bd8392933f01b44cf49ad825e09e2121c06d020508fe12182bd047d268e16889a29357078c14949a983c6269e4b9823c934b02ac0cf49a3825e06724bcc11312f124be061892e9343078c11e499f856207f24cec06d0556064a4cdc455097126660f68956932f) (ReplayFast.packedGroup 6 0xeec0d042e785ca0b9c18e88be863f22fc463831f111527461ba89d08b570d442d5491585b206d21a8cb0b06a20c74173c2e7118d17ee48a844c8beb06f40df84f686a3180458983d706a217d458582e50a6a138c4768b0f13d2162448e83410226021423a8439152e17ea1a8cb0b142a14d427188ed0b120d441a04a1596260f5a2facb1307ae2c2c1728535161e28542fa433385ce0b94039833293a30b9c17289d0962717c41b28a2896230b3427188ed069e162250ac4e311da28544f44b0f89c623b44f4838d12392c3623a8113149d2c2e17288be961310e4583c085125324a41a040eb911603ac453456d91960c84463454f859a24241a0451b854624da134c4990862146c2b64037806e09a2282c5050a9d10ae1fa842a81c7106c23040398072038a20ac02303ed038e20a80e2960b0f544a082da960701b40804b018a2e2bfe28783d4937f046c4df89e895fb02ac1ae4afb878a0efc1cd4af987920e6a57bc14904cd2bd616383d70a6614d429f858711da1464579c4b709620b6c2458af188ea0a642554aef92820f62529c56b0931253e1568a5292630a944a7488d950a24c213dc2d11492071c13d45758aea0f52191c32308060c944464aed859612c2575c2c903312ba60b284f895cf0ad41484ae592861bc2571c7690afe1de252dc2af14b52b8622687a48a8b048c2a24adf819226d248ac915128528862718589010a0b3c11082bf12f1239e4bc8589057e239a452c9430c6d222629a83d6837706ec52144e989d20f5a443c4e109c623a429a8357835603b41eb42ff86ae2882078c889110e03c4452403180620bfa4edc9db07ad2b76124824b0f2d2b6e097819295b3249c1d04a7b94f62542384c2d10e11094e1c1825295af29240d048d7810a0c9e162819886470c8c19388d695ab0edc1ae46698cd20d9c33340bb94f602ea2a2c3870a892b4e56986f104921baa569c24b048e1bf2500c9430c4900c60188a0095a312a413d4acf85a2071c13b8275038229221acc3cd06b12b3616382da947f051413342dd8602002c1f940a7814e005a129c25305b915161298544911303ac0768888946f121c13a48d9859e09da448c027147d100e46c832311210bf620182fc9443100c51044e989d206a2209c8cf08262262133c9b303510976133825c94030b3c015802f140124363138acc916f243451b82c0845b08c411688b6959b1d0c3a882470c59248605589208e8b0dac3a24acb91da250a313c6270e7a09243124627848a092c3134ac987ae13a40d54ac788860ffa50fc24904961a5a006c00d143d16be2c388e904060b542d74aad859a138c476858909660214556429382c207b41494ac582620692561c3cb034525ce15381e312e6158a497c2ad125d17460e785d0958302bc096819c957f0ac40c84abb879a04b455d494f82ae253a4bac48512e900f60b1803d032128d61698a3493e30f2c16980af13e12af616a8a9c957702c40cf4ab984ae255a55bc2c70965299e24d849f132d284e2288a1292af0a9c4ab428f85aa078c4ab8a67051d2ad622a89169567074410f4ab1856207ea557c013001e037a556c439043d2aae12c828e8bcf078c16a85e6922f078c16a8916865b0cb403a4aa991d2161c2d74aa1832e24740898aa0954f073c552c06703f92a8e12b829094ef0b5c53b4a9f953e158a550c47511dd2a7e15f8956929f095c4ab447d88fa253a54ec8e90b0e11c415f85ae92270b3427188ed0b12244c2594a9b807a037a54cc277005a09d254bc3c906c20f141d1436986d2092c4314a9581ba00fc0d74a9388ea12aa548c209013e0fe2547c48b09552a3608981a495171154061823e951305b44cc41db826e076c13c4a878b5a12e2542c1c5038608f2541c1e7047d29d653a84b895030944241847f140529fe1bf83c905e60e6a53ec16d02ce005a143c4b7050e06a253dc027005209e2499c3c9126526e61e682d11371181616881370c0928be142817e8397099416883cd0a76072c0038a2f13f129e623a8113072512be16b84ae942312144a9413b890a0f2c09d447191d2161c238440984e6102413b428d85ae0a323f3c25114211e563ca8a790fcd04ee09d88ee94f3092412387b691fb23f448e4a77879e05c40db4a758992163a1b4c3690f8929ce0a2818094e3241c16d40b9804e02e2537c2c514db046c0cb4041807a010411d4a6b860a1064015821a94d30b3c0eb85d094cf122c0a2896094cb0f0c04e808294bf0b341cc436986d2218a51cc47504e911ce1c2849b08fe11ca2b4c569097128ce0c782710955244616689108e4302143904045836601140da4a1b859e04dc057819c93f715ec2c3857e930315fc0a8856892bf098416047fd8226063a390c4c90b111aae16781d7026e09ca349c03f02e9179e101823b122e030c22a84ed89da06aa0f8c04103e1168e010827889db13b425c428d82da0a321f4c44f12bd0da61f48203059e0da416381cd085e08742278449055a294c0e181e7110a1a042bd85850a320b6c2d185e713f5168e10182cf039a0874224844f0536279c2d1869305b22792340c1cd059e260410e45d1815e086a257c4a302e20a421f4c681059e0da416381cd055a294c0fe81c300820fa42c2851904920b6c35585d105361f7412881eb12fa09cc23f8137024e265c184821c87d3))) (q (q (ReplayFast.packedGroup 6 0x1262492c15f025e292228ec38702d2049c28e49099212242e03681889213055c0b0852487cf0f9c472c0d501a2005a46cc2d90bba06ba2ffc2e305ae0f2c0d781b502ce0f0c292852709e50b8e06a89c085c317fc17182e10a5d13ce2dd84f291ab0a8c0dc44af804a010c03a435b84a212ba179c2f306b611d45048afb08722c1c4a348c180de063a455c3cf12f517a621085e883a307440fe421d84a20a7c302828d002d00a610182b704ae08744858029002d08f616a81e3047a004415f8299051d1c8616a89a886b70f24527891d0226160c390835a91530b4c054890a913f0b1c4848a628a4f149429380829123048429247e98bde06ca373c9bb13d5180e12888d8827f005c09f8143013a2b0a260c49513b9002e00584c0804f002c013405d801601721f2c00b07c914960058524814f002c05340b5801602d21f5c00b07d509ee005827a8c03002c44845f98016280a2f7c00b13f9089600582248bdb002c4f942fd80160bf20e5c00b0395177600589ca8bb3002c4c843f180160fc22eac00b12490fbe00583ee880f002c20345c3801623022dfc00b0c01111e00584468b77002c2fc45a9801617ba1f9c00b07e5005e00580168b3f10e43f44599877606ca0e0c3710205002e2f681c1041a002a2cbc2d11241164e47485870352261c25b44c181ba036c00b89fd1571105620a81fa80ef00d403b84c0893b28540d94259893a0964148458586fe0f1a1f3c1b1035e0eec1f3456d801200140ba44df820a0a140bd815288570dcc57e42fd85460bf21fac3f512d5103e207842a89530aa45504489879e299a009c0090025114e15e89968897112c50c43f187d225c21f7c2d511a90bf616a89e480630bf401843eb85a229021f1c2af12e90e360988a34845f080c50941c5815a1b9a0e0c22f038a07041c688e50bb90e362f68439058e161218bc2d30c05004600882da845f002c2df422d845a22a4117889e85bb05ec0d441c3853e28f200ac275161a09ca008c51111d2161c2ef400b959e002c4e982ad0b76092c2cb400b871a114c00a800b027e070c0e084a903f201c40088489115500461f783eb07c600441f883a105ba0dcc1e488ef062e15b42ea438d871a114e15689d2871b12a41c683cb09be274c14c859f0b260ffc21c844308a616622cfc24b0b85161655b85850a320b6c14c89d289bf16a42cf85bb038607044e981f9053201441ff84df0886044c4d285d8871b28741c68596943b092c2dd44a98952274a47ec8fd05b522b61628a7114dd177e0d58a8b097116a616185ba88a7070c0058011038207e403a845305e62bea244c59f0b52177a229c36f14390e362dd83ef07c6002c00a83f10912050c2ef89a50bb20c142298443071a22b2567c2b113a501a6158806895970a9c25545a9823616a2550c165074907d603381cf03e92a161208a851395093612681a8940f281c4938a5a953b09444cc4a8184a20a8413b4a7d85b203640d74a67870e05a41d940138026003c51144f1858e13c2524c2af0319033e067845a920f0b14483894a948f138c4768aa0948b044c27189e889bf061426f82da9207138c47689e9120612c2034c06d03250176034805d002d009e03e80270169135e0da83e7856a068a1f2c3e5054609441f383dd11a911be0248312872b11bc1ca8488886f0424140824f09ae054a08fc9e9023e16221d5c37b075502d605a843685bb02d416e4a41816a2b5a511c0b5159d09ee05a827a838f02d40e348b7816a22da448c0b51121280e05a8a4893fb02d453e4225816a08924f9c0b514cd279605a8a80839702d40e549cb816a2902105c0b50415265e05a8a44932302d44f9488d816a22324b8c0b513c9096e05a825a924b02d44cb48d5816a280a203c0b5080d230605a89fc8c0302d44e54447816a111a2fcc0b5124917be05a8990861302d418443f3816a0fca00bc0b5002d17a602189708ba70a8c49a45c98536288a2d3cacb0a25166e16288870331085615f82b904e5006e10a801a814f02d404d80a68a4b02d40518524871b23041c688d4875b0a842ac4333849e141a05ac33301690d46101857885cf03644e340b58c0217bc4e882e70b36169c05a835085cb122c1d640b585ca092412585d30b92245c05a85e90bf228a654b836b15dd274616383d513ba14d429f848b11da14645318af105b525061ea8941129514b6296853486c323a42c381a906c212da2bcc2d90af1266e28c82d505b60a6454e492d936a08c42ba45f1879e2452173c2e713a217c2301c0a9043517ce554892c8b8b131c25942e9948e03fa172c60105ca0ba21acc06d15610b9617283590be60d9c2f8435986b228a22d5c14303490d661b282e988aa24f430142e585d20b942d5846508c60d622d5c3510b56115449e45ab85d20b941b285c506b216aa276c0c309d9245606c89148b8b114421c86031336162c47684b3059617122d8c2c9042e06621a8c3510b612c5e15389aa86930d2429745238a4614e258ac4cb13bd052e0a5826696270dd4037810087470eec1d14b0f85ae05740dc4a07890a281a05ac2e905ca114405a4b0b879a02ac0d249a5879a26924ebc9d712f9241e4838196952f0b1c4c54361828a122c1da433385ce0ccc2f840b5879a02d41b0456180de2b6a268c36b07ad033e2b084d1019d270e16c89c2942b) (ReplayFast.packedGroup 6 0x152402480f109c904a6169812f0a8a04a22a4c3bd0a910a5e1288296852b1acc00b403185a60a54018426185a6257c10d425f84360afc5688214844705bc2df83090105043628e816f0ba205c416981370612097c1608261021a088c2f684aa8ba302742e845ab86da0dac4354387877a0e1c2d543d38536203a1abc3d3155e0d5a17cc2f915f11ace18483f88a4705bc0b483090a45174605785be8a4705a416985bf028602740d28361877e020a134c20304d10d5e4b78142865b02bc0e7821e84d30b4c2e841638af6160c474850f06ad05660b1815882530694078c09d139503ae094852301d620b436a83d50a6623a451389450ff210bc42740eb8a4604a447182d301d60f2c132842313e2068409f826901e20d82134c53309a2207a078c049061a010c1bb80f081db105c5318ab708d609a2075c1290a460cb43598a1b01da2b241eb8533018603ac1b046b391c60e9c35989d3142b0dac40f49d3849224f41eb85330a6a14fc2c388ed0a3212dc41384db103d1ace4e986cc865b04a447183d50a6623a42c381ab035212dc061848b102a27fc0a2852314360ed4075c8cb01d6010c19645238d66148c4164a0986d621da359c1290d66238c291881f02f20e9c4e9c36b09a224f456485330a6a14fc06388ed0a321f42438c3090762005a3e8c587096e23a40d48a63156e2b3423583fd13ce0002359c52310291aa61b586cc82531acc09486a90f12238c4e944db882e2adc5318a97087611dc26d46b382521dcc354ca090d52272447187d1143620943598a29101d1f4650182490ff11aa650481391392238c16983a70d5202bc50d819d005a284c3e846a98d5228223e8ca1510e209243e8487187aa27742ba85350a7e105c4768519049228f43e646a991c604e450189c9146a1aa428b850f09a221c2354c6a904922a5c3ed46a984921aa251ac8e31406272451a86cd07aa14fc28c8249152e1f5a51ac36b127a13442998587096e105c29f85190a6a23b450189c9074e28d41248a3d858e12c42598a9708f211dc21d85cd0a4128d629a88ed142a28761638a58943311d452b4a1584921a8a504ca0914362052509c203043528261e788150a3a011447189ff1411011615e804506112826465846713a9280e1e782d9036a06cc0b485dc93ff0dac42b41298a4600f43b3852311c61d7c094876093a72bd42bbc36b0ef90e7e1bf83c9073d05660ac80168a47286c09785451346027400b8163149104e616983cb09ca04e40d043b1813a020c1df84e480fb02741f5403d92d627140af83cf056229740c8803d024201cc00b807d09ca0ef41d885770765132e2658a268977122c25d823e87a7003c0028142821f043c11d435385d60f4c2918352939702bc00b415382a6136626c8002934308245448a22910f0a8c2ac466b85aa26822cdc1e500b62ac2224c2b1154d03a6224859b0cd622043c280e9110e162439b47f581de0f5a2cdc66b13a622043358861058e1fd411789cb07ae14cc29a853f0b0e23b428c8af311051126335859b0892274a4fec3fd0aa927ce52f891b09a126c616c820305a625ac24e88d90bba089453281b4893b0554090849c89b7136c22d496b85a62b022aac55512d525a627e83da898b13141ed491987ae24644a148e789c6239a100c2010a11240606189b091ff0ff42b3c47b0ace142a414c46b0a431264290850a8aab155428442e188ea23c203bc2e100ed047e170811e90170b844ff400385c2000a25ec2e10979000617080008a130b8428443db85c20f6a3d5c2e112d1142e170850a897f0b8425f44c585c213122a0c2050bdd108616c8451059e080c1f48547145602cc414432f865e1084480429191021b442a087ab0cd62184405836b052221cc117824b0f85202e335824b05221f0c47f83d70a7e146454b88331016279655a893c85230a4433548ff84060b4c16c83e9145629a4414c40711fe2a123e9c5dd1521150633587ab13a61cdc3e9844985b220a41f8c2cf07e2073422485408fa7218412487d3039a2ab44a649d38f86092c43049cb86d621ca079c23101e51eae44086d10cd61fd43c288610f56220c33580ed058e172410183d70a6614d455488ed05aa298c55b8475087223c440547ab91060b1c2e487ab01db0f5429988e901d91eae564893d0496030c22a823f03c61eaa2a1c2e105960f5c49e85330a6a161c47684b715da12cc235841707fa10f42a147f58cd6166e430829184921fd212cc59b01d303a40778ac880530b640ae82a904b207bc14885d5005127061578a54802b0b3c0e68251002926a60e68aac821f043c4d449bb8b8a167c2ba49a9809605d24cbc407048126464748587050e141a4c3c251053e0a3a270c4e10af625de2d8834092eb0ad4238434f89c214cc2bd8589069e0f5a4b8c1cd133d127e03680fc8937127c24d83f291df08242f748ab86e603fa2b9c113090311d4540419b80ce24c402d80168273066c09c8573004e176402488aa873b0f3c2df81b6872b2a3c25b40b1813e02c400b40ed81da06aa17bc2b111b904a61b58af4810304bc2a289a30a4a058c02a818a80ff0f3c132837f0796020447781a1073a067c24082b505ee0e540d9807f0b7d02061e7837f025204e42b980810b7e005c18688aa8ae70f3c1bf83cb0362135c2b985be928f0b4c4bb44db89b6)) (q (ReplayFast.packedGroup 6 0x1afc4a2883688971afc48c869a88471ee439685fb10b9103e226879a87eb2b8438c436187ea0d8420786a507ae14fc28c8a970f9a01743eb440f848a0f5c3dd853511da2adc531843908ea23c440f436187ea103c211836112321e3a1b0c36108960f5a254c2c31315112e29a88ed1286092431c442387ea103c0028361939204dc1b083d70a7e146454b8808881f103c21184010896121e12286f4889709143e3879d13b61b9c24580a10f81103e207844b07ae14d44768ab714c610e423a88f10e25112e37383d7058a14d429f88ed0a322adc16d8a9708720a6451088270b0a2022214c2cf061d103e207843909e1108e3c785fb0e05104654b86fa881f19fc1eb853509c60c9c04289ad0d5d1006122869e87eb0fd442b89190f62001409b881487eb1b043f085eb0e52219449e89db07ae1b9c22b84590a6a23b448e834107fa11ac2b343618d5e04de1e7851d026e028c04b88e50b7e06c209bc3cf0a3a04dc1f385bf11ca0d8209bc2d1026e06721e3c3b10cbd0ece3058a970c69091e12387b0876319041c3c2450c710d860da82bd06c2135a1c2c47309060fca1adc2470f710d5e12587c6865b0b1c582402383ee07ec0118074861f23b44c188e6861b0eec4b2430b857e044418442f98d9e1e0c57b8848837710640dd40e3844211a410380e2808700fc021897a850b10a4445424d8a660f520b9c1cd1486241209cc1ed02e60e92077c01701e2020a059c30d066900c61cb8a72800b001407783e901660dfc2398485080e093401840b38272197c059800501de03862288a4a8167001410180ef07d20b3c535847301662754233830b0ba902ce09c89ff0509001609c865f016603bc0028139073e121415789ff01c212aa12fc36d10a5001609c865f01de02cc075800481932bfc2c74005806203bc059813910a6097c00280c884bf0db4070c3d90a66161c24584b710c900c609c865f006204e44ff885707ae14d42718a5f0e5102ce12f80ef05f2038422880b281c304e407782f913fe21941eb85330b0e12dc24580a08193038406488a685f300c409c885f0e5226fc360425f8272197a064c0c90ee5080623a84c714c504e603c80ee81bf0944151897881730b3c0e6829f135a02e417c40b3890a23c2050c2ad126d007e45f801f118d00160af83b5136e15242a584510a8a02cc002836f0ade0d7c1968138800b0e142288545000a0f7418783030272037c0508400800b0abc4b1800512920aec0ec40b3859e075c059813304bd001622883f309de112c002846504010cb605080de85f30b3c5074295890e0be2126c45115f2151c1aa846881df192440a8031049a1c4c1b58365103e20b4077841f064e115453a424d849a00c43898889058a138c47685b7103e298c23a8a7f104e29b41ec86af0a66161c5318475105a0ac41ca424d8c9209841068285068a114412688ca819303243f0428586ee232a130c36d1039016e02d818e849b233423288cf07ea154c2a6840e84030c0c46d413f86d6132a09cc2950142005a075c2ab13ed01fe169801701e204b40d240458442087c0168308807b0ab4255403181d600c43268031008a03ac09f803d074e04e403f8ae9084a12a203fc07f0c51068629984e70a7d01fe16383d5160a01fc322413987aa27742ba85330a6a105c47682c703421714531862913da2c1413f843107fa11ac14c8499157a15ac2ca87aa807b04e41e7813f00620b4c163803d094629dc47983c702e213e424483bd009217140788439070e087c01681a4807b03ac018813f007a06861ea86450a7e1464094ca970c1d01fe4f38532806301e4018407d88ea25f2018c04511c604ec01880eb0cc2196c32e82eb06ce0ddc45e407987aa01f429a405d85460d6a022c0eb0cde0114075820d00fe017432f812900f20aa431784ab08ea298c2bd89ef157a190203cc65f0252277431482c7049a19542c08285091e124c5318ab705b62a1c1fe8511086223a44c881ab037a08cc03c82008253122c4ee405d808a03ac09f805d0ade04a42a481450499017609789c1055e122c24d84b7040e162c4768545025e0b4c5318ab708ea10e45268221013a056402e818e827f03ac32f407f807a0116075804502761934022813b13e20f2c07582d300fe108c0d0813f061a09841da81450cbe0936126862e84c304ec24584a304c101fe03f804484c3197c25b85910a32185454b8644849b0b1c0d4824d09d606b614c88ed021b2a4c531407d91da2872022c31b01d601141ea85330a6a14fc47488ed0a320434061807d0cc618c430b8af714c6196420884a311a501f603e89d10c8d01f650d81ad094601f40b9816b10e106b64ee848b00fa05140d486090c5a2a5c315407d876a1524186807d09c904361ea853311d204344da8630821b06ac4e8862c808b03ac337804501d627741ea848b0a6a23b408681ad0a46191c55b84390659088e1b289ba835b12241e782d3036e0ed42a483b3057a0c340788387034a00b410d410d835a043415e83b1143616fa086c1ad0ba21224169810d034a0efc11181d704bd06b624483cf05a606dc1da89b70a920af418680f1034a020c2fc404581d6011432682d313ba122c24485ed0ba206740a18357005a284a022c0eb008a122c4ee866e808b14741e782d3143601142f685d1035a09840ce45ed876a) (ReplayFast.packedGroup 6 0x3b432d8365040619a405488a9062e10e411b857b156e1b0211bc8e90b0e2aa42ef82370d0f07cc07e46698cd20d3c33f4669840623a42c38aa90bbe06a425b8237028a122c08083b500e21092330c07d157a0a643608ac70d3d196e1d38ac907ae14cc47481a9006a14fc28c853511da24f43e886c089b30dac48c440f88be2a0a16ec1c30e8103b616e80ed081e19841eb440f81da0b74002807d0a6a23b426c894306d61d0c20784a30cd1136629a88ed140103b61ea82dd000a01f411383a70a6614d429f88e90b0e23b428c89450d0e0dac26c84e70cb612dc076893c89b3128c26c468791d225142d588a5058e0b6c14c8abd0cef250c31a466186d618ba2bec2d50af9196e48c87ae85bb0b741ea440f8a7e146432d431784060c5a16ec66105ba103c29f8519152e1daa32dca9712321d0216ec3d50a6a23b420782dd00fa250c251865b0cd3070c39f465b85aa196a330c40f0ee5196e1698203115224ec4f085d48ba3034c06b801689b70a9c0f1843780e207ea207c2dd00fa10dc2e883d50a6614d447488ed128a136c4a18ab7081e1eba26dc53311d214fc28c89450a6a23b42c38227074e12e425b865b09b6212a32dc13b1011174625183d50a6623a426cc1a9028a2c5a21bc3d50a6623a44a288390a6a23b42998815085e0a8c55e89430f71103e21c88a885bb01f426c85d105ba0f521fac7b10bf61ca216ec5330a6a14fc47484e311da14644a283f5035210dc16382db05ba250c37742dd85320b721fac53311d2251429a84e3019a0fd455e82a3081e1ca226cc07d0cb619a426c84ef8a6a13bc330466980fa196c33484d98ee613641eb46698a6a1984334842f0db919a6217876716222bd2330c6e112221d7a32dc65b0a3a0f522e7c2c70b91147610185330a6a14fc47484e311da14644a28661035210dc38685cf05760b1c258851d15991986101883f0e322aa432ec2b51225196e25185ed87aa16be16a85330a6a14fc47485af09c614642f681a9028a10dc46a87168bdb1cb448982cf1035103e29f85190a6a138c29988e9081e10dc0d445d18dca17ec3a340cd819a1cb216ec3d50a6614d44748abd09c61cec16682dd032d0d3e166834e8b9f23a455489450e45172e1b586148b7f1b343be8af7108516de00286388b57250c31d459d92861d2a2cac9430f2d07760ee84688b0b113c512456f8e4611343d7456b8e96113437445538e0611343c7454d94de065c0bd82670efe02843b0452d82f614b22a5c9ff0cbd15262d5866881df0c24077454784da257a257c00501d10cae19584ae8a47080c2b141c385aa070a1f2c2d507c9137e1668a4689130ff440542ef858a23f20e7c2c31609038e3be892d10ed01f624482ef00fa038c1b38365099621ba071c0e3039e0bbc3f586cd0efa0b1c43b89ef0b92298c26f884281c7038c17781cf00fa0d9426c82c707aa2bdc58284cb0a6a213c14c88ed0946043226fc47509462b2a26cc36509961e22071c2ef039e01f41b583650d4e1a3c30a8245058e1a7c36a89ef156e298c21c847508d2115425c8a870b160a6458884ab0cfe02a416980e2839f073c244c2ef00fa0d9426588768763282433741cf80fa0dac17781cf000a0ec20e7c07d05de0d940e78137099620b20e7c365039e122439d84cb858e26ea244cb110a262a5c4e8882d00ba213a0e7c3650d4e19fc2008b110daa162c28984b70972252c245845505321224234807103fa27340ee81cf11ca03f224cc29b12950d8642b836710a50bbe03e885705de0f5440a853511da250c26587b085df0d943948865059a26ea066c44d0f7101f61b083a7019a0bbc03e84d909be0f5c299853511d223b44a28523127a276c20b84990b961f3455b8a63087610fc414449993b624f420b83d70a6623a44a2853511da0e9c09d84990b9e1fb455b8a63086211e4235880b14a512664ed893d082e0f5c29988e90352051c4a2853511da0e9c1638ab714c610ec21f846b093215ac12787ab037a141a291c3d70a7e146429988e9128a14d447687f30fbe1f54128891914c62b343cb851d88ea0a644be44df8ea60f5c48c85350e7a23b400280a9156e10e44d6874c89b31ab4343893d15920f5c208c5330a6a14fc47488ed0a3206a401a87d080fb136426f83d70a6614d429f88e909c623b428c81a9086e1c0437c84111232298c151825100fa1baa26fc7530db624641eb873d0e9a14d429f851909f1136635686870d4a167433b89db07ae2b2429985350a7e23a427185190352237c193894b020a00d426f801901161362177c7e1019b0bbc1b080cd07ae14cc12289ed0ec6147426587468a3b0f5c29f85190a6a1d1c37284f9859e252c278c299061d033617780cd06c21e241eb85330a6a14fc47484e311da14644a281a9048a10dc262882d0f8e132e12d8004898b1bdc391871714c607341568251059e28e221bc2c511be05ec16d42ef902a21941eb853311d210dc0d48145019a251426589db091614d441c88570cbe0a8c128891903721ec415a897904b61ca2176c2ef05da131221bc3610ee503361b086c1074e1a3c1eb853311d206a429f85190a6a23b456480cd058e12c456682290a1a11b421b44ef858e14d429f88ed0a322adc2588a97087211d4478875c89cf0f5c29988e909ae14d4476844b128a13964a187a489af)))) (q (q (q (ReplayFast.packedGroup 6 0x92408c87fe82f702d44164031807602d4022807d02f600c40e7888307aa14cc29b853f11d20e5c28c89df03be08a40c0863b095219620c0c2d901b206bc0da8145077627e40898181060f0a6c42742298e9612a43b641df82d61ebc12287de839f073c1e98b04839f0b0c3d14031839e00c432c816b85360cb2018c2d3015200c40a583d50a7e14640b5819d943615c40ce83bb024e2394211416b952e1db2018c0a905a621440b5829b1436067454b8113024e145401883e6839f0f4c196417b807602d4022807d02f6073c0ef888307aa14cc29a88e911da277c2d5859d01b224541718a7d07760f0c0b3852707d5077e0bd888307aa14cc29a88e911da277c0be81df0c76091432141df85c60944531829f0c0a11d451180d10199073e03e8045016a00ec0bd888307aa14cc29a88e911da277c0e781df0c86002c31841df83be167406c80cc83bf1fe40e7c2450f4505f63a582450eb505ee169888307aa14d4294882d01160994338811984a20a7c0e6827314f225f208ac0a905a6286c0ce82e3024e1022045c0a9053e07344828215040a17e402b81e9131d00ee05a804503be00ec04587230dee0a6c0e7408b858a0f5429a853f09c614644c5856e8077011405a81df07aa14d4476803b12861bda01dc0b5008a01f40ef8883008a0b141ea853509c6066404588df0232045405a844d0b8e29b429988e913be15ac476827f096610ec21f834b0a5e0df401d800b0f2d00ee1ea853511da298c29f85190a1e14cc16d817d02f600ea0efc1df00f20f4c58282c50e2d077e416825104fe0f5429a88ed041a13141ea853509c60b3c16288df160a044c14c8992807711ec2b284bf09ea12f4159830703be08a401d410d87aa14d447689dd09160a8c086451d857e0ae413b450b899a142a28bc2450f8513be2a0853089cf23b41638a6309662c1423a84390532275a05cc70d122e1be205ac9d1008b219402280b909a214d447680b480170a9c0f184150016158c4778a9e808b011405c83d50a6a23b445240b9808a139c05c426984d2002c291414392aa2a8c0a144e780fa03a432f84d10a66161c2bf8839102a01f407482d302960a8c12886ab03b21dcc16b87f10b8614c40b6816708130c243f340b980fa0114074840907aa14d429985870afe139c27780b913e61c6205cc2cf05ae0a8c12881d90fe2170c49a80b912fa07ac23f85d489df27cc38744e78c42193c17c8646881303a40a5840913e618b226bc5330a6a161c476857f0ced12ee0f184bb12e5108e0d8810b01f5033616b81b5035e0eec066425b8afe1c7a066c2e30bfe059c29288f901f600840cf4045819a01f426b886107aa14d44768045016b250c3d8404587aa14cc2c382d3015215c40ce83bb008a108c12d881a808b0b5c17181b50366034405a816700420114233810289af2184244c14b0ee510465158406819b033439444098e56052c37040cd88120f5429a84e3019a26a440d440980fa1024208844b87aa14cc2c384238afe20e2208c07d10c1102620483d5059a108c29a84e311da27a4258881b022611d41518602881321841ea853509c623b42268409059a16f44df85c50962277421d843f091a12442b34409902a0be6151842882d7214457b878a81db13841638581132208441a0407d81da01f4366414988ea298a03ec0ed02d6001417c82c700fa2c1414d823680fb03b403e81490272207a0b5c16b01da01f42f885be83b711ac2448a5282d701f40a484110273128c16a82d105460f941288473110e04e44b383f302d60bf420481db002e09d41048546882303b417c82c700fa20942f884f90ec108de329824b0f4d05260768731029203b417c83790efa2724002823708210de616283d5160a14b413342f981da215a0a4c07d01da052443b80d914ee0be416383790e3a2a5c14d8517150e0ffc287845508720f5c1b2846886f30b6406c80c102de05a453b837908230f541d7c5350a7e138c28c894b05361e9c2d885c486f3080c49185a908aa2414543829b100d0be616c80d901821c9c4df885905f20f5c1b28361102602841d7807106690be62998587096e122c0508812829303b427782f909de03b40a482c708960f544ee848b08210526277837901da1c9c3b884d7106e139c275814906ca23b42b4859f068113be03e80ed094613bc3c18267104a051444344ef90ae0b1c27786e309f30f54299899b0a7d13be25183d5082314d429f84e30a3215344a5437980fa03b41bc841107a9112e37185c90e39104628e84ee86f3128c1bc85ed0f050de61bc85e70dc50de61ea83790a6a14fc2d7851909f21d821bcc42f102508de16182c50de505c634e8613137a19f2076c0ed046e172c0b840ed882203b411b817108960de4161836b0caa0a6c2d382da86f30dac02e864886af0de41dc41718b6e08dc002841106ae05c22dbcaf5082105c6208823701da05c403e43b3858618ca0b8c00502e20f5c29a853f11da14644a183b282e30b1c0b8866f13b60f5c245853f0a320b6c14c89aa882308dc2a5841088970dac2db4411846e246400287b0862f074c0fe423781da0f3c48a807c81db08dc076868e846f03b411b8005062e1b2430b824b0d410c5e00283a70b960f5c49e8ac90822112a11bc0ed0daa03b411b869f12860b2c2bd86c10cc2160435b423780fa) (ReplayFast.packedGroup 6 0x1cec157819502e506b604b82cf055e01840ec81ad032a075c21c8ab70af6161c12d8736835b0abc167830f0a6a0f5c1b28243032b02640528225031a064402a83aa822b04a401e81ad032a06e40bf81150d0506e6471873a832b04a401e8195055a07340dc8173139a0af45218215014a03d40d7848502810a361c1812b0ab506b6094803d051a04540d6817f0cfd06b616382cf121e081c159845508c212e4543841b035a162a08fc2c5059e0acc22a811f09710ace1b9841e851b04a4146817f00fa0b3c366834f0b0e12dc188829181be2532146c03d025202b40c4c4511359057e06880d50756057c05380f502aa0622115c3731605028e157806d11e9025e47d89a30146025c1de4129825209143e382c707aa0cb42ba89dd0a1e0a64115848b05662c3c14187a884430dcc265406187ee04cc030415f86e6090a030c3f702be01840c54129807a04a41688921044104a601e8487025208860bf84008253091434f8373048a132c4df87c9090a0f24156827d07aa0cb429a829b09c623b43d788df064e2adc16b82510226021421c828d1272211c1ae83c502ce088202ec5b1156d00f602e803d0f9e06c40ec82af015e0b3c25781290c3618fc32182910afd04a60d881d9055e02bc25782cf055e11bc094870a88df0abc23741d9859e0abc16b8251161e07643f885c288df03ac1c386fb0dfe12541b689da870f0b3c0944291861e162a0d8c64104961e3a02ec05d0492192202ec249007a017415780af059e06c40948622836300f415780af059e12bc1ea853513ba0c3c2458495161e187a094c30f129904362bf8587069d02be09789a313f202bc04e83bb044a06c454d818880bb09241c3403d807a017408686a30c1a0f5429a88ed14c611d405a8a1e821b092430783d50a6a23b45318475016a123a02ec03d02520174321810d0c790176094803d0f9e05fc1a2805d05220f5429a88ed156e298c23a83fd016a2b7412589dd0aea16e4248848d08621552094c03d049219241ea853511da09145318475016a18e201ec03d0d6e00f423782c702fe0cb414c81290c7e1f7c23d83d50a6614d42e28587049610e43c68a2111c6096a23dc63f095e092c3c6412987aa14d44768249048a2adc5318a190c6900f623781290d4e0a6c54b889f0a2211d42c3803d0ff104a6237847b0daa04a4247c2490a7904a6257857f0b1616444768519049204a201ec4b7091600f223dc29b055a22e2237c809065a0a6c357444d820203ec1b980be887f0dcc05580fe88770dcc0558242866f0dd419b442386ea0cd220ec21109ed102621c8a5082230b5c3f44065856e044202cc06500b2005a185c05901c9088608888e5036d075e10f822103ae0af41028225036606bc1e080d507560c2a1fbc9c50a8a23921dec225077a0eec0d981b105760354472860102210f4e4e3815d05c60a841e943e784ae04944c243db866e25740fe43d983c603641718a7d0ac6059c104801700c623ac07d435d814e0bea01cc3f700710bee1ae835f05f60d0c00b4153822e054a1e9c0d100da0eac0c440ef815223941f3815b01dd04b6096819e875f057c0c842a594fa03640aa815b0b520eba0fac1e31262148c15280d701a607d400b43af80da03ea1d5c1230266005a0dfc1450ff906f60de81bf0a0d0df616682cb0ce9000e266800286af27ec4a1434b8a060a72188c6b7092a1b42183c2d503c60a9c2e18aaa84530d5c4fa41b983722c244ea41cf859a240a094c2c7096612c421c847511e204a20dcc9ad02e610e414c854e82e707344828173161a085204ac0950621049e16889f9024e14940d14115826e04520c0c5ad096d047e54384f10b1502562378091883a109411f408f812a02440478674812b181c04a860a820b041408f417f830200c403e81cf02fe21ec1ea82c70a6614d429f88e911da14644ef8a6313161e0c23a884905ae06e416882a304a202d44c68a9904ea1efc2a3824513421fca0dcc031104905fe4e881ce80670dec1ea85350a520e4429b83970a6614ac4ee848b092206e41ed81450a3e0eac019817e8303073c018807d058e08a4399873503020f544ee85c50a6a125421c88ed0e3a12c43888475001623c438082450de508a6163837904520f5429a853f0a32262c1838783104a212417c87bf048a002c3f94307858e0f5429a84e314de23b44ee8575091a1244183834b09ce0eba1a5c8ed0aea0c1c17c85750b8a077c25884310b8223fa183c5d70b8a12c4134c43111fd08a62fb887b137e08a4422829b152e227c543854f0a220ff42188587096e123c2498566845320844df8879090a0de43c080b50f7a13842c384b70916146a0efc3d50b8a14d427185b0839f00c442b419d93ba143424684910a1506060a586e282f70b8c2ff80d10bb213cc2dd82b7014614942f78984822b0b4c0548115033902d616782d7054609444c68a9904ea1fc40ec85470b8613ba022c439156d00ee06185228063011405a803106d60f6429f8519007605ec1258a970f5d05ee01d803100fa039c074836b07b214d44768b15016a05ec005859c82f700ec022803106d60f6429a88ed016a09242ca403b808a02d401d8119860e0cb201dc03100fa039c074836b162a00ec05a811904d21e2208cc03b05a60114018807d01ce03a41b583d90a6a14a405a817b04ca)) (q (ReplayFast.packedGroup 6 0xabc07489e313461ed404284430112158442a408180860704019808100fa041407181e8820b01f410780e392e20012040c07d01c61dcc09f8081020a25c41fa408180fa02040ca4105800a18842fd863681470b344da826707aa246c02c40438382010c0748861014602ac0c48516816326fc16683d502ca05cc29a40a3865a091414c87c3070e1cda021c0a3008607044da80c303d212bc05688aa80b7069404f80b102b2016a051c1c1008604ec05181e1136a0f5408285330a6a2194394883911d2161c25c82cd050e08cc27b40a38d82028c1bf83c907aa14d40e7872881470f5405185348277070409d808103c104ee09d885f03c2081c1ea82670a6614d42f588650d821ec42c388ed09722bdc0a381ff05962bb422c84570a0e11e423b850a83d3091449687c683c32b7c32f40438066010c3c24117815a045c08a4043806607040f4848503c20a34021820f0ee5010e16784af08a2243c056830906e6211c021810282fb132c0be41e9806607043b981e906e6083c167890f015a04541028103061603fa103c0ab05a22c2c228890f0b0a087c103826b04e2126c255420f848a1d1a0f4c0050c4d076e0bf869083b328340d441bf8af6160c47484c9035206fc4f441c180021f3a0b9c4e30031045e03781c08003000403c87e081db0bb41c740018002028424589dd0ff100f609a82af073e23745034001822e00f43f082af02e603b400087910ffe1fec4c087db04a206e438284e108e20ad414841b9825e24244d1400181ce0b1c00087930f2e0dec4da82670b8a27742ba852f006a10c4248807b019d000601e81790362000440041b1858e0f5419682670a6614d40a8814f11da0a745318ab70a0611dc108833281db020408281b10f221ffc38280ed0fb506c616381b10f2e1e340d083d483630e9c0bc8001058e1c2c3ef8b01129617ec27087f311d20dcc0d481ab00da0a0406180fd0a0e0214108892882e706c43f04001858e0f544da82670b8a27742ba8535034200d422088ed000211dc53141658b8a0f5429985351322138c109858882a713641bd85c513ba26d42978441087a123424880c512d1045e01987510e7a1d6c48682c7006616cc01e8179022e1d5c2e289dd065a110421e848d0922125408ec7ab0695045e1638081020a1b6c3a780c91602138425b894b0506141c108820f125101de299853511d2138c0d481ab00ee237a082c2af094605940368a33133d01de193811d022e01da044c36706a5016601a8105032d00661648aeb0112065c00c8152807b1f3c353803302fe01643aa817306f21c2c0a587070442001401e417382fe1bf44df87e30792052c0b987e480b305fc471875502fe09941ea853511da0b443f08267028a26d4061814b079a26e40dc825105462adc531843908ea004c13a81d901560dcc215835f01fa102c181834300b107661518265079a03a400383a503d20faa0dcc3d50a6a23b457b814b0fbe06e42e6878d13ba15d455b8a63082e075e21e81da8373173c3ed403d95a6186a019c033007a1f820afc08d0f39007e00f88b0806700f40198814815f098432440a38e52138c4f5885e80c3075451b4033807a00cc03080ae812f0d34234406190ca018404b83d3055e028c0dc815f045506e641c885f10ae15fc1bd858b0b1e1404476850f06820d1c1e8406180c2218204bc0970e5102be01e8865006600f4057819501d206e40ec844a8373197c04687b0833b03241ca40af8e520abc057819d06b6198a0cec53b055e02bc49280e9025e27e41dd88f3016a14ec2a583d0816b14cc29a858711da15fc2728836806700f405a819d006506b636689430d3d0676360817f0b2e1ca2019c0b5007a1b0443287290066065632f8005048d00ce07484c102fe0f344dc82d107aa277429a848b0a5209942f5883910be0b5c15185310bde00cc04f8a8d072500ce2ba845713ba123423a8479131a044c01940b5807a02d40bf86c0825315fc35a40b5807a1b0401e8865025212140ca88610982035441c80b50f6106561e4817389be2532094c9bf10bd046e1ea853511da15d416685c5096217d44fe4107890a02d206ac1ff05920f542ba89dd0b8a14cc29a853f08ae1254220850709c617d40ce8107032d00f606a803d0f9d03be4a3857112d604841df80ee807b00f406a8129023601b4158899f06b20ebc48f8423103a249c18f416d86e602b4121412981aa046c08fc17f0d5d046e06a803d105a15d4122845506e6107c3ce4115815a114456a81c480bb138c476805c81ab045401e80d50236047c04b8703055e04a40b687f30bf60f543cb84290a6905b6157894d08520f4c4a684e3012e154c26087d682531fbc2fd89710f25047e0bf86a68237018403e40d5822a00f42cb80d50e060b141b983d50a6a138c0cc80850485035601e811501aa165c38140d5822a00f41b982c502e603541ea853509c6237c094811b0d5a171408f85b10d2d04a616287ff0b8a047c2d8879081ab0b141ea853509c623b40cc80850252035409483c905ae2adc21c884706ba05b40db40d5858a0f5429a84e30332021447683c901aa011417d4173858a0f540ca85330a7e138c47685870a32066416d829902e617141c382170f19065628986a709321f620b9c29b0d5a2adc2cf84b88253059c1294115825200f408a8097035a) (ReplayFast.packedGroup 6 0xff435d801d87aa14cc47485350aea27740d581a90bea10c420b848d07521424297807b067d0066003808b001e0e9c00c813900560f54133853511da010c36486a10d7a0b1c00e832c80870f5429a88ed074e1b041638ab714c606842fa801e80571a1434a868b0596171412584390aea182422a802a80330df401f83d50a6a138c47684b300321a0c2d886a080330f5429988e90a6a0df400c81a9035617d434d86c30cf600d4058403f86fa1a140ef8672807316940518682803b2adc140841c80330f5429988e9035206ac01a853509c60b1c58281a105322af433c86b90b42006434c40078116001c00e8379058e0f541968af7136a052c13385350532030c0a288ed0bea2adc531801f00720d8c54885f9153a1ebc12585970cb100e6391825112ad007e1fe89dd0aea105c23584310a410076432800707aa14d4476853311d22bdc045814b0aea27740d481ab0916105c0a281470186007c1328363152217e400e87a50bca20ec1658aed03ae171200fc48b110e007a015c37308d1007e47684e30f4a1c64015858904260d0200ec2d503da0a5a003c007001e1e22003c00f01160f5429f85190086001c3a189dd152e122c16e4007801e0f5429f85190116001c4ee8a970496122c0e182210c55001e007836304ca0b441ea85330a56022c3ba80070ed20b5412882a3027215f43bb82090bf207b44cc85d3028a0b92003c00f06c6044c1ea8537072e022c13f801f13ba00e40288007003a02ac1b9803f01f9001e02882650c5a001c029876f06de02ca021c345001e1dcc1ea853f0a3214d447684e3001e022c4ee8ab714c62a5c2ba848b082e10c423580430b62046a021c1c30dbd00fe06b85f8807328bc0c2402b882e23b448e846b11da0b341a0891d0bea141c1fe84310a15008e08286c4803f010c3bb401d8412034c1a1809b0105001e1e6800707d5003e045800f003a00e40be807d085e0b3c101848505b2007c06d80dd0046097410d802b13e209ea015c951027a15b401581b307820e8a011c0dd01b6008c4f88a2280470b3c1018a7b09f6008a00fc2ad00fa10bc242801e80470b3c10182d9003e036c06e88b6803f0b640d7810f12f90076156800f007205fc03e808b090a008c06c80bb01d205cc384801d07ae05c400f8533011e0ddc23384650b0e226c449831b113a15fc28282de8047008c005808a804700e4007805f00fa022c24282d904fa008c0db83c1077602841cd80e306020dd403881fb123e0cd2011c08b081e003c242827d0072017c132807d05b20034087803f017e08ec120804b08aa11740ba812b04f224bc0f983f301fa11f41b2848b0045017e045800b01160b640d7808b001e00e4207807d02fe121416c810f007e254c120817308ca007a01cc2ad007100fe24282b900c209dc23e810b007d00e6045800f090a09f401c828d0bb900e604582d9035e022c007848504fa00e400582d9036a0f04050828d0ab61a4c01fc28b03f500e624282d9079e0a342ee8159126500760bf801c803f05fc05e400f8116007c0be800f004b0f540bf8164804705fc1eb85330b0e12d400ec01d0d41007e04582d907e2003c03e808b01d2002c0bf817307ae14cc2c38129035a00742bf824b0c2100760bf89190d9d003e04582d9001e03641b9800b055a103c10280a7003a007c25580e3094a0c0c12a80230af2118c09d4023840a165c15c8277028229f200fc48308fe114c2038578803b0ab41b98071040d003e04582d9003a003c4dc801f152a01d200fc9b9055a0b6450281fd03f6079c0f2805f0071003e00e808b055a01ac05b8095003e065403a800f007e236200fc2ad090611fc2038a31004601d40f98025003d02de15682d9079e11cc50181b5082a065411c823503ce0e1422381c880d7022c00e82ad00160b6450281fd03f6074c1db81e7084a280c18f80e902d2017c25584a504aa05ac1eb86cb0a6a14fc142851904da078202fc47f04de062200ec08b02de017c0e5801c8073004c3e98a22803b022c0b7806b06de0c6c21080b712b600740f98239082622c200ec08b02de01ac02f836f016e036c0e3842112b6280c18d82ad044e07dc0ea801d09560cbc2f488c7116a00e4468401d81160b6423f84a704de101c105840d084e0cac4658899003a22fa05bca03055a002c21082d9081e06bc0da800d07760f0c05b835f08c6111c120823f08fe07cc521416f86de05bc156820783f6273c19a416b82d6097a0b7c2f5140505a632884c10ccd04ee18681b48183259c17e40a781b20b64060816f02d20e74053813a840b018c18b41e192f21c6c54b8724835b1a642bf86a0825304a4364419583a6168a0c4c263041505f616c820307d20b3c2088350817b02f40b8808f112d05ce354861480c30afc030845282d721040b586ca82cb14d447681ac821f0afc087415986860e7209dc20907f1038e1f083dd0949022e09d80e3006207040ac8249065a099c49682450532054430b86a1070e1af4045868282b3070409d80e300660f5429a88ed048a2adc5318a190d0904ee07186c0820b1ad44c086c881c700cc018814b091205fc1ea853511da038c22882e114c5038e244817f0c4e0dcc0be40818d16282c35a40438ed213043bc40318382010c04080e910c2038c01889710a2d00c601886d081c7010c04088728113))) (q (q (ReplayFast.packedGroup 6 0x1cba040c2d5134d01ee1b9811480f30f841834061841a0062015c179005501560bc817e804f0a94019401d8486009c5814019803200743d840198032131c4a1401d80021e7400e80190002092c48c836506ce0204332401d803200740308943088601ec48c857b07fe0d944748299035206ac0a280c3032203fc02a88908033006403c408385322a7a03dc943088615ec1ff88e90532076201ac3d506f614cc1dc892d136a15d44ee826706760cf401a8417019d006600c803880eb10d422d84fd0abd006603a824b00f60062040c2b100e60f6a03dc43b0039010e1ac8239008501ae0368abe80b7055c1f3404380b6090a00ec001102a0074035804300f61d1c12c863880f7010c035800100f60964324407b84960074035862e80f3000440f4077855205840c7406b807201ac030407580021e72035c04300cf0b144a0826707aa0a640a2853509c6065c089890a80cb0a3c15f856280c30074000876280b707744cf40598be220ca00ec033003a016c02c8019138603a40008a1507a214cc29a858711da15fc000849700ca12dc245806080cb204c4a1879a80c3000425c8b050496115414c87210f31007600e8033157601840aa87d30449018616c88d90366048424e83c100c9016600e8033122a29f406c83bb0786056c0aa85250a4e04b400b401d803a016400086490002057a02fc24b0f39016e000882c80b300cc4e1873707aa14cc2c38059138e036c0ae819b11ed016600080458e2e15fc386401d8066007406c806d00720f5429a84e311ae03ea00ec9c305ce0364036801c8087000438940398002205200ec73702020d941e885330b0e096c39d401980021922001c2790a3a2982000c01d0006006401880330002001c1ea853511da09143bc894301aa1dc429d86e0803b000c00c80330002083c3a14003803a001c001812f05a200640008031074e2b7c13383d502a214d44768245007223844d2805f00cd00e6327848115d900760038003025e006400082af15be099c1ea81450a66242c4f6863a8007010c00c80010062001c0bc804504fe0f5429a88ed048a000c3968ae505961714220801c80070f5429a88ed09c614cc133814f136a032c0ff82cd0b1200e4049891d08ee000a022c019000200c4021826702a2091441f80d50e31010e02180190002001c15783d503d214d429982510de21ee44ba80de80870064018800100d624b43d7403d80d620ea01cc2cd11d206ac0de80588033001c0218a5b03aa12141578135007200f42cd82f7031a281c146855b02ee0e0400c4043800e010c157804500da2b6a022c039008a01d402d824b0c5d016e03a8039008a001c02180610c4a1d0402d80e907aa14cc2c3857f0e95016e00382af0e96016c3a28af480eb00e402280430e8618b400382af025e0b442cd807509b21dc41e681a5013e288c23a84c715d901160038043025e2674022406780ce01dc035883e80cf001c42d808910cd0116021800700c20abc03380e9008a04bc168859b00ea01e4035807b079a069404f8201144501ee1ea824b046e135c32c407980d620ec2f2864f107e0b2c0a94077816a0f52033c067008501d60e98aa480cf001c23982af025e0b444da80c300ce28fc0c740458086001c02280e900c2099c0a887a880d705441334045808611cc003812f0f6224bc203806b01862b240d5836509d611a4476804480d7001c021812f125e0abc168840f00ce114c0c78997028a0aec0d4897f09d611d44768a6280cf24bc2078453080e265c11f82bb03e609ca030c12f05a2094416a80c11501016e2a2812f05a226e41e6805a80bf0a840dc404380be010c01c87468087017c37a805f0086089c003817900c2001c31b87b9019226cc25b85df0352122c0a282af0ab21e9450587b5076a012c2124061859a0f544da82670a6a138c2fa807700b1017e01c806100be1b92030c00702f20f54299853511d223b402f82cb15da12cc23a82af00c20cb40d482110a0e11b40848281049e0d2a030c19d0e59017e1ea853511da138c4bb400387aa14d42998267136a17d428380350005012e03784ab037e2652021c04300961bd41ea853511da138c2998259059a16243d98399032e12c4259808708f20e2c1dc8433088a13fc2a8405387fa0072025c08d04961ca2021c0390e8e00e4125877280730b64011c007055e008c01c818d02aa019c11285dd041224bc11d899703e611fc13c4039824604cc0c388d88047001c16c82af0326064409982250412151c0fe400f87aa0dec4b64007800e022c21780430056001c167808b0406003c487807d009622a421c803900460b1c2e2403980fa00e40ed404b8056010c003808b04060b3c487807d001e012c03c8022809701f434681db0d2a1a2408686728087001c045842f001e022c00384af0056080c1ea85330a6a23a44768081007f2adc21c89d480731a542608688805705fc00380e10115009622889d4800f001c0124019880e094415183e507de111c22981c8800f003c0158007003209941c48345007e010c01c402b800e003c045801904ca12141c4847306fe0a544688407119e0df401f803907aa27742e285350bea105c23582688033003c00c8007068a00ac02186d70d921b640d886a080870f5429a88ed0a6623a404589dd0352122c0a2888700460b1c55b8a630342) (ReplayFast.packedGroup 6 0x125424685330a6a14fc0de88ed0a3224741a0894b07fa10c408e403b859a01f400c800f0076096401e858b0b1e138c28787f5033100f62bf84b9156a1d7201dc9f300fa006400782270ebe010c03a836506da205c1798810806b27cc007881304b21d8450a89db001612544034029849a20b40198647059a01f400780190406161c2bf84b709721914245845505aa0aa4033808104820a4c01486288067004c389402b80261b92014c0db0051007e39d80138076004c02a803501560f34015800f0066125c022837300f600f41ea8b050a6614d414d88ed0b8a298c21c801f06be211c2da85e1067208a201ec0130056125c01d800f0ece26d41338b05007a030c0a28082807b00ec08c8012806b00ec01a801300aa003c117802b007a0cb4125829b007d00f601d8013065a0a6c01e403f80161e6201ec00f002600d4015800b0c8900d601d8035001e004c02a822f0056017a01dc00f00260154117802b044e00ec3ce85db0596088c2a1403b802600ac40d4035801e004c02a822f0056193431486470766172432284f9001d00ce05380138096004c0198035013600ec0078019136201f401e803f06d60db43b080eb0ef500fe007820313b60f5c24a85350eba23b401f403d801e00644d8820305a615f43b0836b13c900ee00c88e3001e00644d8807d007626c410182d30afa1d7a01dc77115c6137426840358066003c00c89b10f1100ce04d801300fa003c03082270066260401d8035127a276c56483d7082e1234062853311d206a40a783a9077210d422d8557049e130c1638506806b00d403e80331302025a01dc0350032003c03e8033129a14a44c082030bca20dc1b584d11592276c49e8533018e0314248848d11d22aa440281a905760abc0a783a9142225fc1dc803d08ea10d407640358066003c2f380188067003c00c820300fa039c4328033006a0544274836b0a9203ac4124035901e0b1c0b186808067039c1d8803b1591004e0468615001e006403e89b10082004c31488e3085e18ac24a809f13b5004e020800f003201f410182d3000a260401a809913e200cc32282af090a0f8c00984ab0576095450b888c806b01f40208981001e00644d8805b00a6238c2178653006a195a029c94d11da192c16384b3096200d4029405b8c8e18b421789810c9d0106007801900fa26c4326863111c610bc32c8151076213a2019c01905a6026404e81310796003c10182d500b601fc0208076801f00cc007407d8032009c257400f80fa003c013808b0ec501f60e0892d001e009c045882c80630de440a400f80621d54007808b006218a4124875e801f003c018807d003212bc04283d50a6614d42c3857f04921d7c37082f90ed10216257861907aa032429a86290afe0b3c06f862a80fb00c431882490ef1003e007808b00621d8a007c0b1015a00c400c84af001e092400c82d30132021409880a50ee20dac268893d13b614e424a84d30ed203cc02d805100f9003e00c84af11c602cc12483d50a6a23b4299858706f600641698ae30ee21d7c154812f131a11d42568349001d02ce1248774816300c43c440ad806218ba053c8e300a901f603b80f08063070456f81c100fa24b4326862300020b3c01889b307aa282c29a80df0cb101f603e8adf038101f603e809b0116192203ec07d125a070203ec07d01d2029c00c83d505a6193429a8267025e23b40a886591502052433140a780aa1b3c356813f0c2d01d61bd89dd136a15d42978491018a01d2052c38d0031028e01386ae813f15dc317409b91c6006203ec07d000a006204cc3cb1589025e1b5884281270adc57340498626157402481ae811f10b4189804901f50116046804500de0dcc047808d008a1222047c3d50a6623a401589df09961d9a022c06f00660f5429a84e301b20dcc174806f006601ec044800107aa14cc2c380d90e2e12ec022408d804e012a044c0d905b20dcc10180ad038a1a1c11d407b81b210fa037c027000e047a033cabd05322c12025c0070d5d009e00c807b0112009a021c20307ae17cc32e8534804f012c013806f0125009e03d80190406019c013804306c20f5c29a8913056a0b3c2f9881a8097023403388650562012a046c01900f60224046407b812e023c00c807b06e2045a03dc09700f6023a04bc019004e069c04780ad08a20dcc49c8359093e0d0c26a404b804e010c025848b12c212dc0a2858b148a2302047c067011e2192049c3370832267a047c08f00de019c013804306ea0b34049809710ae12dc25c8b11069e122c3f084eb009606ac1548233132220e204bc58b1622215a049c01900860f5c49e8ac90a6a11540618aad08d2086407e408f80ce009c00c836107ae14cc29a88e90a52023442b885310be0bac40a82cf00620dec505800f072215cc41c408d8086019c1b083d70a6a23b42718019059a247425989e90b1211d421c8113010a0e84493821e80f701ec00c4067804e019c021408988a202b41b981f506b2025c24f4027804e25c400c40278ec6009c00c408782262b62021c019008603bc4f180a900da040c1b280fb01862b243b140438032010c043806f066e2c4c1ba84230206012405680a5013216a407281550316049418282ff07ba0f7c4ac40438032021c589837512e2010a043c01900da0d6422482b103a205b42128301063e)) (q (ReplayFast.packedGroup 6 0x2c21c80210baa025c00c8011000601f2000c00300be0914000400b800e000c005801e800b128c153800503c625cc12b84150ba1002e04d8013001611a422a800f09da003c001801f001a0054014809b0026006400b8049087202a44d64017803200464f78ab6801b00240068017058e078c008401780120a640324015802a0022006c003003d0026004809b0026002c00e4009800e0154163802b000700bc014809b0026002c0048003040a005c027800d00ae01c40f8892b07ba028403440178136004c0fd806d0046001c00b829b00a9008e04d801303f601b401481f7039a10dc011813700760174003809b0026002c16d82ef004e241c28984750146021a011c07f0136004c014800903ee073402e81fb00da0144001802500460204042824500c100960298045048a010a011c4950afe06042c6807b072e01aa00dc45300dd005e00480228017002c00b805480170094001801b00160174015c0070046172400f4025801600860128019048a001a00bc3730056005a00dc0030016006c02f8043130e01d200dc3730006001c232801f0586006c16d82990042250c2bd8abd001d008611e804a8037144447489010355002e232800a802f01b44cf8359124e1094052400b8056002c00b80f9007e0dcc0318301041a03dc01680e70042225446488a3046200dc00d88b303e622ba016c23f03e601ca010c05b118622841188018802f0104014400b8056109400580f7012208b400c400b8056109451680288013002400b8007001600d40bd8014802f002408380288013001c00a82d70062013417180d10012049c10e81670b3100261538031009a034400481670bde005c0fe802d0071002601882e305ae06cc1e083bb0012067c2678524801300c416b81b3009a2724004806301ea03dc038808f00662624423893e8013016401880211392013400182d700ce07ec004891f0286011c4ae80a700560292033c03105ae06cc1dd82e3009a000c29288e5034600b4023809280b300a41e980308043013406880a90ae2251c1dd8020804f009c456805480930914012402f855a00a2010c2d713920444010802f020600ac02480a4806701dc01980671175005600a80250496004c02c800300f1016600780290076092c0098059058a09fc00f85fb09c202244748587097212dc1b984170916020c02a89df011a247425983fd08d610f4290408389c223a40d48145075a01e61228018802b00ec00a802880ef231402d88bc805700a41ba802a80e7284c15a892280df101c3354069860601a2035c14d030501a6463805b117d00ce192803280cf0c84019405b863a00ca002c2d5000901364e380cc807b0fb403c401780c6015c00b403983260a1402a400d866a0264019400394fa17c406c800316261574019806d01f604040068039063d003606c800300520b644ec81b4800700a40be85f101b229f41ec800d0ada000c1ec82d901b229f42f88029015600f40da83bb0b2e0b444fc8265024e0b0408581bb009a04041ba80a4800711340858002807b03642f883d9055a00f421f808b00ea019c041806b06ae01ca01ec2ad07b200f402d806f00d201dc033809d010500f615580288007036416c82ad081e24bc01e847f000502ae128810e814f0cc41918032814b0c7c01940a387920b3427188ed039e06641a083c50811005614f8014813b0a6c163809c813f128422f81ef084d027617788ad150e06042a7846b0862124c47f4097839a025a02ec2c705960172015c02b0025026e01580288123024418a409988060ca4190888e808f07e40fe8289008d025e167825508fe09d2046c57b0b0623a426481ab135e0c9a045c915077615c2000c0010eb102260008874810b00043ee408380022032040c001107901fe000888080fb00043b2407b80021b1a03bc0010bc501d600087a080e70004411406f80021ac2035c001106101a6000881880cf000441a406180021eb202fc0010e91017600087b680b7000438a4059800217f202ac0010da5014e00088688097000443e40458002200a021c0010f95010615689cc807f113c559403d880e114c120403b80021ce200ec069003a01aa01cc35507f500d61e380010f2900ce000886c806300040148369002500ae0008368805300044154027800221fa012c0010f89008e000884c803f00043c3401980021fda009c0010cd9003e0008884800f00044314005894628ea000c001001e0b64011800480030014000800f059e001c489894c800f00ac0028001000e003c009801f003201f41678981129a23b44898a1d0e31007e0028001085e003a00cc005001e00041018025003e00140008007001e009c16789130a6a0ec41eb4005800a003c01485f1006600c400c89bf000a003c0378029011203641b980450f3e20bc2ba84e108aa161c2bc84b7057e122c23e840f088e11a2018c005001e00a40228058805300643b18031006500660518005800a006402f80388033001400c86470c660f5402e8534800b0064166882d000a12bc35789bf07aa15d44ee85c50a6614d42188491091a06f447688ff1239006641680130c3a1c3c00c824b0dd90066009800f044e12bc260857508aa02e2002c033001e0064002807d02f220b4014803500760b6440a803d06ca02bc039859b13c20c6419a403d859a24f44ed83d7082e) (ReplayFast.packedGroup 2 0x136004c0058009054e000426d803d03c6001404a81f7013e101400d4001800e003c00482a7001610e400684a103d6000c00085930af62a4c1784003801200340f58007001e002c21c8003129e0064008807c801b001c0078009054e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17400 : (runProg 6 (evenMask 217) (s17400,get4 s17400 0) p17400).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h16 h26 h31 h39 h44 h46 h47 h56 h62 h64 h80 h84 h88 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u84 Z2672 84) 120) 124)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R (R (R (R Z6321 u16 16) u44 44) u80 80) u108 108)
  have u77 := (R (R (R (R Z6322 u16 16) u44 44) u80 80) u108 108)
  have u125 := (R (R (R (R Z6324 u16 16) u44 44) u80 80) u108 108)
  have u24 := (R (R (R (R (R Z7427 u16 16) u44 44) u80 80) u88 88) u108 108)
  have u52 := (R (R (R (R (R Z7468 u16 16) u44 44) u80 80) u108 108) u116 116)
  have u128 := (R (R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80) u108 108)
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have u96 := (R u128 (R u124 (R u120 Z3308 120) 124) 128)
  have good : Claims4 f s17400 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5576 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1065,(R u113 Z2553 113),(R (R (R Z4632 u39 39) u103 103) u112 112)⟩,⟨⟨(R u65 Z233 65),(R (R (R Z5823 u39 39) u103 103) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1363,(R u124 Z2986 124),(R Z4916 u112 112)⟩,⟨(R (R Z404 u80 80) u88 88),Z1761,Z3559,Z5106⟩,⟨(R (R Z588 u16 16) u44 44),(R u109 Z2115 109),Z3877,Z5279⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5619 u26 26),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1145 u88 88),(R u113 Z2615 113),(R Z4757 u96 96)⟩,⟨⟨Z283,(R (R Z7072 u16 16) u80 80),Z283,Z283⟩,Z1442,(R u124 Z3034 124),(R Z4965 u127 127)⟩,⟨Z486,(R u52 Z1824 52),Z3661,(R Z5133 u112 112)⟩,⟨(R (R Z720 u77 77) u80 80),(R Z2186 u108 108),Z4073,(R (R Z5438 u26 26) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5664 u39 39) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1198 u88 88),(R u62 Z2752 62),(R (R Z4818 u39 39) u103 103)⟩,⟨⟨Z299,(R (R Z7448 u16 16) u80 80),Z299,Z299⟩,(R (R u93 (R Z1499 u77 77) 93) u125 125),Z3321,(R (R (R Z5004 u39 39) u96 96) u103 103)⟩,⟨Z507,(R u109 Z1905 109),Z3765,Z5210⟩,⟨(R u113 (R u65 Z866 65) 113),(R u109 Z2318 109),Z4333,(R (R Z5481 u39 39) u103 103)⟩⟩,⟨⟨⟨Z178,(R (R (R Z5726 u39 39) u96 96) u103 103),Z178,Z178⟩,Z1341,(R (R Z2839 u103 103) u127 127),(R Z4852 u96 96)⟩,⟨(R Z350 u103 103),(R u49 (R u1 Z1678 1) 49),Z3451,(R Z5062 u96 96)⟩,⟨Z546,Z1975,Z3825,(R Z5238 u26 26)⟩,⟨(R Z959 u20 20),(R u113 Z2508 113),(R Z4445 u26 26),(R (R (R Z5534 u39 39) u96 96) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5590 u26 26) u39 39) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u93 Z1082 93),(R u113 Z2557 113),Z4734⟩,⟨⟨Z255,(R (R Z6785 u16 16) u80 80),Z255,Z255⟩,Z1395,(R Z2997 u126 126),Z4925⟩,⟨(R u1 Z420 1),(R Z1788 u39 39),Z3591,(R Z5110 u112 112)⟩,⟨(R Z612 u80 80),Z2136,Z3881,(R (R (R Z5291 u39 39) u103 103) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5626 u26 26) u39 39) u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u24 Z1151 24),(R (R (R u52 Z2649 52) u56 56) u60 60),(R Z4771 u26 26)⟩,⟨⟨Z287,(R (R Z7078 u16 16) u80 80),Z287,Z287⟩,(R u124 Z1449 124),(R u128 (R u124 Z3091 124) 128),Z4972⟩,⟨Z492,(R u52 Z1837 52),Z3708,(R (R (R Z5140 u39 39) u96 96) u103 103)⟩,⟨(R (R (R (R Z747 u13 13) u16 16) u31 31) u47 47),Z2205,(R Z4138 u26 26),(R (R Z5446 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5679 u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u24 Z1209 24),(R u120 Z2764 120),(R (R (R Z4830 u26 26) u39 39) u103 103)⟩,⟨⟨Z308,(R (R Z7457 u16 16) u80 80),Z308,Z308⟩,(R u29 Z1508 29),Z3337,(R (R Z5011 u96 96) u127 127)⟩,⟨Z518,Z1930,Z3773,(R Z5217 u112 112)⟩,⟨(R Z906 u20 20),(R u109 Z2360 109),(R Z4368 u127 127),(R Z5493 u127 127)⟩⟩,⟨⟨⟨Z182,(R (R (R Z5746 u96 96) u112 112) u127 127),Z182,Z182⟩,Z1345,(R u120 (R (R Z2889 u88 88) u116 116) 120),(R Z4875 u127 127)⟩,⟨(R u24 Z356 24),(R u113 (R u65 Z1704 65) 113),Z3460,(R Z5072 u127 127)⟩,⟨Z551,Z2043,Z3850,(R Z5247 u96 96)⟩,⟨(R u84 Z970 84),(R u113 Z2513 113),(R Z4512 u127 127),(R Z5546 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5598 u26 26) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u24 Z1099 24),(R u52 (R u49 Z2577 49) 52),Z4739⟩,⟨⟨Z263,(R (R Z6856 u44 44) u108 108),Z263,Z263⟩,Z1409,Z3016,Z4931⟩,⟨(R Z455 u77 77),(R Z1812 u103 103),Z3614,(R Z5118 u26 26)⟩,⟨(R (R Z616 u80 80) u108 108),(R (R Z2158 u44 44) u46 46),Z3886,Z5424⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5638 u26 26) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u24 Z1158 24),(R u49 Z2682 49),(R Z4783 u127 127)⟩,⟨⟨Z291,(R (R (R (R Z7404 u16 16) u44 44) u80 80) u108 108),Z291,Z291⟩,(R u124 (R u84 Z1459 84) 124),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R Z4986 u26 26) u112 112)⟩,⟨Z498,(R Z1867 u116 116),Z3756,(R (R Z5157 u39 39) u103 103)⟩,⟨(R (R Z772 u77 77) u80 80),(R Z2237 u108 108),(R Z4188 u127 127),(R (R (R Z5456 u39 39) u96 96) u103 103)⟩⟩,⟨⟨⟨Z141,(R Z5697 u127 127),Z141,Z141⟩,(R u93 Z1281 93),(R u120 Z2776 120),Z4839⟩,⟨⟨Z328,(R (R (R (R Z7471 u16 16) u44 44) u80 80) u108 108),Z328,Z328⟩,(R u93 Z1532 93),Z3390,(R (R Z5030 u39 39) u103 103)⟩,⟨Z531,Z1943,Z3810,(R Z5224 u96 96)⟩,⟨(R u84 Z922 84),(R (R (R (R Z2456 u44 44) u46 46) u47 47) u64 64),(R Z4404 u112 112),(R Z5514 u26 26)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z5789 u39 39) u103 103),(R u84 Z186 84),(R u84 Z186 84)⟩,Z1353,(R u113 Z2928 113),(R Z4888 u127 127)⟩,⟨(R u24 Z372 24),Z1735,Z3489,(R Z5091 u96 96)⟩,⟨Z557,Z2069,Z3855,(R Z5259 u96 96)⟩,⟨Z988,(R u113 Z2519 113),(R (R Z4560 u39 39) u103 103),(R Z5554 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R (R Z5603 u26 26) u96 96) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1140,(R u49 Z2588 49),Z4751⟩,⟨⟨Z276,(R (R (R (R Z6939 u16 16) u44 44) u80 80) u108 108),Z276,Z276⟩,Z1413,(R Z3023 u60 60),Z4954⟩,⟨Z470,(R Z1817 u103 103),Z3619,(R Z5127 u96 96)⟩,⟨(R (R (R Z695 u13 13) u16 16) u46 46),Z2182,Z4014,(R Z5431 u26 26)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5655 u39 39) u96 96) u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1193,Z2734,(R (R Z4805 u39 39) u103 103)⟩,⟨⟨Z295,(R (R (R (R Z7437 u16 16) u44 44) u80 80) u108 108),Z295,Z295⟩,(R u93 Z1486 93),(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),Z4995⟩,⟨Z503,Z1871,Z3761,(R (R (R Z5167 u39 39) u103 103) u112 112)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47) u61 61),Z4313,(R (R Z5463 u96 96) u127 127)⟩⟩,⟨⟨⟨Z174,(R Z5718 u96 96),Z174,Z174⟩,(R u93 Z1293 93),Z2805,(R Z4848 u127 127)⟩,⟨⟨Z334,(R (R Z7769 u44 44) u108 108),Z334,Z334⟩,(R u93 Z1593 93),Z3427,(R Z5046 u127 127)⟩,⟨Z542,Z1971,Z3821,(R Z5230 u112 112)⟩,⟨Z927,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R Z4434 u26 26),(R (R Z5524 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5796,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1357,(R u62 Z2963 62),Z4909⟩,⟨Z392,Z1755,Z3545,(R Z5102 u26 26)⟩,⟨Z565,Z2083,Z3868,(R (R Z5267 u96 96) u127 127)⟩,⟨(R (R (R u84 Z1038 84) u88 88) u116 116),(R u52 (R u49 Z2525 49) 52),(R Z4620 u127 127),(R (R (R Z5565 u39 39) u103 103) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5580 u112 112) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u93 Z1070 93),(R u113 Z2554 113),(R (R (R Z4648 u39 39) u103 103) u127 127)⟩,⟨⟨(R Z244 u77 77),(R (R (R Z5827 u39 39) u103 103) u127 127),(R Z244 u77 77),(R Z244 u77 77)⟩,Z1364,(R u124 Z2987 124),(R Z4920 u127 127)⟩,⟨(R (R Z405 u80 80) u88 88),Z1762,Z3582,(R (R Z5107 u39 39) u103 103)⟩,⟨(R (R Z590 u16 16) u44 44),(R u109 Z2116 109),Z3878,(R Z5284 u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5620 u26 26) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1146,(R u113 Z2616 113),(R Z4767 u127 127)⟩,⟨⟨Z284,(R (R Z7073 u16 16) u80 80),Z284,Z284⟩,(R u124 Z1443 124),(R u124 Z3035 124),(R Z4966 u26 26)⟩,⟨Z488,(R u52 Z1828 52),Z3665,(R Z5137 u127 127)⟩,⟨(R (R Z721 u77 77) u80 80),Z2187,(R Z4104 u112 112),(R (R Z5442 u26 26) u127 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5672 u39 39) u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1199 u88 88),(R u62 Z2754 62),(R Z4825 u127 127)⟩,⟨⟨Z300,(R (R Z7449 u16 16) u80 80),Z300,Z300⟩,(R u29 Z1502 29),Z3323,(R Z5005 u96 96)⟩,⟨Z509,(R u109 Z1906 109),Z3767,(R Z5211 u96 96)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u109 Z2319 109),(R (R Z4338 u39 39) u103 103),(R (R Z5482 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R (R (R Z5727 u39 39) u96 96) u103 103) u112 112),(R u84 Z179 84),(R u84 Z179 84)⟩,Z1342,(R u128 (R u120 Z2868 120) 128),(R (R Z4858 u96 96) u127 127)⟩,⟨(R Z351 u103 103),(R u49 (R u1 Z1679 1) 49),Z3452,Z5064⟩,⟨Z547,Z1976,Z3830,(R (R (R Z5239 u26 26) u39 39) u103 103)⟩,⟨(R u84 Z967 84),(R u113 Z2510 113),(R (R Z4449 u26 26) u112 112),(R Z5535 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5592 u26 26),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u93 Z1083 93),(R u113 Z2558 113),Z4736⟩,⟨⟨Z256,(R (R (R (R Z6786 u16 16) u44 44) u80 80) u108 108),Z256,Z256⟩,Z1406,Z2999,(R Z4926 u96 96)⟩,⟨(R u65 Z434 65),Z1799,Z3595,(R Z5114 u127 127)⟩,⟨(R (R Z613 u80 80) u108 108),Z2146,Z3882,(R Z5302 u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z5627 u26 26) u39 39) u103 103) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u24 Z1152 24),(R (R (R u52 (R Z2650 u20 20) 52) u56 56) u60 60),Z4772⟩,⟨⟨Z288,(R (R (R (R Z7195 u16 16) u44 44) u80 80) u108 108),Z288,Z288⟩,(R u84 Z1453 84),(R u124 (R (R Z3102 u108 108) u116 116) 124),(R Z4974 u112 112)⟩,⟨Z495,Z1848,Z3716,(R Z5142 u96 96)⟩,⟨(R (R (R (R Z748 u13 13) u16 16) u31 31) u47 47),(R (R Z2211 u44 44) u47 47),(R (R Z4160 u39 39) u103 103),Z5448⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5680 u39 39) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u24 Z1215 24),Z2770,(R Z4831 u26 26)⟩,⟨⟨Z314,(R (R (R (R Z7461 u16 16) u44 44) u80 80) u108 108),Z314,Z314⟩,(R u62 (R u29 Z1509 29) 62),Z3339,(R (R Z5013 u39 39) u103 103)⟩,⟨Z519,Z1934,Z3793,(R Z5221 u127 127)⟩,⟨(R (R Z907 u20 20) u26 26),(R u109 Z2362 109),(R Z4369 u26 26),(R (R Z5502 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z5760 u127 127),(R u84 Z183 84),(R u84 Z183 84)⟩,Z1347,(R u49 Z2895 49),(R (R Z4877 u39 39) u103 103)⟩,⟨(R u24 Z359 24),Z1723,Z3462,Z5088⟩,⟨Z554,Z2045,Z3852,(R (R Z5250 u39 39) u103 103)⟩,⟨(R u84 Z971 84),(R u113 Z2514 113),(R (R (R Z4521 u39 39) u96 96) u103 103),(R (R Z5551 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5599 u26 26) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1105,(R u52 (R u49 Z2578 49) 52),Z4742⟩,⟨⟨Z264,(R (R Z6935 u16 16) u80 80),Z264,Z264⟩,Z1410,Z3017,(R Z4932 u112 112)⟩,⟨Z459,(R Z1813 u103 103),Z3615,(R (R (R Z5119 u26 26) u39 39) u103 103)⟩,⟨(R (R Z617 u80 80) u108 108),(R (R Z2159 u44 44) u46 46),Z3990,Z5425⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5642 u26 26) u127 127),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1164,(R u49 Z2687 49),(R Z4800 u26 26)⟩,⟨⟨Z292,(R (R Z7414 u16 16) u80 80),Z292,Z292⟩,(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R Z4990 u26 26) u127 127)⟩,⟨Z499,(R (R Z1868 u108 108) u116 116),Z3758,Z5159⟩,⟨(R (R Z773 u77 77) u80 80),(R Z2238 u108 108),Z4197,(R Z5457 u96 96)⟩⟩,⟨⟨⟨Z159,(R (R (R Z5709 u39 39) u96 96) u103 103),Z159,Z159⟩,(R u93 Z1286 93),(R Z2785 u126 126),Z4840⟩,⟨⟨Z329,(R (R (R (R Z7472 u16 16) u44 44) u80 80) u108 108),Z329,Z329⟩,(R u93 Z1534 93),Z3395,(R (R (R Z5031 u39 39) u103 103) u112 112)⟩,⟨Z536,(R Z1950 u46 46),Z3811,Z5226⟩,⟨(R u84 Z923 84),(R (R (R (R Z2457 u16 16) u44 44) u46 46) u47 47),(R Z4420 u127 127),(R Z5515 u26 26)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z5790 u39 39) u103 103),(R u84 Z187 84),(R u84 Z187 84)⟩,Z1354,(R Z2942 u125 125),Z4904⟩,⟨(R Z375 u16 16),Z1749,Z3498,Z5093⟩,⟨Z558,(R u120 Z2072 120),Z3857,(R (R (R Z5260 u39 39) u96 96) u103 103)⟩,⟨(R u84 Z1018 84),(R u113 Z2521 113),(R (R Z4592 u39 39) u103 103),(R Z5558 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R (R Z5607 u26 26) u96 96) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1142 u88 88),(R u113 Z2612 113),Z4754⟩,⟨⟨Z277,(R (R Z6941 u16 16) u80 80),Z277,Z277⟩,Z1419,(R u124 Z3028 124),(R Z4955 u96 96)⟩,⟨Z472,Z1818,Z3620,Z5128⟩,⟨Z714,(R Z2183 u108 108),(R Z4048 u127 127),(R (R Z5432 u26 26) u96 96)⟩⟩,⟨⟨⟨Z113,(R Z5656 u96 96),Z113,Z113⟩,(R Z1195 u88 88),(R u62 Z2742 62),(R Z4812 u127 127)⟩,⟨⟨Z296,(R (R Z7444 u16 16) u80 80),Z296,Z296⟩,(R u93 Z1489 93),(R (R (R Z3237 u31 31) u47 47) u61 61),Z4996⟩,⟨Z504,(R u45 Z1879 45),Z3762,(R (R (R Z5171 u39 39) u103 103) u127 127)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u109 Z2313 109),(R Z4318 u26 26),(R (R Z5473 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R Z5719 u96 96),(R u84 Z175 84),(R u84 Z175 84)⟩,Z1304,(R (R Z2810 u39 39) u56 56),(R Z4849 u96 96)⟩,⟨Z340,(R (R (R Z1629 u16 16) u31 31) u64 64),Z3430,Z5059⟩,⟨Z543,Z1972,Z3822,(R Z5234 u127 127)⟩,⟨Z929,(R u49 Z2505 49),(R (R (R Z4437 u26 26) u39 39) u103 103),Z5525⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z5806 u127 127),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1358,(R (R Z2970 u26 26) u60 60),(R Z4910 u96 96)⟩,⟨(R (R Z400 u80 80) u88 88),Z1756,Z3546,Z5103⟩,⟨Z568,(R u45 Z2084 45),Z3873,Z5268⟩,⟨(R (R (R u84 Z1040 84) u88 88) u116 116),(R u52 (R u49 Z2526 49) 52),(R (R Z4624 u39 39) u103 103),Z5566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5587 u26 26) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u93 Z1076 93),(R u113 Z2555 113),(R Z4676 u112 112)⟩,⟨⟨Z247,(R (R (R (R Z5831 u39 39) u103 103) u112 112) u127 127),Z247,Z247⟩,Z1370,(R u124 Z2988 124),Z4922⟩,⟨(R u1 Z408 1),Z1763,Z3585,Z5108⟩,⟨(R (R Z591 u16 16) u44 44),(R u109 Z2121 109),Z3879,(R (R Z5286 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5624 u26 26) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1147 u88 88),(R u113 Z2617 113),Z4769⟩,⟨⟨Z285,(R (R Z7074 u16 16) u80 80),Z285,Z285⟩,(R u84 Z1447 84),(R Z3051 u127 127),Z4970⟩,⟨Z489,(R u52 Z1830 52),Z3668,(R Z5138 u96 96)⟩,⟨(R Z722 u77 77),(R Z2188 u108 108),(R Z4117 u127 127),(R Z5443 u96 96)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5674,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u24 Z1203 24),(R Z2757 u56 56),(R Z4826 u26 26)⟩,⟨⟨Z302,(R (R Z7453 u16 16) u80 80),Z302,Z302⟩,(R u29 Z1503 29),Z3325,(R Z5006 u96 96)⟩,⟨Z512,Z1924,Z3769,Z5213⟩,⟨(R u113 (R u65 Z875 65) 113),(R u109 Z2322 109),(R (R Z4340 u39 39) u103 103),(R (R (R Z5483 u39 39) u103 103) u112 112)⟩⟩,⟨⟨⟨Z180,(R (R (R (R Z5731 u39 39) u96 96) u103 103) u127 127),Z180,Z180⟩,Z1343,(R u128 (R u120 Z2874 120) 128),(R (R Z4860 u39 39) u103 103)⟩,⟨(R Z352 u103 103),(R u113 (R u65 Z1695 65) 113),Z3456,(R (R Z5065 u39 39) u103 103)⟩,⟨Z548,Z2030,Z3842,(R (R Z5242 u26 26) u112 112)⟩,⟨(R u84 Z968 84),(R u113 Z2511 113),(R Z4469 u96 96),(R Z5536 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5593 u26 26) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1095,Z2575,Z4737⟩,⟨⟨Z261,(R (R Z6841 u44 44) u108 108),Z261,Z261⟩,Z1407,Z3011,Z4928⟩,⟨(R u65 Z440 65),Z1800,Z3596,(R Z5115 u26 26)⟩,⟨(R (R Z614 u80 80) u108 108),Z2156,Z3883,Z5419⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z5631 u26 26) u39 39) u103 103) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u24 Z1154 24),(R (R u52 (R Z2651 u20 20) 52) u56 56),(R Z4773 u96 96)⟩,⟨⟨Z289,(R (R Z7197 u16 16) u80 80),Z289,Z289⟩,(R u124 (R u84 Z1454 84) 124),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R Z4978 u127 127)⟩,⟨Z496,Z1851,Z3733,(R (R Z5147 u96 96) u127 127)⟩,⟨Z767,(R (R Z2212 u44 44) u47 47),(R Z4170 u112 112),(R Z5449 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5682 u39 39) u103 103) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R u24 (R Z1224 u20 20) 24) u56 56),(R u120 Z2772 120),(R (R Z4837 u26 26) u127 127)⟩,⟨⟨Z317,(R (R (R (R Z7469 u16 16) u44 44) u80 80) u108 108),Z317,Z317⟩,(R u62 (R u29 Z1510 29) 62),Z3340,(R (R Z5021 u39 39) u103 103)⟩,⟨Z522,Z1937,Z3794,(R Z5222 u26 26)⟩,⟨(R u84 Z920 84),(R u109 Z2364 109),Z4373,(R Z5512 u26 26)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R (R Z5763 u39 39) u103 103) u112 112),(R u84 Z184 84),(R u84 Z184 84)⟩,Z1350,(R u49 Z2902 49),(R (R (R Z4878 u39 39) u103 103) u112 112)⟩,⟨(R u24 Z363 24),Z1729,Z3465,(R Z5089 u26 26)⟩,⟨Z555,Z2048,Z3853,(R Z5257 u127 127)⟩,⟨Z979,(R u113 Z2515 113),(R (R (R Z4522 u39 39) u96 96) u103 103),Z5552⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z5600 u26 26) u39 39) u96 96) u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u24 Z1107 24),(R u52 (R u49 Z2579 49) 52),(R (R Z4743 u39 39) u103 103)⟩,⟨⟨Z267,(R (R Z6937 u16 16) u80 80),Z267,Z267⟩,Z1411,Z3018,(R Z4936 u127 127)⟩,⟨Z460,(R Z1814 u103 103),Z3616,(R (R Z5122 u26 26) u112 112)⟩,⟨Z671,Z2170,Z3993,(R Z5426 u112 112)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z5646 u26 26) u112 112) u127 127),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1186,(R u49 Z2693 49),Z4801⟩,⟨⟨Z293,(R (R (R (R Z7416 u16 16) u44 44) u80 80) u108 108),Z293,Z293⟩,(R u93 Z1484 93),(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z4991 u96 96)⟩,⟨Z501,(R (R Z1869 u108 108) u116 116),Z3759,(R Z5164 u127 127)⟩,⟨(R (R Z774 u77 77) u80 80),(R Z2239 u108 108),(R Z4201 u26 26),(R Z5458 u96 96)⟩⟩,⟨⟨⟨Z172,(R Z5711 u96 96),Z172,Z172⟩,(R u93 Z1287 93),Z2787,(R (R Z4841 u39 39) u103 103)⟩,⟨⟨Z331,(R (R Z7480 u16 16) u80 80),Z331,Z331⟩,(R u93 Z1590 93),Z3417,(R (R (R Z5035 u39 39) u103 103) u127 127)⟩,⟨Z539,Z1963,Z3813,(R (R Z5227 u39 39) u103 103)⟩,⟨(R u84 Z924 84),(R (R (R (R (R Z2458 u16 16) u44 44) u46 46) u47 47) u64 64),(R Z4430 u26 26),(R (R Z5520 u26 26) u127 127)⟩⟩,⟨⟨⟨Z189,(R (R (R Z5791 u39 39) u103 103) u112 112),Z189,Z189⟩,Z1355,Z2946,Z4906⟩,⟨Z380,Z1751,Z3519,(R (R Z5094 u39 39) u103 103)⟩,⟨Z562,(R u120 Z2075 120),Z3861,(R Z5261 u96 96)⟩,⟨(R (R u84 Z1036 84) u88 88),(R u52 (R u49 Z2523 49) 52),Z4596,(R (R Z5560 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R (R Z5609 u26 26) u39 39) u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1143 u88 88),(R u113 Z2613 113),(R Z4755 u26 26)⟩,⟨⟨Z281,(R (R Z6942 u16 16) u80 80),Z281,Z281⟩,(R (R (R Z1437 u20 20) u26 26) u60 60),(R u124 Z3029 124),Z4957⟩,⟨Z477,(R u52 Z1821 52),Z3633,Z5129⟩,⟨(R (R Z718 u77 77) u80 80),(R Z2184 u108 108),Z4065,(R (R (R Z5435 u26 26) u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5658 u96 96) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1196 u88 88),(R u62 Z2743 62),(R Z4813 u26 26)⟩,⟨⟨Z297,(R (R Z7445 u16 16) u80 80),Z297,Z297⟩,(R u93 Z1490 93),Z3317,(R Z5001 u127 127)⟩,⟨Z505,(R u45 Z1880 45),Z3763,Z5208⟩,⟨(R u49 (R u1 Z849 1) 49),(R u109 Z2314 109),(R Z4325 u96 96),Z5475⟩⟩,⟨⟨⟨Z176,(R (R Z5724 u96 96) u127 127),Z176,Z176⟩,Z1335,(R u120 Z2817 120),(R Z4850 u96 96)⟩,⟨Z343,(R u49 (R u1 Z1669 1) 49),Z3434,(R Z5060 u26 26)⟩,⟨Z544,Z1973,Z3823,(R Z5235 u26 26)⟩,⟨Z934,(R u113 Z2506 113),(R (R (R Z4438 u26 26) u39 39) u103 103),(R Z5527 u112 112)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5810 u112 112) u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1359,(R u124 Z2975 124),Z4912⟩,⟨(R Z402 u88 88),Z1759,Z3553,(R Z5104 u96 96)⟩,⟨Z579,(R u45 Z2095 45),Z3874,(R (R Z5277 u39 39) u103 103)⟩,⟨(R (R (R u84 Z1041 84) u88 88) u116 116),(R u49 Z2527 49),(R (R (R Z4629 u39 39) u103 103) u112 112),(R Z5567 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5589 u26 26),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u93 Z1077 93),(R u113 Z2556 113),Z4733⟩,⟨⟨Z249,(R (R Z6733 u16 16) u80 80),Z249,Z249⟩,Z1376,Z2992,Z4923⟩,⟨(R u1 Z414 1),Z1785,Z3589,Z5109⟩,⟨Z593,(R u109 Z2122 109),Z3880,(R (R (R Z5287 u39 39) u103 103) u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5625 u26 26) u39 39) u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1148,(R Z2626 u116 116),Z4770⟩,⟨⟨Z286,(R (R (R (R Z7075 u16 16) u44 44) u80 80) u108 108),Z286,Z286⟩,(R u124 (R u84 Z1448 84) 124),(R u128 (R u124 Z3079 124) 128),(R (R Z4971 u39 39) u103 103)⟩,⟨Z491,(R u52 Z1834 52),Z3675,(R Z5139 u96 96)⟩,⟨Z724,Z2189,(R Z4120 u127 127),Z5445⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5675 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u24 Z1204 24),(R u120 Z2763 120),(R (R Z4827 u26 26) u96 96)⟩,⟨⟨Z305,(R (R (R (R Z7454 u16 16) u44 44) u80 80) u108 108),Z305,Z305⟩,(R u62 (R u29 Z1504 29) 62),Z3331,(R (R Z5007 u96 96) u112 112)⟩,⟨Z513,Z1927,Z3771,(R (R Z5214 u39 39) u103 103)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R Z4365 u127 127),(R (R (R Z5487 u39 39) u103 103) u127 127)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z5732 u96 96),(R u84 Z181 84),(R u84 Z181 84)⟩,Z1344,(R u128 (R u120 Z2880 120) 128),(R Z4867 u127 127)⟩,⟨Z353,(R u113 (R u65 Z1701 65) 113),Z3458,(R Z5068 u112 112)⟩,⟨Z550,Z2041,Z3847,(R (R Z5246 u26 26) u127 127)⟩,⟨(R u84 Z969 84),(R u113 Z2512 113),(R Z4496 u112 112),(R (R Z5537 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5597 u26 26) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u24 Z1098 24),(R u52 (R u49 Z2576 49) 52),(R Z4738 u26 26)⟩,⟨⟨Z262,(R (R Z6849 u44 44) u108 108),Z262,Z262⟩,Z1408,Z3012,(R (R Z4929 u39 39) u103 103)⟩,⟨(R u65 Z446 65),Z1811,Z3613,(R (R Z5116 u26 26) u96 96)⟩,⟨(R Z615 u108 108),(R (R Z2157 u44 44) u46 46),Z3885,(R (R Z5423 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5632 u26 26),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u24 Z1155 24),(R (R u52 (R Z2652 u20 20) 52) u60 60),(R (R Z4776 u39 39) u103 103)⟩,⟨⟨Z290,(R (R Z7402 u16 16) u80 80),Z290,Z290⟩,(R u124 Z1455 124),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R (R Z4983 u26 26) u39 39) u103 103)⟩,⟨Z497,(R (R Z1865 u108 108) u116 116),Z3735,(R (R Z5149 u39 39) u103 103)⟩,⟨(R (R Z771 u77 77) u80 80),Z2235,(R Z4172 u112 112),(R Z5453 u127 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5686 u39 39) u103 103) u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1278 u26 26),(R u120 Z2773 120),(R Z4838 u96 96)⟩,⟨⟨(R Z323 u39 39),(R (R (R (R Z7470 u16 16) u44 44) u80 80) u108 108),(R Z323 u39 39),(R Z323 u39 39)⟩,(R u93 Z1531 93),Z3385,(R Z5028 u127 127)⟩,⟨Z525,Z1940,Z3797,Z5223⟩,⟨(R u84 Z921 84),(R u109 Z2421 109),Z4385,(R (R (R Z5513 u26 26) u39 39) u103 103)⟩⟩,⟨⟨⟨Z185,(R (R (R Z5767 u39 39) u103 103) u127 127),Z185,Z185⟩,Z1351,(R u113 Z2927 113),(R (R (R Z4882 u39 39) u103 103) u127 127)⟩,⟨(R u24 Z369 24),Z1730,Z3467,Z5090⟩,⟨Z556,(R u120 Z2068 120),Z3854,(R Z5258 u96 96)⟩,⟨Z980,(R u113 Z2517 113),(R (R (R Z4524 u39 39) u96 96) u103 103),Z5553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5601 u26 26) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u24 Z1111 24),(R u49 Z2586 49),(R Z4750 u127 127)⟩,⟨⟨Z275,(R (R Z6938 u16 16) u80 80),Z275,Z275⟩,Z1412,(R Z3021 u60 60),Z4952⟩,⟨Z466,Z1815,Z3618,(R (R Z5126 u26 26) u127 127)⟩,⟨(R (R (R Z694 u13 13) u16 16) u46 46),Z2179,(R Z3998 u26 26),(R Z5430 u127 127)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5654 u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1191,(R Z2731 u125 125),(R Z4802 u96 96)⟩,⟨⟨Z294,(R (R Z7419 u16 16) u80 80),Z294,Z294⟩,(R u93 Z1485 93),(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),(R (R Z4994 u39 39) u103 103)⟩,⟨Z502,(R (R Z1870 u108 108) u116 116),Z3760,(R (R Z5166 u39 39) u103 103)⟩,⟨(R Z776 u77 77),(R Z2240 u108 108),(R Z4236 u112 112),(R (R Z5459 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R (R Z5717 u39 39) u96 96) u103 103),(R u84 Z173 84),(R u84 Z173 84)⟩,(R u93 Z1292 93),Z2802,Z4842⟩,⟨⟨Z332,(R (R Z7734 u44 44) u108 108),Z332,Z332⟩,(R u93 Z1591 93),Z3424,(R Z5041 u127 127)⟩,⟨Z541,Z1969,Z3820,Z5229⟩,⟨Z926,(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R Z4433 u26 26),Z5523⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z5795 u39 39) u103 103) u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1356,(R u62 Z2952 62),Z4907⟩,⟨Z386,Z1753,Z3521,(R Z5101 u127 127)⟩,⟨Z564,(R (R Z2078 u103 103) u112 112),Z3866,(R Z5262 u96 96)⟩,⟨(R (R (R u84 Z1037 84) u88 88) u116 116),(R u52 (R u49 Z2524 49) 52),Z4597,(R (R (R Z5561 u39 39) u103 103) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R (R Z5617 u26 26) u39 39) u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1144 u88 88),(R u113 Z2614 113),Z4756⟩,⟨⟨Z282,(R (R Z7069 u16 16) u80 80),Z282,Z282⟩,(R u84 Z1441 84),(R u124 Z3033 124),(R (R Z4958 u39 39) u103 103)⟩,⟨(R Z483 u26 26),Z1822,Z3649,(R (R Z5130 u39 39) u103 103)⟩,⟨(R (R Z719 u77 77) u80 80),(R Z2185 u108 108),(R Z4070 u26 26),(R Z5437 u26 26)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5662 u96 96) u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1197 u88 88),(R u62 Z2751 62),Z4814⟩,⟨⟨Z298,(R (R (R (R Z7446 u16 16) u44 44) u80 80) u108 108),Z298,Z298⟩,(R u93 Z1493 93),Z3318,(R Z5003 u96 96)⟩,⟨Z506,(R Z1894 u39 39),Z3764,(R Z5209 u26 26)⟩,⟨(R u49 (R u1 Z850 1) 49),(R u109 Z2315 109),(R Z4326 u96 96),(R Z5480 u127 127)⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R (R Z5725 u39 39) u96 96) u103 103),(R u84 Z177 84),(R u84 Z177 84)⟩,Z1336,(R u120 Z2820 120),(R (R (R Z4851 u39 39) u96 96) u103 103)⟩,⟨(R Z349 u103 103),(R u49 (R u1 Z1675 1) 49),Z3437,Z5061⟩,⟨Z545,Z1974,Z3824,(R (R Z5236 u26 26) u96 96)⟩,⟨Z955,(R u113 Z2507 113),(R Z4442 u26 26),(R Z5531 u127 127)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R Z5818 u39 39) u103 103) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1360,(R u124 Z2976 124),(R (R Z4913 u39 39) u103 103)⟩,⟨(R (R Z403 u80 80) u88 88),Z1760,Z3555,Z5105⟩,⟨(R (R Z587 u16 16) u44 44),(R u109 Z2110 109),Z3875,Z5278⟩,⟨(R u29 Z1044 29),(R u49 Z2532 49),(R (R (R Z4631 u39 39) u103 103) u112 112),(R Z5571 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17400 ok17400)
