import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s35261 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342697) (lf 7305658333195195957270) (lf 57349)) (node (lf 88859811084653856798556166) (lf 100066027552796) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15369674949) (lf 112163071557696) (lf 15369674949) (lf 15369674949)) (node (lf 1892455) (lf 138001997725766) (lf 1892455) (lf 1892455))) (node (node (lf 13356032135) (lf 112163272884264) (lf 127556503011396) (lf 13356032135)) (node (lf 105015105872015) (lf 864777998195752990) (lf 105015105872015) (lf 105015105872015)) (node (lf 100948774286038799349235726) (lf 16845438984) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584194641) (lf 108860778528776) (lf 7584194641) (lf 7584194641))) (node (node (lf 711647915559436422) (lf 131954482479182) (lf 9076770951952484466724) (lf 711647915559436422)) (node (lf 65424767508519) (lf 1080980466318344232) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415255) (lf 1130537656418992142) (lf 135804250415255) (lf 135804250415255)) (node (lf 14020088513050675347516) (lf 108861046964236) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3825377289) (lf 95667175931950) (lf 1098986069003206724) (lf 3825377289)) (node (lf 1466523) (lf 7822284274044454305838) (lf 1466523) (lf 1466523)) (node (lf 14832803997) (lf 882795697320525860) (lf 14832803997) (lf 14832803997)) (node (lf 3522869) (lf 9002839848374808018958) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1335435) (lf 3539321) (lf 1107967979624726550) (lf 1335435)) (node (lf 2751782921) (lf 954848891231698972) (lf 2751782921) (lf 2751782921)) (node (lf 1035945575395639430) (lf 12885917760) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911015) (lf 17181925456) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624270987) (lf 107213927071788) (lf 884816) (lf 13624270987)) (node (lf 4362444841) (lf 963857189998084126) (lf 4362444841) (lf 4362444841)) (node (lf 16309199059) (lf 85221278842888) (lf 16309199059) (lf 16309199059)) (node (lf 2007157) (lf 9076536749378697986056) (lf 2007157) (lf 2007157))) (node (node (lf 14161191059) (lf 123156242071648) (lf 9076689888258703278118) (lf 14161191059)) (node (lf 135801968418967) (lf 95669054717996) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510288981) (lf 85222084149268) (lf 6510288981) (lf 6510288981)) (node (lf 3449251) (lf 9002839847275296391180) (lf 3449251) (lf 3449251))) (node (node (lf 1269899) (lf 954875280852942924) (lf 118754504278096) (lf 1269899)) (node (lf 8389107741) (lf 954858786836348974) (lf 8389107741) (lf 8389107741)) (node (lf 12986944728738600517712) (lf 882796796832153638) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3342661) (lf 107762072190996) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9463472261) (lf 98966986424372) (lf 11006509092) (lf 9463472261)) (node (lf 1400875) (lf 963857187447570462) (lf 1400875) (lf 1400875)) (node (lf 127557845942408) (lf 1080980466318344270) (lf 127557845942408) (lf 127557845942408)) (node (lf 1126030764498567338) (lf 138005084799084) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 112711552835723) (lf 98966986260532) (lf 16375513196) (lf 112711552835723)) (node (lf 16308920467) (lf 819750793317302312) (lf 16308920467) (lf 16308920467)) (node (lf 102762974726246480931749908) (lf 828747552983023628) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986896983) (lf 7969822176946659196936) (lf 7986896983) (lf 7986896983))) (node (node (lf 117110136348821) (lf 864776900026302492) (lf 882806689282687032) (lf 117110136348821)) (node (lf 4362543157) (lf 105564659515436) (lf 4362543157) (lf 4362543157)) (node (lf 680011) (lf 1107967979960582166) (lf 680011) (lf 680011)) (node (lf 3408153) (lf 82472901722126) (lf 3408153) (lf 3408153))) (node (node (lf 86441664369572064459407374) (lf 711654508266242076) (lf 9076843038133824847960) (lf 86441664369572064459407374)) (node (lf 12819292335) (lf 8265060178308352278580) (lf 12819292335) (lf 12819292335)) (node (lf 1892581) (lf 891813891691561016) (lf 1892581) (lf 1892581)) (node (lf 3277139) (lf 9002893894868871446548) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1543626759) (lf 954870333855924252) (lf 134151559610406) (lf 1543626759)) (node (lf 95119232770189) (lf 8855220868584682405918) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947084) (lf 14228095060) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507192058031) (lf 666607517010395144) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7527046286980976582788) (lf 13087801408) (lf 1153012775078117412) (lf 7527046286980976582788)) (node (lf 103916265447589) (lf 963875879145439272) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002018649834291348) (lf 16845488142) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986913337) (lf 1098953083654373384) (lf 7986913337) (lf 7986913337))) (node (node (lf 118209782145171) (lf 98965710602280) (lf 140749837041720) (lf 118209782145171)) (node (lf 499763) (lf 8855401020266358947884) (lf 499763) (lf 499763)) (node (lf 9224371956932425629850) (lf 15570526312) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3326245) (lf 130851414065166) (lf 3326245) (lf 3326245))) (node (node (lf 88253503491431971867082756) (lf 7084324429206577840156) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 581699) (lf 8265006136212335362102) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 1130522266879852612) (lf 7852597349) (lf 7852597349)) (node (lf 3375457) (lf 91269531746326) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 548871) (lf 3309933) (lf 7305739397988488773654) (lf 548871)) (node (lf 127005875364007) (lf 7896071240443822080028) (lf 127005875364007) (lf 127005875364007)) (node (lf 125908377182341) (lf 105561438404672) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449927751) (lf 1130538759688732742) (lf 7449927751) (lf 7449927751))) (node (node (lf 1188972292462395396) (lf 10939760680) (lf 135253084520516) (lf 1188972292462395396)) (node (lf 855780147877691534) (lf 8855355976573503766558) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 62127843434573) (lf 1130494775062216712) (lf 62127843434573) (lf 62127843434573)) (node (lf 17181843694) (lf 9127690248) (lf 17181843694) (lf 17181843694))) (node (node (lf 783713206178758790) (lf 963886874261880899) (lf 1071946878650515492) (lf 783713206178758790)) (node (lf 93696104703966975552176150) (lf 117656066375720) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798002144061571270) (lf 9933119508) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303419248833) (lf 9396125708) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1261038683465875464) (lf 11678122030) (lf 9076770969544670511172) (lf 1261038683465875464)) (node (lf 2056347) (lf 105564793733166) (lf 2056347) (lf 2056347)) (node (lf 6510338135) (lf 1044925283906158628) (lf 6510338135) (lf 6510338135)) (node (lf 3359035) (lf 972855590743834638) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 9002983967960930648086) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 117658213859356) (lf 57727112241161) (lf 57727112241161)) (node (lf 15638143175) (lf 7896161338824648720460) (lf 15638143175) (lf 15638143175)) (node (lf 9076870068535266164902) (lf 1130534362850115672) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 24740957888523) (lf 11543273516) (lf 2097232) (lf 24740957888523)) (node (lf 1369129474180087848) (lf 123155906297886) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 16309182611) (lf 1130537656016338952) (lf 16309182611) (lf 16309182611)) (node (lf 8389566549) (lf 7305658325498614562824) (lf 8389566549) (lf 8389566549))) (node (node (lf 1220629) (lf 131952335093872) (lf 1071947978161913894) (lf 1220629)) (node (lf 9076653869361651925142) (lf 8855247897879028072492) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622509781) (lf 1098963531162615828) (lf 123709622509781) (lf 123709622509781)) (node (lf 3178761) (lf 891789699281633292) (lf 3178761) (lf 3178761))) (node (node (lf 10478164998020038606860) (lf 131951059927118) (lf 140751984590928) (lf 10478164998020038606860)) (node (lf 12685058221) (lf 1008901982364893230) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401323098192) (lf 1130522264866586662) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3293511) (lf 127553281785876) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10000375941) (lf 117657408553027) (lf 130852890460196) (lf 10000375941)) (node (lf 11745468587) (lf 6420241643651337650206) (lf 11745468587) (lf 11745468587)) (node (lf 15772262603) (lf 14362001486) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930605) (lf 1130538762373087342) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 95118293082253) (lf 12214255651) (lf 17181818990) (lf 95118293082253)) (node (lf 31339638464533) (lf 819754091852234792) (lf 31339638464533) (lf 31339638464533)) (node (lf 117112149942421) (lf 137998105182220) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986667575) (lf 9002839845076273135624) (lf 7986667575) (lf 7986667575))) (node (node (lf 954862087519248530) (lf 86871082598430) (lf 8560181064089500958776) (lf 954862087519248530)) (node (lf 466997) (lf 8265060173910305767468) (lf 466997) (lf 466997)) (node (lf 1810635) (lf 11141341222) (lf 1810635) (lf 1810635)) (node (lf 3440925) (lf 7969669057857863204878) (lf 3440925) (lf 3440925))) (node (node (lf 999903581552459926) (lf 810733698323644444) (lf 9076897081329353392216) (lf 999903581552459926)) (node (lf 4362592313) (lf 12080234548) (lf 4362592313) (lf 4362592313)) (node (lf 1876131) (lf 1044936279022436408) (lf 1876131) (lf 1876131)) (node (lf 3424597) (lf 1071938082557263892) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4764917767) (lf 107212853706780) (lf 108863999754296) (lf 4764917767)) (node (lf 95119165653132) (lf 7822230222052832739358) (lf 95119165653132) (lf 95119165653132)) (node (lf 990904631520952460) (lf 14362312790) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 131957436268718) (lf 82472499068936) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 43433863667727) (lf 963882476215304259) (lf 8560118002699601379364) (lf 43433863667727)) (node (lf 134702591025317) (lf 12885426216) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426915254295) (lf 1130504671069667342) (lf 65426915254295) (lf 65426915254295)) (node (lf 7852597337) (lf 1153049057083326472) (lf 7852597337) (lf 7852597337))) (node (node (lf 118209782145159) (lf 131951059927080) (lf 9076770962947600744504) (lf 118209782145159)) (node (lf 417835) (lf 1008900882853265452) (lf 417835) (lf 417835)) (node (lf 8389402717) (lf 15973179502) (lf 8389402717) (lf 8389402717)) (node (lf 3309863) (lf 6789140487533087719438) (lf 3309863) (lf 3309863))) (node (node (lf 99517413499013) (lf 94568469331996) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630403) (lf 963870381587415094) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 138001863508036) (lf 7315693637) (lf 7315693637)) (node (lf 3490145) (lf 10066984982) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 9076626829067826954262) (lf 1204357)) (node (lf 1035923583015338118) (lf 7822338307344378200092) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 47834057990151) (lf 954868682440998976) (lf 47834057990151) (lf 47834057990151)) (node (lf 6912794663) (lf 138004279394384) (lf 6912794663) (lf 6912794663))) (node (node (lf 1138699) (lf 783720904101576748) (lf 127556637229126) (lf 1138699)) (node (lf 1071961176664227982) (lf 963857187447881758) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1513262256791076940) (lf 1130511267736879112) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 7986913395) (lf 6125057697579801018376) (lf 7986913395) (lf 7986913395))) (node (node (lf 79724123619464) (lf 116561319788628) (lf 7305739406784581795878) (lf 79724123619464)) (node (lf 135802102669491) (lf 15033172008) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798002144061472918) (lf 1130494775867523092) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303352131776) (lf 6789140486433576091660) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1261056277933621256) (lf 12080775220) (lf 972886377069412422) (lf 1261056277933621256)) (node (lf 4362575917) (lf 112161863598126) (lf 4362575917) (lf 4362575917)) (node (lf 6376054815) (lf 1071946881670430756) (lf 6376054815) (lf 6376054815)) (node (lf 3440961) (lf 1098956382189486094) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483101701) (lf 3506557) (lf 1071939182069121046) (lf 2483101701)) (node (lf 31338833158153) (lf 131951865233436) (lf 31338833158153) (lf 31338833158153)) (node (lf 14564237449) (lf 117661435084876) (lf 14564237449) (lf 14564237449)) (node (lf 13282160193960349040680) (lf 138004279427176) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 9887797121270128132100) (lf 11677319203) (lf 134154915053656) (lf 9887797121270128132100)) (node (lf 1369155863667114024) (lf 783720896249823272) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 64327403610181) (lf 698136016963354636) (lf 64327403610181) (lf 64327403610181)) (node (lf 134706483601589) (lf 747672312182259720) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 5704425477) (lf 1335420) (lf 9002983976757023670310) (lf 5704425477)) (node (lf 1515577) (lf 819749698503360556) (lf 1515577) (lf 1515577)) (node (lf 123159866687700) (lf 1130494776001740822) (lf 123159866687700) (lf 123159866687700)) (node (lf 3326217) (lf 972854492574449676) (lf 3326217) (lf 3326217))) (node (node (lf 990878240020267148) (lf 14228258900) (lf 140753058463824) (lf 990878240020267148)) (node (lf 4362592311) (lf 7084369478396991160372) (lf 4362592311) (lf 4362592311)) (node (lf 123709958095064) (lf 137999850242086) (lf 123709958095064) (lf 123709958095064)) (node (lf 3359055) (lf 135249863294996) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13221666949) (lf 1179715) (lf 101166210285606) (lf 13221666949)) (node (lf 15772016811) (lf 774706002561171486) (lf 15772016811) (lf 15772016811)) (node (lf 44535388921925) (lf 1015886) (lf 44535388921925) (lf 44535388921925)) (node (lf 110016824881924623630630988) (lf 78074452492296) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 112710479093893) (lf 918839882200670272) (lf 6789149506826970382372) (lf 112710479093893)) (node (lf 93091568025198314593337380) (lf 98964368425000) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704738771093) (lf 1130531059214909452) (lf 134704738771093) (lf 134704738771093)) (node (lf 135805189939383) (lf 882780301003620360) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1237015) (lf 864777999537930270) (lf 9076689898154307928120) (lf 1237015)) (node (lf 466985) (lf 954857684640317484) (lf 466985) (lf 466985)) (node (lf 1827019) (lf 16845930564) (lf 1827019) (lf 1827019)) (node (lf 3359007) (lf 91268994875406) (lf 3359007) (lf 3359007))) (node (node (lf 319523) (lf 954848888546983964) (lf 1099009158747635820) (lf 319523)) (node (lf 106115624304824) (lf 117659824472116) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892515) (lf 1071957876786708536) (lf 1892515) (lf 1892515)) (node (lf 3424599) (lf 9002983966861419020308) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10134560903) (lf 774708756708950046) (lf 12348915768) (lf 10134560903)) (node (lf 1433647) (lf 7084369466302363254814) (lf 1433647) (lf 1433647)) (node (lf 120960037978252) (lf 16107143280) (lf 120960037978252) (lf 120960037978252)) (node (lf 62129856946281) (lf 675614716265152520) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 87420906365067) (lf 1080976073842098252) (lf 9076626836764408348708) (lf 87420906365067)) (node (lf 6936804533563976614036) (lf 112158508154920) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426780905495) (lf 137998239399950) (lf 65426780905495) (lf 65426780905495)) (node (lf 1693418338862825528) (lf 9076870015751124008968) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 963870385950048390) (lf 864785696119324716) (lf 9076843020541638803512) (lf 963870385950048390)) (node (lf 1548459) (lf 11543740460) (lf 1548459) (lf 1548459)) (node (lf 6241820701) (lf 16846323828) (lf 6241820701) (lf 6241820701)) (node (lf 3457325) (lf 747675608838094862) (lf 3457325) (lf 3457325))) (node (node (lf 1026915284114751620) (lf 783712105391308828) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 11953940565911115702338) (lf 116560447045686) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 6778560549) (lf 1130538759554515012) (lf 6778560549) (lf 6778560549)) (node (lf 3195235) (lf 130851950936086) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1204359) (lf 3408249) (lf 8560181045397803286550) (lf 1204359)) (node (lf 31338833174565) (lf 1080949679992717340) (lf 31338833174565) (lf 31338833174565)) (node (lf 12027736550504384708614) (lf 1008911877969543232) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257863) (lf 130852286480464) (lf 15638257863) (lf 15638257863))) (node (node (lf 9597722763) (lf 864785690750451747) (lf 135253218738246) (lf 9597722763)) (node (lf 7583686701) (lf 7896161313535881281566) (lf 7583686701) (lf 7583686701)) (node (lf 1728595) (lf 137997836746760) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 8560027915313891016712) (lf 16443662515) (lf 16443662515))) (node (node (lf 1204243) (lf 1008923977362178134) (lf 9076626837863919976486) (lf 1204243)) (node (lf 101717107859607) (lf 7084333445201925619756) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401685) (lf 85222083919892) (lf 5973401685) (lf 5973401685)) (node (lf 3219847) (lf 7231952416195958210572) (lf 3219847) (lf 3219847))) (node (node (lf 221195) (lf 105562780581952) (lf 1044943972449714246) (lf 221195)) (node (lf 4094074909) (lf 11677581358) (lf 4094074909) (lf 4094074909)) (node (lf 14967038111) (lf 1107975678689460260) (lf 14967038111) (lf 14967038111)) (node (lf 3178821) (lf 7969669061156398088212) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630618117) (lf 116561319460899) (lf 91270471270436) (lf 4630618117)) (node (lf 7046897705) (lf 810734797835272222) (lf 7046897705) (lf 7046897705)) (node (lf 118760544960648) (lf 1080976069077368908) (lf 118760544960648) (lf 118760544960648)) (node (lf 7449976939) (lf 1130538761970434152) (lf 7449976939) (lf 7449976939))) (node (node (lf 95117487743115) (lf 918841538447507508) (lf 134155988795496) (lf 95117487743115)) (node (lf 12148170899) (lf 1008900880973791272) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400632900) (lf 738675560435449868) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 134706416484532) (lf 1153012773199069192) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 117108525670547) (lf 85771570970652) (lf 9076870032243798425638) (lf 117108525670547)) (node (lf 4362543159) (lf 7896071249239915102252) (lf 4362543159) (lf 4362543159)) (node (lf 778323) (lf 137998776500246) (lf 778323) (lf 778323)) (node (lf 3244301) (lf 140746884481036) (lf 3244301) (lf 3244301))) (node (node (lf 1302559) (lf 16107307120) (lf 1108016358136594512) (lf 1302559)) (node (lf 4228243487) (lf 8265006135112823734324) (lf 4228243487) (lf 4228243487)) (node (lf 140752589652184) (lf 1130538757541249062) (lf 140752589652184) (lf 140752589652184)) (node (lf 3211601) (lf 747678907372978196) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1006706695) (lf 864780749122306076) (lf 118758396592166) (lf 1006706695)) (node (lf 7315234853) (lf 7084333437505344225310) (lf 7315234853) (lf 7315234853)) (node (lf 59928820162629) (lf 1008922873085821012) (lf 59928820162629) (lf 59928820162629)) (node (lf 61029808201775) (lf 5534689829625983565832) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 7526974222789667537028) (lf 105564056027200) (lf 747687705345048612) (lf 7526974222789667537028)) (node (lf 101716973740181) (lf 1008906378532012072) (lf 101716973740181) (lf 101716973740181)) (node (lf 8117540287063797563540) (lf 1098963530625744908) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1112522164304265398) (lf 972852292208951304) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 5838921751) (lf 86871083286558) (lf 101162318168120) (lf 5838921751)) (node (lf 12416630964) (lf 11543363628) (lf 12416630964) (lf 12416630964)) (node (lf 2056403) (lf 1269840) (lf 2056403) (lf 2056403)) (node (lf 3195173) (lf 9530114062) (lf 3195173) (lf 3195173))) (node (node (lf 1368227) (lf 85770228793372) (lf 1368227) (lf 1368227)) (node (lf 140750441922744) (lf 1080962874937835572) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990819) (lf 891820488761327684) (lf 1990819) (lf 1990819)) (node (lf 3440987) (lf 140747421351956) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11208351879) (lf 10603749406) (lf 17181376568) (lf 11208351879)) (node (lf 7449468943) (lf 100066161770526) (lf 7449468943) (lf 7449468943)) (node (lf 61028331806735) (lf 698139315229851656) (lf 61028331806735) (lf 61028331806735)) (node (lf 7584211049) (lf 90169080578056) (lf 7584211049) (lf 7584211049))) (node (node (lf 96217938927759) (lf 116561319460942) (lf 8781541981979301953572) (lf 96217938927759)) (node (lf 9002857884217955877012) (lf 131948912164904) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441748119) (lf 85221681496078) (lf 119311441748119) (lf 119311441748119)) (node (lf 1024123) (lf 90169349013516) (lf 1024123) (lf 1024123))) (node (node (lf 5972877333) (lf 1080958478233501740) (lf 9076897063737167347768) (lf 5972877333)) (node (lf 1564843) (lf 8264961095818015064110) (lf 1564843) (lf 1564843)) (node (lf 15101305045) (lf 2097403) (lf 15101305045) (lf 15101305045)) (node (lf 3326257) (lf 828740402130911246) (lf 3326257) (lf 3326257))) (node (node (lf 30239724216359) (lf 8264952078723155656732) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115943859833552900) (lf 12214829110) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 138001997496390) (lf 16443547845) (lf 16443547845)) (node (lf 3178857) (lf 7969732112650693017622) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 90117) (lf 3178861) (lf 747680006884605974) (lf 90117)) (node (lf 88859811120682653817520134) (lf 7527136358968959959068) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14295801989) (lf 954868679756595264) (lf 14295801989) (lf 14295801989)) (node (lf 7449944167) (lf 1071965573368102982) (lf 7449944167) (lf 7449944167))) (node (node (lf 7305658333200028598407) (lf 13086867496) (lf 13154222148) (lf 7305658333200028598407)) (node (lf 131404458746023) (lf 105563719991326) (lf 131404458746023) (lf 131404458746023)) (node (lf 100949364644900102929465358) (lf 738675560167014408) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584161873) (lf 9127460872) (lf 7584161873) (lf 7584161873))) (node (node (lf 783705509597364358) (lf 13087244366) (lf 8781695104366632828964) (lf 783705509597364358)) (node (lf 65424633159703) (lf 116556554731560) (lf 65424633159703) (lf 65424633159703)) (node (lf 118211661586583) (lf 1130538755930636302) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020088513050675216444) (lf 9395896332) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 5972860937) (lf 954858788178526254) (lf 1107993268392165444) (lf 5972860937)) (node (lf 2056371) (lf 8265006131814288850990) (lf 2056371) (lf 2056371)) (node (lf 14832738461) (lf 891802896575283236) (lf 14832738461) (lf 14832738461)) (node (lf 3359031) (lf 1153022669206519822) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597579) (lf 3187075) (lf 140747555340310) (lf 1597579)) (node (lf 7046766631) (lf 116558702215196) (lf 7046766631) (lf 7046766631)) (node (lf 14564253893) (lf 1080976068271784012) (lf 14564253893) (lf 14564253893)) (node (lf 16577781959) (lf 1130531064315183192) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624500363) (lf 1080971124496269356) (lf 15972810832) (lf 13624500363)) (node (lf 7583670313) (lf 117658348077086) (lf 7583670313) (lf 7583670313)) (node (lf 14295916691) (lf 137997836976136) (lf 14295916691) (lf 14295916691)) (node (lf 8389566579) (lf 1153011673687425032) (lf 8389566579) (lf 8389566579))) (node (node (lf 12013723795) (lf 123158389555296) (lf 972868784883367974) (lf 12013723795)) (node (lf 135801968320663) (lf 7527082324569524437036) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288981) (lf 137998642282516) (lf 6510288981) (lf 6510288981)) (node (lf 3514795) (lf 7969876222341210996748) (lf 3514795) (lf 3514795))) (node (node (lf 1286173) (lf 1080976070419546188) (lf 1071975465952673872) (lf 1286173)) (node (lf 12953559221) (lf 116559910174766) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457348696) (lf 1130511269750145062) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3162439) (lf 108861583835156) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000343173) (lf 112163273441356) (lf 118758262374436) (lf 10000343173)) (node (lf 3154485291) (lf 1008893184392364062) (lf 3154485291) (lf 3154485291)) (node (lf 1663051) (lf 14227767374) (lf 1663051) (lf 1663051)) (node (lf 68726792478797) (lf 135250333057132) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 86321394720901) (lf 12080930868) (lf 16509747308) (lf 86321394720901)) (node (lf 8929043885775664726162) (lf 1008901980485435432) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726248130400518164) (lf 882790748511567884) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986896951) (lf 8560117987306438590472) (lf 7986896951) (lf 7986896951))) (node (node (lf 117110136283269) (lf 954848892573876252) (lf 9002893914660080746552) (lf 117110136283269)) (node (lf 4362543157) (lf 918828887218683948) (lf 4362543157) (lf 4362543157)) (node (lf 104576584825608356753915930) (lf 140754333909014) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3424537) (lf 6124994650483552600078) (lf 3424537) (lf 3424537))) (node (node (lf 105014031999119) (lf 7895918118056491204636) (lf 1098997064119713880) (lf 105014031999119)) (node (lf 12819292319) (lf 8855355988668131672116) (lf 12819292319) (lf 12819292319)) (node (lf 1925349) (lf 1130512370469748792) (lf 1925349) (lf 1925349)) (node (lf 3293523) (lf 9002902902068126203924) (lf 3293523) (lf 3293523)))) (node (node (node (lf 2617368583) (lf 963856087936163868) (lf 135251071254566) (lf 2617368583)) (node (lf 103915460010125) (lf 783713204902936606) (lf 103915460010125) (lf 103915460010125)) (node (lf 112713566560397) (lf 123159664394326) (lf 112713566560397) (lf 112713566560397)) (node (lf 131957436268774) (lf 7969660047360073564168) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1171471) (lf 112163272900684) (lf 7231952429390097743908) (lf 1171471)) (node (lf 103916265447573) (lf 1008911876090232872) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761367) (lf 738675560569667598) (lf 1761367) (lf 1761367)) (node (lf 7986815065) (lf 140746615816200) (lf 7986815065) (lf 7986815065))) (node (node (lf 100615985488007) (lf 100065222246440) (lf 8560262128882793775160) (lf 100615985488007)) (node (lf 499739) (lf 963864886579478572) (lf 499739) (lf 499739)) (node (lf 1810525) (lf 16846225512) (lf 1810525) (lf 1810525)) (node (lf 3162407) (lf 134149948997646) (lf 3162407) (lf 3162407))) (node (node (lf 88255274378863047984037892) (lf 7527046286976412385308) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 614467) (lf 105565330604086) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 1044942876092203076) (lf 7047258181) (lf 7047258181)) (node (lf 3408225) (lf 101165136543766) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342701) (lf 828744800177422358) (lf 77978150488493595035746308)) (node (lf 127005338427527) (lf 8855301932278463594524) (lf 127005338427527) (lf 127005338427527)) (node (lf 8412670172895966150788) (lf 12885540928) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927719) (lf 140754334302278) (lf 7449927719) (lf 7449927719))) (node (node (lf 9731907719) (lf 13087244328) (lf 17181474884) (lf 9731907719)) (node (lf 1071961176664260774) (lf 918821193724297246) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62128917192783) (lf 828747552714588168) (lf 62128917192783) (lf 62128917192783)) (node (lf 140753663541480) (lf 130851011411976) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 79724190736521) (lf 963886881576763476) (lf 1098968476817391652) (lf 79724190736521)) (node (lf 93696104730989123407757334) (lf 14362001448) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191327264458147414166) (lf 16845537300) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17248944352) (lf 130851279847436) (lf 17248944352) (lf 17248944352))) (node (node (lf 1261056277933637652) (lf 864790094165835828) (lf 1153049061109858372) (lf 1261056277933637652)) (node (lf 9224227824150015983770) (lf 918829986730311726) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510338127) (lf 1130531060825522212) (lf 6510338127) (lf 6510338127)) (node (lf 3350935) (lf 9076770939857856561166) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3416479) (lf 9076770944255903072278) (lf 1089541)) (node (lf 3825541157) (lf 8855446047466539712540) (lf 3825541157) (lf 3825541157)) (node (lf 14564253833) (lf 8855392030659290234956) (lf 14564253833) (lf 14564253833)) (node (lf 1908841) (lf 1130537661385048152) (lf 1908841) (lf 1908841))) (node (node (lf 42333143932939) (lf 13087637548) (lf 127557845188696) (lf 42333143932939)) (node (lf 1369155862459154472) (lf 1080950780309930014) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 8929188018558074372242) (lf 1107970729612066824) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8389566517) (lf 747672310303211528) (lf 8389566517) (lf 8389566517))) (node (node (lf 1946329107) (lf 131954482577520) (lf 1107976775717748774) (lf 1946329107)) (node (lf 9076626847213796245654) (lf 810742499248603180) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564384981) (lf 10403102742) (lf 14564384981) (lf 14564384981)) (node (lf 3211529) (lf 972854491232206860) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663780156267462668) (lf 9664692302) (lf 127550597431376) (lf 85837127663780156267462668)) (node (lf 12685058205) (lf 123156980039726) (lf 12685058205) (lf 12685058205)) (node (lf 141302345490649) (lf 1044926383417786406) (lf 141302345490649) (lf 141302345490649)) (node (lf 3342663) (lf 9932996628) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074117765) (lf 10939924604) (lf 134151425392676) (lf 11074117765)) (node (lf 11611234443) (lf 6641602572536254922782) (lf 11611234443) (lf 11611234443)) (node (lf 13758980235) (lf 15033172046) (lf 13758980235) (lf 13758980235)) (node (lf 62129722466349) (lf 1130538762775740532) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112710479126669) (lf 12215148598) (lf 135256305746036) (lf 112710479126669)) (node (lf 64325255864357) (lf 864790088797028392) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510599237781) (lf 972862741059141644) (lf 121510599237781) (lf 121510599237781)) (node (lf 65428660084791) (lf 9076626821371245559816) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 954862087049461892) (lf 774706006990356510) (lf 891813888537444408) (lf 954862087049461892)) (node (lf 4362543145) (lf 8855355984270085161004) (lf 4362543145) (lf 4362543145)) (node (lf 2056413) (lf 16845684774) (lf 2056413) (lf 2056413)) (node (lf 3473693) (lf 8781325797102559870990) (lf 3473693) (lf 3473693))) (node (node (lf 999903581552459918) (lf 819740897712603164) (lf 1071984262045859944) (lf 999903581552459918)) (node (lf 1441187619047702584) (lf 8265096207105371308084) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925351) (lf 1130531062167699512) (lf 1925351) (lf 1925351)) (node (lf 3539285) (lf 1098959680724140052) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4765048839) (lf 10940022812) (lf 12348686392) (lf 4765048839)) (node (lf 103365704237196) (lf 7896017198347805163550) (lf 103365704237196) (lf 103365704237196)) (node (lf 112713499443340) (lf 1080987064193646688) (lf 112713499443340) (lf 112713499443340)) (node (lf 131957436235950) (lf 6124994647185017716744) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 9961448981879698046982) (lf 963882483530252364) (lf 828752498637864996) (lf 9961448981879698046982)) (node (lf 134702591025301) (lf 954875276826345512) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426781003847) (lf 1130511268139532302) (lf 65426781003847) (lf 65426781003847)) (node (lf 7852597305) (lf 1071931485487726600) (lf 7852597305) (lf 7852597305))) (node (node (lf 819742003734659206) (lf 9664692264) (lf 1044936275868319800) (lf 819742003734659206)) (node (lf 94905178124558540946620442) (lf 123156845821996) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321693) (lf 15972917358) (lf 6510321693) (lf 6510321693)) (node (lf 3326247) (lf 7305649321597894688782) (lf 3326247) (lf 3326247))) (node (node (lf 125906229502117) (lf 6715398554930970476572) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663171) (lf 1080963973643878454) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 1071964473856475204) (lf 7315693605) (lf 7315693605)) (node (lf 3514795) (lf 118757322850326) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3309935) (lf 882787995705966614) (lf 1335429)) (node (lf 1035927981061849222) (lf 918820094212669468) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12027736550504854511682) (lf 116561118134336) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 108203214782563847118569510) (lf 7248412699) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1006739467) (lf 878297596391964716) (lf 13288439878) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 1080950779504345118) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1513271052884099148) (lf 891797947497889800) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 7852679251) (lf 6789140484234552836104) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731948684) (lf 14228414548) (lf 8560118003799113007142) (lf 9731948684)) (node (lf 105015777091751) (lf 131949717749800) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798001593970114710) (lf 882790749048438804) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162371) (lf 7305649320498383061004) (lf 3162371) (lf 3162371))) (node (node (lf 1269787) (lf 864791193677463606) (lf 8560262136579375169606) (lf 1269787)) (node (lf 4362575901) (lf 954858784151945262) (lf 4362575901) (lf 4362575901)) (node (lf 6375989279) (lf 1130534359360454692) (lf 6375989279) (lf 6375989279)) (node (lf 3506497) (lf 82473304375316) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630585349) (lf 3539325) (lf 9003083047152732979222) (lf 4630585349)) (node (lf 57728185999397) (lf 10469998620) (lf 57728185999397) (lf 57728185999397)) (node (lf 15637979273) (lf 8855446073854818779212) (lf 15637979273) (lf 15637979273)) (node (lf 16175145191) (lf 1071984265065775208) (lf 16175145191) (lf 16175145191))) (node (node (lf 9887797121271134789642) (lf 11678277678) (lf 135254426697816) (lf 9887797121271134789642)) (node (lf 3691421747) (lf 810742494416699432) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 698139315498287116) (lf 48933972254741) (lf 48933972254741)) (node (lf 134705544077493) (lf 8781397851398063046664) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 5704687637) (lf 1015875) (lf 9076770953051996094502) (lf 5704687637)) (node (lf 3825655861) (lf 100067101294636) (lf 3825655861) (lf 3825655861)) (node (lf 778333) (lf 882790749182656534) (lf 778333) (lf 778333)) (node (lf 3522827) (lf 9076770938758344933388) (lf 3522827) (lf 3522827))) (node (node (lf 990895282651873428) (lf 14362476630) (lf 130849266565200) (lf 990895282651873428)) (node (lf 4362592303) (lf 8264961099116549947444) (lf 4362592303) (lf 4362592303)) (node (lf 1153045214564942040) (lf 1130534359494672422) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3408207) (lf 17181081620) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13221798021) (lf 1597584) (lf 107763280150566) (lf 13221798021)) (node (lf 8633859947400709554314) (lf 8855211861385427648542) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388921869) (lf 8855401042256591503444) (lf 44535388921869) (lf 44535388921869)) (node (lf 110016382146554406048989228) (lf 6124958618387998687240) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 112711552835717) (lf 105558351282211) (lf 7305658340891777351716) (lf 112711552835717)) (node (lf 93091568025198314593337364) (lf 12080021544) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134705007206597) (lf 85221547278348) (lf 134705007206597) (lf 134705007206597)) (node (lf 135805928259798) (lf 9002893888271801679880) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 3691241495) (lf 918821195066474526) (lf 1153030368606601272) (lf 3691241495)) (node (lf 106115288719541) (lf 963864884029276204) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056415) (lf 13288128539) (lf 2056415) (lf 2056415)) (node (lf 3408159) (lf 101164599672846) (lf 3408159) (lf 3408159))) (node (node (lf 352291) (lf 963856087935942684) (lf 352291) (lf 352291)) (node (lf 1153027620231151800) (lf 8855446060660679245876) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990891) (lf 1130534360702631992) (lf 1990891) (lf 1990891)) (node (lf 3490135) (lf 9003056024455457079316) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11208302727) (lf 107212987547678) (lf 130854232637496) (lf 11208302727)) (node (lf 3154468903) (lf 7527091324072197799966) (lf 3154468903) (lf 3154468903)) (node (lf 52232238784583) (lf 85221278965768) (lf 52232238784583) (lf 52232238784583)) (node (lf 62129856946257) (lf 7969669054559328321544) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 96216999387275) (lf 13691543628) (lf 8560172045895129923620) (lf 96216999387275)) (node (lf 9002857885867424759972) (lf 13690830888) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103366625961301253300994070) (lf 1130522263255973902) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1693418338862694456) (lf 1153052355618258952) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 963870386419851398) (lf 918828891647868972) (lf 1071957873766793272) (lf 963870386419851398)) (node (lf 1548443) (lf 8264952088618760306734) (lf 1548443) (lf 1548443)) (node (lf 8389369933) (lf 16510050422) (lf 8389369933) (lf 8389369933)) (node (lf 3178801) (lf 8560036925811680657422) (lf 3178801) (lf 3178801))) (node (node (lf 1026919682161262724) (lf 95667980976156) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 11953868503918561476612) (lf 117659958689846) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16443580645) (lf 140750642962500) (lf 16443580645) (lf 16443580645)) (node (lf 3260771) (lf 135249997512726) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1335431) (lf 3424633) (lf 8781541974282720559126) (lf 1335431)) (node (lf 22542605918217) (lf 10469621788) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503909063) (lf 123158187999296) (lf 15503909063) (lf 15503909063)) (node (lf 15638257831) (lf 138004682096720) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476770955) (lf 918828887084204067) (lf 17181491270) (lf 11476770955)) (node (lf 4362461225) (lf 954849990743326750) (lf 4362461225) (lf 4362461225)) (node (lf 5839167571) (lf 1130522262853320712) (lf 5839167571) (lf 5839167571)) (node (lf 16577880275) (lf 738665112927502344) (lf 16577880275) (lf 16577880275))) (node (node (lf 1543675923) (lf 14362001443) (lf 1153022670817132582) (lf 1543675923)) (node (lf 135802102669479) (lf 783720898397323308) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288983) (lf 137998642053140) (lf 6510288983) (lf 6510288983)) (node (lf 3260675) (lf 828739302619283468) (lf 3260675) (lf 3260675))) (node (node (lf 1286299) (lf 954868683783176256) (lf 9076843028238220197958) (lf 1286299)) (node (lf 8389107765) (lf 7896161322331974303790) (lf 8389107765) (lf 8389107765)) (node (lf 123160269340830) (lf 140748495478820) (lf 123160269340830) (lf 123160269340830)) (node (lf 3195205) (lf 90169885884436) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483200005) (lf 107212853870620) (lf 101166076067876) (lf 2483200005)) (node (lf 7046766601) (lf 819741997224230942) (lf 7046766601) (lf 7046766601)) (node (lf 127556637982856) (lf 131955086458956) (lf 127556637982856) (lf 127556637982856)) (node (lf 16040943819) (lf 130852286480492) (lf 16040943819) (lf 16040943819))) (node (node (lf 112709673787531) (lf 954862087988478004) (lf 135255500439656) (lf 112709673787531)) (node (lf 16308936883) (lf 1080958476085461032) (lf 16308936883) (lf 16308936883)) (node (lf 102762089264516544363790356) (lf 1130493675819008012) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1103514964915290292) (lf 7231952413996934955016) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117110136283283) (lf 774704907478728732) (lf 1153055656166457382) (lf 117110136283283)) (node (lf 3825655849) (lf 8265006130714777223212) (lf 3825655849) (lf 3825655849)) (node (lf 778315) (lf 1071941933532561430) (lf 778315) (lf 778315)) (node (lf 3293453) (lf 1153055654421626892) (lf 3293453) (lf 3293453))) (node (node (lf 10551960965571011592206) (lf 1179772) (lf 1108019656671526992) (lf 10551960965571011592206)) (node (lf 12953575607) (lf 864790092823658548) (lf 12953575607) (lf 12953575607)) (node (lf 843877) (lf 140754334040102) (lf 843877) (lf 843877)) (node (lf 3244369) (lf 7969822183543728963604) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1543577607) (lf 918841536836894748) (lf 127554489745446) (lf 1543577607)) (node (lf 7315234829) (lf 7527055295275178770462) (lf 7315234829) (lf 7315234829)) (node (lf 44535388872717) (lf 123159530176596) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503521126143666995278) (lf 81372987424776) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 7527046280383705464964) (lf 12885426211) (lf 8781397866791225835556) (lf 7527046280383705464964)) (node (lf 134702591025331) (lf 12214255656) (lf 134702591025331) (lf 134702591025331)) (node (lf 9003002018649834406036) (lf 1130537656284774412) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 135805122822326) (lf 1044909887320621064) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 47832447049751) (lf 10604380190) (lf 1071957873766563896) (lf 47832447049751)) (node (lf 12886417590) (lf 8265096202707324796972) (lf 12886417590) (lf 12886417590)) (node (lf 1728667) (lf 2056272) (lf 1728667) (lf 1728667)) (node (lf 3227941) (lf 118756785979406) (lf 3227941) (lf 3227941))) (node (node (lf 1400995) (lf 10469310492) (lf 1400995) (lf 1400995)) (node (lf 140750441906360) (lf 131953475846196) (lf 140750441906360) (lf 140750441906360)) (node (lf 8929278100447367282850) (lf 1130512371275055172) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473755) (lf 1153055654958497812) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13355835527) (lf 13087522846) (lf 108864805060676) (lf 13355835527)) (node (lf 96218744414351) (lf 7822284265248361283614) (lf 96218744414351) (lf 96218744414351)) (node (lf 61028197556239) (lf 698140414741495816) (lf 61028197556239) (lf 61028197556239)) (node (lf 7584211025) (lf 91268592222216) (lf 7584211025) (lf 7584211025))) (node (node (lf 96217938911371) (lf 117653516173379) (lf 9076689887159191650340) (lf 96217938911371)) (node (lf 9002857885867424645268) (lf 639016) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610110881943) (lf 137998239629326) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056435) (lf 91268860657676) (lf 2056435) (lf 2056435))) (node (node (lf 3825393673) (lf 94567664681004) (lf 1153055657374416952) (lf 3825393673)) (node (lf 1564827) (lf 8855256906177794457646) (lf 1564827) (lf 1564827)) (node (lf 15101305037) (lf 747687708499165220) (lf 15101305037) (lf 15101305037)) (node (lf 3309875) (lf 7969822180245194080270) (lf 3309875) (lf 3309875))) (node (node (lf 25841275035655) (lf 98966515908636) (lf 25841275035655) (lf 25841275035655)) (node (lf 14295867589) (lf 918839882334961728) (lf 14295867589) (lf 14295867589)) (node (lf 16443547813) (lf 1130522267014070342) (lf 16443547813) (lf 16443547813)) (node (lf 3211625) (lf 738672809508896790) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 286725) (lf 3195245) (lf 8781397859094644441110) (lf 286725)) (node (lf 88859811120685952352403462) (lf 864776895597117468) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15369543813) (lf 963875879145553984) (lf 15369543813) (lf 15369543813)) (node (lf 7047274567) (lf 1130534361642156102) (lf 7047274567) (lf 7047274567))) (node (node (lf 1122313) (lf 116561319460904) (lf 130855037943876) (lf 1122313)) (node (lf 131403384938639) (lf 918821190637289502) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644899552838074382) (lf 1130493675550572552) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 141303419363561) (lf 118756383326216) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 783713206245908618) (lf 639043) (lf 9003056033251550101540) (lf 783713206245908618)) (node (lf 93694038668630720082395158) (lf 14227767336) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 122609976533143) (lf 140754333843470) (lf 122609976533143) (lf 122609976533143)) (node (lf 14020088513050138345532) (lf 118756651761676) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 5973155861) (lf 1080959577745129518) (lf 140750642348100) (lf 5973155861)) (node (lf 1400987) (lf 8855301942174068244526) (lf 1400987) (lf 1400987)) (node (lf 1008927826794610844) (lf 1130512369127571492) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3506487) (lf 7969885230639977381902) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1335443) (lf 3219847) (lf 8560262110191096102934) (lf 1335443)) (node (lf 31338833174537) (lf 8855401011470265925660) (lf 31338833174537) (lf 31338833174537)) (node (lf 15637995717) (lf 112158508171340) (lf 15637995717) (lf 15637995717)) (node (lf 16577781927) (lf 118757658558552) (lf 16577781927) (lf 16577781927))) (node (node (lf 7453250302387237781643) (lf 94568939749420) (lf 16375513168) (lf 7453250302387237781643)) (node (lf 7583834157) (lf 8855446048566051340318) (lf 7583834157) (lf 7583834157)) (node (lf 16309215443) (lf 1071941932593037320) (lf 16309215443) (lf 16309215443)) (node (lf 68727329415253) (lf 6789149491433807593480) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14161207443) (lf 15033172035) (lf 1044926379995037734) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 7822230229749414133804) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 729173) (lf 1071941933398343700) (lf 729173) (lf 729173)) (node (lf 3547567) (lf 9076680866765797359628) (lf 3547567) (lf 3547567))) (node (node (lf 10478164980977407000588) (lf 112159850725452) (lf 1098997064119550032) (lf 10478164980977407000588)) (node (lf 12953559213) (lf 8855401021365870575662) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457348688) (lf 1130512369261789222) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3211591) (lf 9932767252) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074084997) (lf 13087408206) (lf 127554355527716) (lf 11074084997)) (node (lf 3154468875) (lf 86869740421150) (lf 3154468875) (lf 3154468875)) (node (lf 5302231115) (lf 1080981565829988430) (lf 5302231115) (lf 5302231115)) (node (lf 68726792478765) (lf 17181925484) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 95117487743109) (lf 12080144436) (lf 2097260) (lf 95117487743109)) (node (lf 1482805) (lf 1080959575597105192) (lf 1482805) (lf 1482805)) (node (lf 119311307530389) (lf 1130511268005314572) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986798679) (lf 828737105475076104) (lf 7986798679) (lf 7986798679))) (node (node (lf 810733704834072708) (lf 85771571658780) (lf 891813886658396216) (lf 810733704834072708)) (node (lf 3825639465) (lf 7822338316140471222316) (lf 3825639465) (lf 3825639465)) (node (lf 1827037) (lf 11007123492) (lf 1827037) (lf 1827037)) (node (lf 3375389) (lf 6789077437138304417806) (lf 3375389) (lf 3375389))) (node (node (lf 855771350710796430) (lf 711654511353249820) (lf 9076870059731589120088) (lf 855771350710796430)) (node (lf 12819226783) (lf 918833288352202804) (lf 12819226783) (lf 12819226783)) (node (lf 1990885) (lf 138001057972280) (lf 1990885) (lf 1990885)) (node (lf 3375445) (lf 972858889278717972) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4764852231) (lf 1080971123422527516) (lf 17181229094) (lf 4764852231)) (node (lf 846771849111306380) (lf 95668115193886) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121509793800333) (lf 1080981566635507798) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080995317913796782) (lf 666607518889443336) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 25840603750411) (lf 954875276826345539) (lf 7305739405685070168100) (lf 25840603750411)) (node (lf 134702859493557) (lf 1080969471201902632) (lf 134702859493557) (lf 134702859493557)) (node (lf 65426915254343) (lf 1130494775464869902) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986815033) (lf 1044909887589253128) (lf 7986815033) (lf 7986815033))) (node (node (lf 118208171532423) (lf 105562780467240) (lf 972878681830260792) (lf 118208171532423)) (node (lf 516147) (lf 117659287601196) (lf 516147) (lf 516147)) (node (lf 6510321749) (lf 1269868) (lf 6510321749) (lf 6510321749)) (node (lf 3211559) (lf 135249460641806) (lf 3211559) (lf 3211559))) (node (node (lf 88255274414891845003001860) (lf 8855211860285916020764) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 680003) (lf 7896125297933001785398) (lf 680003) (lf 680003)) (node (lf 7047258149) (lf 1130531062973005892) (lf 7047258149) (lf 7047258149)) (node (lf 3440993) (lf 107762206408726) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1106053) (lf 3162479) (lf 7969822184643240591382) (lf 1106053)) (node (lf 819750800901554310) (lf 864776898684125212) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1630279) (lf 8265096213702441074752) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 138003205521488) (lf 7986798663) (lf 7986798663))) (node (node (lf 9731907717) (lf 1335336) (lf 13288210502) (lf 9731907717)) (node (lf 1071952929991475342) (lf 112160789856286) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 62128917192781) (lf 1130504670667014152) (lf 62128917192781) (lf 62128917192781)) (node (lf 17181843688) (lf 135249057988616) (lf 17181843688) (lf 17181843688))) (node (node (lf 79724123619464) (lf 1008922877850550356) (lf 9076870031144286797860) (lf 79724123619464)) (node (lf 101717107957927) (lf 1080987063388209192) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571222) (lf 738675560972320788) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17248944320) (lf 135249326424076) (lf 17248944320) (lf 17248944320))) (node (node (lf 10330573028832359645192) (lf 954862086713409588) (lf 1098986069003436100) (lf 10330573028832359645192)) (node (lf 1548349) (lf 8855355985369596788782) (lf 1548349) (lf 1548349)) (node (lf 6510338079) (lf 90170356236324) (lf 6510338079) (lf 6510338079)) (node (lf 3375425) (lf 1153040261392826382) (lf 3375425) (lf 3375425)))) (node (node (node (lf 872488965) (lf 3441021) (lf 9003056025554968707094) (lf 872488965)) (node (lf 2751766537) (lf 123155772080156) (lf 2751766537) (lf 2751766537)) (node (lf 15637995657) (lf 954875279510765644) (lf 15637995657) (lf 15637995657)) (node (lf 7047274537) (lf 1130538760896692312) (lf 7047274537) (lf 7047274537))) (node (node (lf 42333143932933) (lf 810743601377476654) (lf 14496399448) (lf 42333143932933)) (node (lf 1369155863667130412) (lf 131951999451166) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 1744981) (lf 1130538755527983112) (lf 1744981) (lf 1744981)) (node (lf 7852433461) (lf 7969741112153366380552) (lf 7852433461) (lf 7852433461))) (node (node (lf 3557007381) (lf 16107044931) (lf 140748629082150) (lf 3557007381)) (node (lf 9076653869361651826838) (lf 98967589650476) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272279) (lf 16845553686) (lf 15101272279) (lf 15101272279)) (node (lf 3227913) (lf 76973062357004) (lf 3227913) (lf 3227913))) (node (node (lf 103914386137229) (lf 1179726) (lf 1071984262045827152) (lf 103914386137229)) (node (lf 12684992669) (lf 131953073193006) (lf 12684992669) (lf 12684992669)) (node (lf 141302345474265) (lf 1130531060959739942) (lf 141302345474265) (lf 141302345474265)) (node (lf 3457357) (lf 130851816718356) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221601413) (lf 13087408252) (lf 135250937036836) (lf 13221601413)) (node (lf 15772000427) (lf 7084324430306089467934) (lf 15772000427) (lf 15772000427)) (node (lf 1053954476615417994) (lf 131949717749838) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68726792429645) (lf 6789032397843495747592) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 112711552868493) (lf 12214362166) (lf 17181868148) (lf 112711552868493)) (node (lf 64324987297813) (lf 954862082686615592) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771141) (lf 1130522263121756172) (lf 134704738771141) (lf 134704738771141)) (node (lf 65427854778423) (lf 1153022668803866632) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 7822230220957683957892) (lf 783713206245113886) (lf 8781541992974418231352) (lf 7822230220957683957892)) (node (lf 4362543145) (lf 918828890305691692) (lf 4362543145) (lf 4362543145)) (node (lf 1810587) (lf 13153894427) (lf 1810587) (lf 1810587)) (node (lf 3490077) (lf 9076473702282449567758) (lf 3490077) (lf 3490077))) (node (node (lf 8191210140077751713934) (lf 864776894657396764) (lf 1099005860212736104) (lf 8191210140077751713934)) (node (lf 141300197744825) (lf 954862085371232308) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990887) (lf 101165472514104) (lf 1990887) (lf 1990887)) (node (lf 3359063) (lf 1107966880113098772) (lf 3359063) (lf 3359063)))) (node (node (node (lf 79187223900077411688054791) (lf 10469531676) (lf 118759604551736) (lf 79187223900077411688054791)) (node (lf 846771849111306380) (lf 810734802667208734) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 120960038027404) (lf 131956428636256) (lf 120960038027404) (lf 120960038027404)) (node (lf 131407344877742) (lf 6789077433839769534472) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 9961593105863866925062) (lf 1008918477656555596) (lf 8781478931584518651940) (lf 9961593105863866925062)) (node (lf 134702859460757) (lf 1008918473160097832) (lf 134702859460757) (lf 134702859460757)) (node (lf 47834326425623) (lf 1130512367651176462) (lf 47834326425623) (lf 47834326425623)) (node (lf 7852466233) (lf 1098953083654602760) (lf 7852466233) (lf 7852466233))) (node (node (lf 963857191810515078) (lf 1179688) (lf 8781695115361749106744) (lf 963857191810515078)) (node (lf 1564861) (lf 1080958476891324460) (lf 1564861) (lf 1564861)) (node (lf 6241820749) (lf 16846274670) (lf 6241820749) (lf 6241820749)) (node (lf 3457321) (lf 8781388847497343172622) (lf 3457321) (lf 3457321))) (node (node (lf 810742502000967812) (lf 7084333436405832597532) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1728707) (lf 12214452278) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 1130534361507938372) (lf 7852564549) (lf 7852564549)) (node (lf 3539297) (lf 127553416003606) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 9076680872263355498518) (lf 1597573)) (node (lf 8486322024707295297670) (lf 112160655638556) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027664488512300269574) (lf 8855401031261475225664) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040927463) (lf 10402758736) (lf 16040927463) (lf 16040927463))) (node (node (lf 5033271307) (lf 810742501865848876) (lf 130855172161606) (lf 5033271307)) (node (lf 3154485289) (lf 86869740732446) (lf 3154485289) (lf 3154485289)) (node (lf 1513271053890756686) (lf 1130512367248523272) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16577896691) (lf 7305649318299359805448) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731948680) (lf 14227767363) (lf 828753598149492774) (lf 9731948680)) (node (lf 105015777091735) (lf 16107044904) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777753) (lf 891797948303196180) (lf 1777753) (lf 1777753)) (node (lf 3187075) (lf 7969732107153134878732) (lf 3187075) (lf 3187075))) (node (node (lf 237595) (lf 100065222443062) (lf 9076770970644182138950) (lf 237595)) (node (lf 8389140541) (lf 1080959575597367342) (lf 8389140541) (lf 8389140541)) (node (lf 15101321431) (lf 1098968479434702884) (lf 15101321431) (lf 15101321431)) (node (lf 3522881) (lf 6789077440436839301140) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1409392645) (lf 3383707) (lf 9076870023447705403414) (lf 1409392645)) (node (lf 57727112224777) (lf 774706000279437342) (lf 57727112224777) (lf 57727112224777)) (node (lf 15638143113) (lf 1008918475039309900) (lf 15638143113) (lf 15638143113)) (node (lf 16175145189) (lf 1130534363923857512) (lf 16175145189) (lf 16175145189))) (node (node (lf 9887797121271134789636) (lf 11677491246) (lf 17181638744) (lf 9887797121271134789636)) (node (lf 92487031301390908245950482) (lf 864785690750451752) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327403610133) (lf 698140415009931276) (lf 64327403610133) (lf 64327403610133)) (node (lf 134706416615636) (lf 9002758780282980319240) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 46732801187861) (lf 1597564) (lf 1044926380263669798) (lf 46732801187861)) (node (lf 3825655861) (lf 7527136367765052981292) (lf 3825655861) (lf 3825655861)) (node (lf 761939) (lf 1130512368188047382) (lf 761939) (lf 761939)) (node (lf 3178765) (lf 1071933684510982156) (lf 3178765) (lf 3178765))) (node (node (lf 990895282651873420) (lf 15033565280) (lf 134148204101712) (lf 990895282651873420)) (node (lf 4362592287) (lf 100067638165556) (lf 4362592287) (lf 4362592287)) (node (lf 140752589668572) (lf 1098969578946330662) (lf 140752589668572) (lf 140752589668572)) (node (lf 3539279) (lf 738671709997269012) (lf 3539279) (lf 3539279)))) (node (node (node (lf 7231862348606289805445) (lf 89620666974236) (lf 108862791794726) (lf 7231862348606289805445)) (node (lf 1417261) (lf 774706005648179230) (lf 1417261) (lf 1417261)) (node (lf 59928551710789) (lf 963886876812034132) (lf 59928551710789) (lf 59928551710789)) (node (lf 1957999) (lf 6789041405042750504968) (lf 1957999) (lf 1957999))) (node (node (lf 112711552966797) (lf 954868679756505152) (lf 7969741127546529169444) (lf 112711552966797)) (node (lf 93091568025198314593222676) (lf 864791188308672552) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704470204565) (lf 137998105411596) (lf 134704470204565) (lf 134704470204565)) (node (lf 135805928259766) (lf 1153029265873731592) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 5838725143) (lf 86871082909726) (lf 972878680488017976) (lf 5838725143)) (node (lf 105565532897460) (lf 1080958476085739564) (lf 105565532897460) (lf 105565532897460)) (node (lf 1826971) (lf 13288824902) (lf 1826971) (lf 1826971)) (node (lf 3440927) (lf 107761669537806) (lf 3440927) (lf 3440927))) (node (node (lf 417827) (lf 1008892084880736284) (lf 417827) (lf 417827)) (node (lf 1153027620231151800) (lf 1008905280899776564) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925315) (lf 1130538758749208632) (lf 1925315) (lf 1925315)) (node (lf 3359067) (lf 1153049057888632852) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13355786375) (lf 89620801880094) (lf 134152767569976) (lf 13355786375)) (node (lf 3154436111) (lf 819741998834958366) (lf 3154436111) (lf 3154436111)) (node (lf 61028331806791) (lf 698134917183275016) (lf 61028331806791) (lf 61028331806791)) (node (lf 7584211053) (lf 675614718144200712) (lf 7584211053) (lf 7584211053))) (node (node (lf 87420906365063) (lf 13690830915) (lf 7969885242734605287460) (lf 87420906365063)) (node (lf 9002857885867424759956) (lf 117653516173352) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151126) (lf 1130531059349127182) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1693418338057388088) (lf 666609716033650700) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 1543675913) (lf 94567664304172) (lf 1098979471933669432) (lf 1543675913)) (node (lf 2056381) (lf 98967723868206) (lf 2056381) (lf 2056381)) (node (lf 6241755165) (lf 16846340214) (lf 6241755165) (lf 6241755165)) (node (lf 3211569) (lf 8781397854696597929998) (lf 3211569) (lf 3211569))) (node (node (lf 8412526040113556504708) (lf 7084360458003596869660) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953940561512599404548) (lf 123157516910646) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15638241477) (lf 140754334285892) (lf 15638241477) (lf 15638241477)) (node (lf 3309923) (lf 17181098006) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 9076689879462610255894) (lf 1597575)) (node (lf 57727112241189) (lf 8265096193911231774748) (lf 57727112241189) (lf 57727112241189)) (node (lf 14430036103) (lf 1080969472007602240) (lf 14430036103) (lf 14430036103)) (node (lf 16577847527) (lf 138005084799056) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624254603) (lf 918828892922937388) (lf 14496235600) (lf 13624254603)) (node (lf 7583686697) (lf 116558836432926) (lf 7583686697) (lf 7583686697)) (node (lf 102158438002440724053245970) (lf 1044920334828765192) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880243) (lf 8781388844198808289288) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659219) (lf 14362001475) (lf 8560172046994641551398) (lf 10134659219)) (node (lf 135802102669463) (lf 8264925065921484406828) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510288983) (lf 972862741596012564) (lf 6510288983) (lf 6510288983)) (node (lf 3293443) (lf 7969822179145682452492) (lf 3293443) (lf 3293443))) (node (node (lf 1302683) (lf 1080969473349779520) (lf 1098987168515063878) (lf 1302683)) (node (lf 4094009373) (lf 8265096203806836424750) (lf 4094009373) (lf 4094009373)) (node (lf 1843297) (lf 828753601303609382) (lf 1843297) (lf 1843297)) (node (lf 3227973) (lf 91269397528596) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630683653) (lf 94567664214060) (lf 107763145932836) (lf 4630683653)) (node (lf 57728185999369) (lf 864777994169024542) (lf 57728185999369) (lf 57728185999369)) (node (lf 1044953874094915720) (lf 13691224140) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16040943787) (lf 138004682096748) (lf 16040943787) (lf 16040943787))) (node (node (lf 95118293049483) (lf 954862082686738484) (lf 17181769832) (lf 95118293049483)) (node (lf 12282388627) (lf 94566321848360) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400632852) (lf 747682759690207244) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 134705476960436) (lf 7305739390291907379208) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 99516339626117) (lf 783712106733486108) (lf 7305793459875714990136) (lf 99516339626117)) (node (lf 3825655849) (lf 8855301941074556616748) (lf 3825655849) (lf 3825655849)) (node (lf 1007711) (lf 1130534358420930582) (lf 1007711) (lf 1007711)) (node (lf 3162383) (lf 81373390077966) (lf 3162383) (lf 3162383))) (node (node (lf 10551960982613777399830) (lf 6715326497336932417564) (lf 140753863868496) (lf 10551960982613777399830)) (node (lf 12953575599) (lf 105565196386356) (lf 12953575599) (lf 12953575599)) (node (lf 876647) (lf 882806692436803640) (lf 876647) (lf 876647)) (node (lf 3293521) (lf 8560117993903508357140) (lf 3293521) (lf 3293521)))) (node (node (node (lf 2617319431) (lf 107212853329948) (lf 11140956198) (lf 2617319431)) (node (lf 59926403915789) (lf 783713201815928862) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162573) (lf 1080980467123880020) (lf 59928820162573) (lf 59928820162573)) (node (lf 110620845065368920025317422) (lf 6051198663690790535176) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7527046286980976582794) (lf 12886237248) (lf 9002758795676143108132) (lf 7527046286980976582794)) (node (lf 99517816152213) (lf 918839882200645672) (lf 99517816152213) (lf 99517816152213)) (node (lf 9002984002601856041108) (lf 1130538755796418572) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986913385) (lf 74774039101448) (lf 7986913385) (lf 7986913385))) (node (node (lf 100615985488019) (lf 94567664025640) (lf 1098979471933440056) (lf 100615985488019)) (node (lf 12886417588) (lf 954857687324721196) (lf 12886417588) (lf 12886417588)) (node (lf 2056395) (lf 14496235547) (lf 2056395) (lf 2056395)) (node (lf 3260709) (lf 127552879132686) (lf 3260709) (lf 3260709))) (node (node (lf 1466531) (lf 6420241642551826022428) (lf 1466531) (lf 1466531)) (node (lf 1597507) (lf 12080611380) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 107762542051396) (lf 1876069) (lf 1876069)) (node (lf 3490139) (lf 1153056754470141972) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11208417415) (lf 94568939094056) (lf 13153992772) (lf 11208417415)) (node (lf 131403384971431) (lf 7896071241543333707806) (lf 131403384971431) (lf 131403384971431)) (node (lf 61028197523471) (lf 1130485978969063432) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129722695761) (lf 101164197019656) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 96217938911367) (lf 117660831105102) (lf 8560262117887677497380) (lf 96217938911367)) (node (lf 1499191) (lf 963886874261880872) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 1130534357884059662) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056427) (lf 101164465455116) (lf 2056427) (lf 2056427))) (node (node (lf 5972877321) (lf 11543904300) (lf 1153056756886061112) (lf 5972877321)) (node (lf 2056383) (lf 100067235512366) (lf 2056383) (lf 2056383)) (node (lf 15101304989) (lf 1130494776941264932) (lf 15101304989) (lf 15101304989)) (node (lf 3391797) (lf 828740404009959438) (lf 3391797) (lf 3391797))) (node (node (lf 56628003282983) (lf 7822239228152575868956) (lf 56628003282983) (lf 56628003282983)) (node (lf 15369609413) (lf 8855355995265201438784) (lf 15369609413) (lf 15369609413)) (node (lf 15369543845) (lf 1130531063107223622) (lf 15369543845) (lf 15369543845)) (node (lf 3228009) (lf 9002749780780306956310) (lf 3228009) (lf 3228009)))))) (node (node (node (node (node (lf 90119) (lf 3244397) (lf 9076545764274534137878) (lf 90119)) (node (lf 100617059360903) (lf 7822284264148849655836) (lf 100617059360903) (lf 100617059360903)) (node (lf 117111747289221) (lf 1080969471202017344) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274535) (lf 1130537660177088582) (lf 7047274535) (lf 7047274535))) (node (node (lf 2751537159) (lf 123158389325864) (lf 134153572876356) (lf 2751537159)) (node (lf 131404458745999) (lf 7896125284738862252062) (lf 131404458745999) (lf 131404458745999)) (node (lf 53331750412365) (lf 747682759421771784) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175186152) (lf 127552476479496) (lf 16175186152) (lf 16175186152))) (node (node (lf 783713206245908614) (lf 1597518) (lf 1153049058962374692) (lf 783713206245908614)) (node (lf 93696104730989123407855638) (lf 1080981565829988392) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116066455) (lf 10403086356) (lf 135804116066455) (lf 135804116066455)) (node (lf 114852565098911132447113276) (lf 127552744914956) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 5973155849) (lf 95667176308782) (lf 972885278900027460) (lf 5973155849)) (node (lf 2056363) (lf 864786794288775214) (lf 2056363) (lf 2056363)) (node (lf 1826911) (lf 972867689868099620) (lf 1826911) (lf 1826911)) (node (lf 3522871) (lf 9076689875064563744782) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597587) (lf 3375485) (lf 8781623039076013375510) (lf 1597587)) (node (lf 57728185999399) (lf 963856090486456348) (lf 57728185999399) (lf 57728185999399)) (node (lf 13356277897) (lf 13690847308) (lf 13356277897) (lf 13356277897)) (node (lf 15503777959) (lf 138003205685336) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155085) (lf 11544059948) (lf 16509747280) (lf 1155085)) (node (lf 7583834153) (lf 1008893186271871006) (lf 7583834153) (lf 7583834153)) (node (lf 14430134419) (lf 1130534357481406472) (lf 14430134419) (lf 14430134419)) (node (lf 8389566565) (lf 7231871349203642138632) (lf 8389566565) (lf 8389566565))) (node (node (lf 7748434236364146507923) (lf 15033983072) (lf 91266713518118) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 8264952087519248678956) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794713) (lf 1130534358286712852) (lf 794713) (lf 794713)) (node (lf 3522823) (lf 1153029266142167052) (lf 3522823) (lf 3522823))) (node (node (lf 10478164998020038606868) (lf 13691387980) (lf 1108004263508508752) (lf 10478164998020038606868)) (node (lf 12953559197) (lf 117659421818926) (lf 12953559197) (lf 12953559197)) (node (lf 1585320401457315920) (lf 137999850012710) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227975) (lf 118757188632596) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221568645) (lf 116557896908867) (lf 11006738468) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 10603528222) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302214667) (lf 117656066375758) (lf 5302214667) (lf 5302214667)) (node (lf 68727060930637) (lf 1130537662861443182) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112709673787525) (lf 13087703092) (lf 135255903092846) (lf 112709673787525)) (node (lf 64325255864371) (lf 11677319208) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704470319301) (lf 85221547048972) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986798647) (lf 8781478916191355863048) (lf 7986798647) (lf 7986798647))) (node (node (lf 954848892909928580) (lf 10470162460) (lf 7969885253729721565240) (lf 954848892909928580)) (node (lf 3825639465) (lf 7896125292435443646508) (lf 3825639465) (lf 3825639465)) (node (lf 1810643) (lf 16845668388) (lf 1810643) (lf 1810643)) (node (lf 3391773) (lf 7305586271203111387150) (lf 3391773) (lf 3391773))) (node (node (lf 999886538786652302) (lf 86871887822876) (lf 1153052360986968152) (lf 999886538786652302)) (node (lf 1581121) (lf 112162266251316) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 1130522266074546232) (lf 1876163) (lf 1876163)) (node (lf 3391829) (lf 1044916484390387732) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2617434119) (lf 89620667662364) (lf 107764488110136) (lf 2617434119)) (node (lf 103365704237220) (lf 810734799580200990) (lf 103365704237220) (lf 103365704237220)) (node (lf 120960038027460) (lf 131955757547606) (lf 120960038027460) (lf 120960038027460)) (node (lf 1080995317913796782) (lf 9002677715489687502856) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 43433863536647) (lf 954875284275494988) (lf 7969822192339821985828) (lf 43433863536647)) (node (lf 101716973625493) (lf 105561438289960) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106488855) (lf 828747553117241358) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986683961) (lf 9003056017858387312648) (lf 7986683961) (lf 7986683961))) (node (node (lf 118209782210711) (lf 112159850332200) (lf 9002983986652628320312) (lf 118209782210711)) (node (lf 1007679) (lf 8855446056262632734764) (lf 1007679) (lf 1007679)) (node (lf 6510321741) (lf 2056300) (lf 6510321741) (lf 6510321741)) (node (lf 3227943) (lf 17181032462) (lf 3227943) (lf 3227943))) (node (node (lf 88255274414894044026257412) (lf 774704906136551452) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1614019) (lf 112162400469046) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 107762542280772) (lf 7852630117) (lf 7852630117)) (node (lf 3473761) (lf 108861718052886) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1138821) (lf 3244399) (lf 8560117995003019984918) (lf 1138821)) (node (lf 1035927981531652258) (lf 105563585773596) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 56630687948871) (lf 8855392024062220468288) (lf 56630687948871) (lf 56630687948871)) (node (lf 7986798631) (lf 127553751547984) (lf 7986798631) (lf 7986798631))) (node (node (lf 79174032212100) (lf 1597480) (lf 118760544075846) (lf 79174032212100)) (node (lf 1071961176664260750) (lf 954849988058923038) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12396716473473078771788) (lf 882790748243132424) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 1990771) (lf 17180983304) (lf 1990771) (lf 1990771))) (node (node (lf 79724123619464) (lf 116559172304980) (lf 1153055656032239652) (lf 79724123619464)) (node (lf 101717107957911) (lf 123153624596520) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076770979996205891734) (lf 747682760227078164) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17248813248) (lf 17181016076) (lf 17248813248) (lf 17248813248))) (node (node (lf 1261056277933637640) (lf 98965711192116) (lf 140750642577476) (lf 1261056277933637640)) (node (lf 4362575925) (lf 918829989817319470) (lf 4362575925) (lf 4362575925)) (node (lf 6376054863) (lf 137999716024356) (lf 6376054863) (lf 6376054863)) (node (lf 3408193) (lf 1044913186124136462) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409359877) (lf 3473789) (lf 9076843001849941131286) (lf 1409359877)) (node (lf 7046766629) (lf 1080949680798302236) (lf 7046766629) (lf 7046766629)) (node (lf 15638143173) (lf 116561923440716) (lf 15638143173) (lf 15638143173)) (node (lf 7584161833) (lf 127553751580776) (lf 7584161833) (lf 7584161833))) (node (node (lf 42334217805837) (lf 95668451377198) (lf 130856380121176) (lf 42334217805837)) (node (lf 1369155863667130408) (lf 10604216350) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 46734814781461) (lf 140754333794312) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727329169461) (lf 8560036922513145774088) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5704491029) (lf 16107724912) (lf 8560262118987189125158) (lf 5704491029)) (node (lf 9076653868811560468630) (lf 819749695416352812) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272277) (lf 738675561106538518) (lf 15101272277) (lf 15101272277)) (node (lf 3293449) (lf 140746884251660) (lf 3293449) (lf 3293449))) (node (node (lf 846763051944411276) (lf 116557897236564) (lf 1099005860212703312) (lf 846763051944411276)) (node (lf 1564735) (lf 11677958190) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942040) (lf 91269867864102) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3490125) (lf 134150351650836) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11074183301) (lf 1335440) (lf 17181212708) (lf 11074183301)) (node (lf 11745452171) (lf 7527046288075924013086) (lf 11745452171) (lf 11745452171)) (node (lf 1679437) (lf 16107044942) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 630578719991365640) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 95118293049477) (lf 13087719478) (lf 17181884534) (lf 95118293049477)) (node (lf 93089501971846011145191444) (lf 1008905279020367912) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311307415701) (lf 1044920335097200652) (lf 119311307415701) (lf 119311307415701)) (node (lf 135805995245751) (lf 882780299124572168) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 954862087519248516) (lf 819742003264143390) (lf 9002902921859335503928) (lf 954862087519248516)) (node (lf 532537) (lf 112161729380396) (lf 532537) (lf 532537)) (node (lf 1827027) (lf 13154607172) (lf 1827027) (lf 1827027)) (node (lf 3522845) (lf 90169483231246) (lf 3522845) (lf 3522845))) (node (node (lf 303139) (lf 918820090991149084) (lf 9076897090125446414440) (lf 303139)) (node (lf 141300197728441) (lf 116560312827956) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892547) (lf 138001058201656) (lf 1892547) (lf 1892547)) (node (lf 3408215) (lf 140747421122580) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9597689991) (lf 13087506460) (lf 127555697705016) (lf 9597689991)) (node (lf 103365704188044) (lf 98966650126366) (lf 103365704188044) (lf 103365704188044)) (node (lf 990904631520952460) (lf 15033401440) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1974385) (lf 7305586267904576503816) (lf 1974385) (lf 1974385))) (node (node (lf 9961593105864873598982) (lf 1008918479804039244) (lf 9002839860469435924516) (lf 9961593105864873598982)) (node (lf 134702322458773) (lf 1080976068271767592) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426781003799) (lf 85221681266702) (lf 65426781003799) (lf 65426781003799)) (node (lf 7047159865) (lf 140746616045576) (lf 7047159865) (lf 7047159865))) (node (node (lf 963870386419851410) (lf 783720902826508332) (lf 9003056044246666379320) (lf 963870386419851410)) (node (lf 1548467) (lf 131952938975276) (lf 1548467) (lf 1548467)) (node (lf 8389369941) (lf 16375832692) (lf 8389369941) (lf 8389369941)) (node (lf 3309867) (lf 7305658328797149446158) (lf 3309867) (lf 3309867))) (node (node (lf 1026919682631049378) (lf 783712102304301084) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1613893) (lf 954863184882860086) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 1130537660042870852) (lf 7852564517) (lf 7852564517)) (node (lf 3162467) (lf 10067214358) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 7969885235038023893014) (lf 1138823)) (node (lf 2751782949) (lf 963856087936253980) (lf 2751782949) (lf 2751782949)) (node (lf 12027736546106338197510) (lf 117660629778496) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577798375) (lf 16845209680) (lf 16577798375) (lf 16577798375))) (node (node (lf 80396297311661228071944203) (lf 819749701120606252) (lf 134153707094086) (lf 80396297311661228071944203)) (node (lf 4362461229) (lf 10603839518) (lf 4362461229) (lf 4362461229)) (node (lf 1513271053890756684) (lf 85221278613512) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 16443662547) (lf 7969732104954111623176) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731932296) (lf 14228676692) (lf 8781478932684030279718) (lf 9731932296)) (node (lf 135802505339063) (lf 1015848) (lf 135802505339063) (lf 135802505339063)) (node (lf 5973401685) (lf 1130512368053829652) (lf 5973401685) (lf 5973401685)) (node (lf 3195139) (lf 8781388846397831544844) (lf 3195139) (lf 3195139))) (node (node (lf 253979) (lf 12214992950) (lf 1153040265150922822) (lf 253979)) (node (lf 4094074925) (lf 95665833754670) (lf 4094074925) (lf 4094074925)) (node (lf 15101321375) (lf 1130537657895387172) (lf 15101321375) (lf 15101321375)) (node (lf 3547567) (lf 675621313334919188) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483134469) (lf 112163272884259) (lf 1153056754604359702) (lf 2483134469)) (node (lf 3825541129) (lf 783713199668396062) (lf 3825541129) (lf 3825541129)) (node (lf 127557845958852) (lf 123158993305676) (lf 127557845958852) (lf 127557845958852)) (node (lf 131957033582820) (lf 1130537662458789992) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 86321394720907) (lf 13087653934) (lf 15570141288) (lf 86321394720907)) (node (lf 12282405043) (lf 918828887084204072) (lf 12282405043) (lf 12282405043)) (node (lf 64327135043605) (lf 10403020812) (lf 64327135043605) (lf 64327135043605)) (node (lf 134706416615604) (lf 9076545756577952743432) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 99516339626131) (lf 711654512695427100) (lf 1153049059096592422) (lf 99516339626131)) (node (lf 4362543159) (lf 7822284272944942678060) (lf 4362543159) (lf 4362543159)) (node (lf 761931) (lf 85222218366998) (lf 761931) (lf 761931)) (node (lf 3195149) (lf 1098955282677858316) (lf 3195149) (lf 3195149))) (node (node (lf 8117414155484147122316) (lf 131951060025456) (lf 17180754000) (lf 8117414155484147122316)) (node (lf 4228309023) (lf 7822284277342989189172) (lf 4228309023) (lf 4228309023)) (node (lf 140752589668568) (lf 1130537658029604902) (lf 140752589668568) (lf 140752589668568)) (node (lf 3178833) (lf 7231871355800711905300) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1105927) (lf 774708756574732316) (lf 11140726822) (lf 1105927)) (node (lf 3020201997) (lf 94568603549726) (lf 3020201997) (lf 3020201997)) (node (lf 59928551710733) (lf 117661971955796) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129856700463) (lf 8559928836122088685576) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 6346382602072256233604) (lf 963875879145463872) (lf 8560036937906308562980) (lf 6346382602072256233604)) (node (lf 101716973740197) (lf 963870381587218472) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834406084) (lf 1071941932861472780) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 135805928128694) (lf 7969885227341442498568) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 5838659591) (lf 954849992085504030) (lf 1044936275599687736) (lf 5838659591)) (node (lf 105565532897460) (lf 94566322126892) (lf 105565532897460) (lf 105565532897460)) (node (lf 1728715) (lf 16845946950) (lf 1728715) (lf 1728715)) (node (lf 3178789) (lf 108861181181966) (lf 3178789) (lf 3178789))) (node (node (lf 1351843) (lf 1080949679992406044) (lf 1351843) (lf 1351843)) (node (lf 140750441922748) (lf 123157382692916) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990851) (lf 140754334187576) (lf 1990851) (lf 1990851)) (node (lf 3391835) (lf 1098959680724369428) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10134610055) (lf 10940039198) (lf 135252279214136) (lf 10134610055)) (node (lf 7449468967) (lf 8855256897381701435422) (lf 7449468967) (lf 7449468967)) (node (lf 44535523106831) (lf 1130481580922486792) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129856913489) (lf 9002686722688942260232) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 96216999387271) (lf 13691805772) (lf 891802893421166628) (lf 96216999387271)) (node (lf 9002839869819446395028) (lf 123151745400872) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215052822) (lf 78072573550606) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1693417238545760312) (lf 82472767504396) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 3825393685) (lf 954857688666898476) (lf 9076870042139403075640) (lf 3825393685)) (node (lf 1564851) (lf 7896026214343152943150) (lf 1564851) (lf 1564851)) (node (lf 8389369885) (lf 2097307) (lf 8389369885) (lf 8389369885)) (node (lf 3244337) (lf 7305739393590442262542) (lf 3244337) (lf 3244337))) (node (node (lf 1368103) (lf 7527082315773431414812) (lf 1368103) (lf 1368103)) (node (lf 11953940565910645915652) (lf 131953610063926) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638241445) (lf 108862053679174) (lf 15638241445) (lf 15638241445)) (node (lf 3359079) (lf 7305649325995941199894) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1204363) (lf 3506553) (lf 972859988790345750) (lf 1204363)) (node (lf 3825541159) (lf 8855392004271011168284) (lf 3825541159) (lf 3825541159)) (node (lf 15503777927) (lf 131954281152576) (lf 15503777927) (lf 15503777927)) (node (lf 16040911047) (lf 138005219033168) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476787339) (lf 918841537910636588) (lf 15570108496) (lf 11476787339)) (node (lf 7583834159) (lf 8855401012569777553438) (lf 7583834159) (lf 7583834159)) (node (lf 14430150867) (lf 1130531058946473992) (lf 14430150867) (lf 14430150867)) (node (lf 9224480056519836713138) (lf 9002749773083725561864) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013707411) (lf 14362894422) (lf 8781541983078813581350) (lf 12013707411)) (node (lf 100617327796375) (lf 8855220876281263800364) (lf 100617327796375) (lf 100617327796375)) (node (lf 729175) (lf 1044920335634071572) (lf 729175) (lf 729175)) (node (lf 3350935) (lf 828739304498331660) (lf 3350935) (lf 3350935))) (node (node (lf 1269907) (lf 12886081600) (lf 1044953867785797712) (lf 1269907)) (node (lf 8389107757) (lf 8855392014166615818286) (lf 8389107757) (lf 8389107757)) (node (lf 12986944728738600517712) (lf 1130504672680280102) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293509) (lf 101165002326036) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630814725) (lf 107213927612460) (lf 108862657576996) (lf 4630814725)) (node (lf 89464347826474012186542088) (lf 918821190502776862) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 127557845958792) (lf 963886874261880910) (lf 127557845958792) (lf 127557845958792)) (node (lf 15772246187) (lf 134150821412972) (lf 15772246187) (lf 15772246187))) (node (node (lf 112710479093899) (lf 1080962877555081268) (lf 15972810860) (lf 112710479093899)) (node (lf 16308953267) (lf 11543085096) (lf 16308953267) (lf 16308953267)) (node (lf 102762974708232082422267924) (lf 1130494775330652172) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023543) (lf 828737103596027912) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670533) (lf 810733704497758236) (lf 882806687403638840) (lf 117108525670533)) (node (lf 466999) (lf 864785694777147436) (lf 466999) (lf 466999)) (node (lf 778267) (lf 1130537656955863062) (lf 778267) (lf 778267)) (node (lf 3244303) (lf 9002677718788222386190) (lf 3244303) (lf 3244303))) (node (node (lf 10551960982613777399822) (lf 7084261378811794538524) (lf 9003056061838852423768) (lf 10551960982613777399822)) (node (lf 12953575583) (lf 7822338320538517733428) (lf 12953575583) (lf 12953575583)) (node (lf 106994141370981130044981282) (lf 1130511270958104632) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195219) (lf 9002839851673342902292) (lf 3195219) (lf 3195219)))) (node (node (node (lf 4764803079) (lf 954848888547205148) (lf 130853024677926) (lf 4764803079)) (node (lf 90673421238057828838834188) (lf 7822203200455068467230) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928551661581) (lf 131955623329876) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507192090799) (lf 6789068426640514777096) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7527046286980775231620) (lf 12885450816) (lf 9076545771971115532324) (lf 7527046286980775231620)) (node (lf 134702322573461) (lf 954868679756480552) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002017000365523092) (lf 10403037198) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986913369) (lf 1071931485487497224) (lf 7986913369) (lf 7986913369))) (node (node (lf 118208171532435) (lf 95667175669800) (lf 1107986671322398776) (lf 118208171532435)) (node (lf 516157) (lf 116559775957036) (lf 516157) (lf 516157)) (node (lf 1663131) (lf 16846094424) (lf 1663131) (lf 1663131)) (node (lf 3309861) (lf 9530343438) (lf 3309861) (lf 3309861))) (node (node (lf 29140078370853) (lf 6715389547731715719196) (lf 29140078370853) (lf 29140078370853)) (node (lf 565315) (lf 7896071254737473241142) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 138001863278660) (lf 7315726437) (lf 7315726437)) (node (lf 3318163) (lf 90170020102166) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355901063) (lf 98966985670696) (lf 118760409858116) (lf 13355901063)) (node (lf 131403384971407) (lf 8855301933377975222302) (lf 131403384971407) (lf 131403384971407)) (node (lf 100949364644900102929465414) (lf 10402988040) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584194665) (lf 107761266884616) (lf 7584194665) (lf 7584194665))) (node (node (lf 6420178585566483398790) (lf 131948912164899) (lf 972867686713983012) (lf 6420178585566483398790)) (node (lf 31339772698647) (lf 1008922871206674472) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441649815) (lf 1098963530759962638) (lf 119311441649815) (lf 119311441649815)) (node (lf 14020088513050675347548) (lf 107761535320076) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 5973155863) (lf 864786795630952494) (lf 972885277557784644) (lf 5973155863)) (node (lf 1466539) (lf 7527136368864564609070) (lf 1466539) (lf 1466539)) (node (lf 14832804045) (lf 828752501791981604) (lf 14832804045) (lf 14832804045)) (node (lf 3424565) (lf 8781478919489890746382) (lf 3424565) (lf 3424565))) (node (node (lf 88859811120685952419553314) (lf 819740902410338332) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 13758931077) (lf 918839885421969472) (lf 13758931077) (lf 13758931077)) (node (lf 1099005867796758692) (lf 108862053908550) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3309929) (lf 9076536757075279380502) (lf 3309929) (lf 3309929)))))))
set_option maxRecDepth 524288 in
private def p35261 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfda9a0c7470ea54b06128838a8f374b043cd533f835a053299ec1d10c1e0c0c101533b8d2a1b4a99cc1d10c22080a99bc61b250d4cd628086d6a6671854336533184ea0802997c27102114cb61f0860d09ca106297cc3c325f14cae2678146a65349343d253278fbe1da2992c55108cd4c8e30e921d0ccb174c33244fb8ba619b227cc4fb09f21582990d29d0ff14c7e13b82008a230f7c2f684b107ed143e287854f0a214c7630684f108310cb63ef872e86570cac1bb832ca637010408586da81d7074413a820101d61d9c39fc8170e7d4c66008800d02d50bee006816c85ef0bec1b782f6a62f15e498ac5950b61492e040924aa6270e541c7839116554c46020808f002e036a0b9c1731f3e060c83641738302061c7d3416f82e600640b7530fa61e4c44822823120dd4c4611a823d20754c3e7438e7d046639e2986c1d7009607b2985d30b1f4e41b40bb8feaa6174c2c7cf817f1f254c2e0c281791fc54c2608e81448d7b15e429785b08d731af42e286b8a60f007c05f91ec8ee320543b853058d561ab46085303836204748f653018e1a16da97fc5fd03e94bf604c80d6a5f719b434341cb86e60db42cb81caa5f30be41ab52f787820c9297ac11d02d94bce2e085c30cc920063c5880083c7073c01b825d03c54bc608e814a8db7026406d46d78dae173436d5205833a48142b052ed82724bb210ac62504294bbe1de92608b730f9c2bc857b081516de2dc85450b6d4bb62c081b2a5d70c7428541b5833606d2974c5970b614b9e04c80d8a5cb128434f52e381320402970c2d902894b7e0ed824b00514ade02f92b6a5bb185433152db877a0f4296cc01b0bb54b5e308841787c2105a8bcd1790dd61ba48b45179a2f21bbc8e452d58c3e198a969c3e100d61062968c2b707154b3e37086df22c54b360288146a597076431085daa59319a439452c7824a13e425552c58c4201cc108498fa58a263c354898ca58b1aac35689aea58702243acc759258320943954777902e1dda95fc63104024af633487f88f7b1f7c3de52bb90461dca95cd29d0f6d4ade1f08417256b02243d1c7a310461ca2959c019003e0402958ce1d255f1b7470f52ad84920a22955c6ab0d522b32954c4b9254f20b43e4c81d0f914a9685386dd21491a6e2ed86fb0d361582951c6150c6d4a861c983ca903720b437987218e42206a94fc5690dfd0fd61ef83f488270f84209529d90461e8a94dd29b20b6085c822529b845e088c81c5299839e078a380c6f90e014a5e1a789648dff1be437f52958df20e6c38046978df61a5a949c3df0bc60fd2948d0a7213e1b8c84e46978d2e1582070c11d028d037606e800f01c14a3e2bf83fb08d14a360cb83b702a606f2945c197077203a40df5241873e193c38247198fd21fac3c941c9833a07220a7c4f524821d520a4c1490022053a1edc1d7008a17ec17481f287b30f6c1b683d88e2f002c38c8716a51318ec226442180fe10823a1c81d0e8510861f485070c461082943c1d90632084a269c5e503c5131e26384d30ac14a1630d8212a5070afc1c55281856e0c9a93fc051029549f600f816ca4f704740b8527987ce075c0298028a4ef0924132480d904620323cfc7df0f3d49d64128758a4e71a5436c4761823e0e2a38fc71f0ec102960d080a4a48702840804751a4861d42938c61f0c4e0a2a937c1d90426186c313843ca4cb49943a8526d8c4a084a935c1d9042949a6091816aa4cf04740b5474d8afa1d32932c8350fc1498e09f813900514986124828ea4bf15fc26c525d8c46496e1f48420a4b349142d2525787d2189c210523f833648fa92ac1d90c4e0852929c3a707ad49463ce8739902e1ce291ec19b24791ec641a87b0900f205c403524f8d2a1ad23c0c57b08d11c963928780a49b20943cd524b8c4e084a004c009000217a432983f52493201c40b879c8f9b20d43e652478e8e1f8a922c8290fc5490e41a88268fa71fac3e952418e421f423c2c7d30fd61e1291fc583247b0e9c0da523b8f3e1f7c3af5239874a48528edc58323b548de3bf881d0e9148d63cd88250ff548ce0ce81a1020148c6355839b0e0548be3bf881d105948b630e8662a457092414552298b821b52913d2270dd21bac8365227a0de1bb485550b9a0ea42c437790b8a44b17342e98662a44717042e18662a4431c8c418521f814e485290ec61d0da947e61ce91f8a4370e941e8520d87324832149c37f0525486606881b4a42f076c0ee838aa42b092413552138dc21b7c8365211889615823f7c6f90fdd483e03b8100a41b1be42bb86ab0e05482e8f883caa4131e3c3a3c82b0e8d481e07e81caa40b04940e4477d90561df2901c3eb07da1582900c2b305a547fe28b849b097947f606991fb83d209b28fcc5770c921c128fbc2b723eb09241d4838aa3e706542bb81a6a3e320a43c751ef875209aa8f6c1b503620eac0a547ef8aee1c0a335c7570cd3208c3b141078cd2172c3354105820a005c08347958e4a1e5238ac7150fde16fa8f5c11d005147a60ce81caa3cf127c26d4829905620a28f2c78d23c720d43a851e1814e09aa8efc3a307a147761d48266a3b7066c06a874d875a06d2391c7230e994766245858b0b4906ce0cd81b2a3af06542b58393034d47560cb858d076a06f22d4c44908cd169e2d485330b4d474e32083850ac1) (ReplayFast.packedGroup 6 0x40e49f5842d207d4fc691192a2a7d741049f5929b208a181c34193310cd21fe498e903ca7df06e44158204a4e74134939904aa527116494953eda08a1bbc81d53eb884e40fa9f4d2d7257212425f4c4b307e52a46548815317d14f9e3dd8496a7cb0dc40da53e380e24bd29f0c30f02e14f7e30f925aa7bb15e426c524180c649029edc5e30d0618c43fc866926614f662bd8466a7af4ae424953d58276049a8e9c03923a54f4e34a939ea7a317b41fb532784064c9c20c53cf82b210629e6c27504014f2e1b6832ea79315442da53c7874e06ca880c3bf03893ffe27891009ff33fe42728ffea72b4e5481f53c58572049a85cd0b921d2088c86853c38b0606c29e0c0390c0a474c9948418a77f13642ab8468a77b15442d850fb89ce13a487d50e78f761e727b6cf6d21cd4eee2cb81c6a72b410c2738fde9b0b112c0524d839b0636142b0537d88b60fd22ddc3f50b76105a9bdd23526394a263c683ca813b02742319288a6f34c742f1803d0ff649341fb53518c0a105a998c06304ea181c100531d8bc618c2981c6050d06105c970d2b90929440e341867b22054b3e9939338a3a7116c94942ed85da135a87cd1d325ad3db611c90fc9ed73db47b5847921f14afe05b8028a4834ee4308827523a548c6912939ea44f1c241ec52198786481e2cb91e8a3f315f41d581b4a3db15f40d84f6d88ee11d47b651d38f561dac10050b98472087c86b48358c420842415c2fd02dd2096901939481d7018c075482383364c0a40ec19b23d9205e30392be902b177c9be48118c124dea3fbc6fd23a51fd691390b88fe719d49bc47eb80ba4cc23f4c06b26a11f7e1f0931c85ff01ac17f47dd823e4b823edc6dd259d134e0e784d28fb31be492041a7832a069a0dfc197037d1f5e2c192188e0f1be438341e7839e079a0f0c1cf03c107960e781e4835306540d441ab832a06aa0d2c19503490fc61ef83f087e70f7c1f943f987be0fe20e0c197038106f60cb81bc8377065c0dd420583a2081220cc3e1083108060e8820083ff07440ff47d5878a481a3e1c6f923f11e5e37c92308e071be4381441587c21052382c6f90e09025e3cb809680db1e5c03647878f2e1e1a3a7c7970e9d1dbe3f5876e8f5f1fac3f4478b8fd61eba3bcc78b0ef11cc63c587308e4f1f7c393471d8fbe1c723d4c7df0f511cee3ef873a8f5b20543d6476d902a1db23bfc81d0efd1cce41587328c2720d4309477b906a1dea3c1c8350f051c6e408871a8f77205c3dd449d904a127239bc8250e6d1c4e41187128c271fdc30945bf8fea16fa3e0c7f30b7d150e3ec85428f7f1f6c2a1477b8faa150a3b7c7dd0a851cce3eb8542893b1efc24e47278f86127238dc7c109390ad63bd82b4848f1dbc12340978e66025a036c72700d9002e38d800a8e271c4c005471d8e3a002a9dcc61100d611dc20b536d83364db29dbc57d25d14c5e2949316a67301ac99c52ff83ae4bfa962c1d925894b9637d92e483c717ac0f152c787da4b1a96bc06b25ad4a261f59288a517164c94553b5877a486a3a6c19b0e99049e0cf81268d3f1bec34f425383b6094a108c1d90421083e0ec820e889b0fac22641af833606ba0d8c19b036106de0cd81b683eb075c0fa41f383ae07ca0f7c1d703dd07c60eb81f0841b0764106440b87ce102a320c6fd0c810b0e0ee82c289570fb425541ed83ae07b20e3c19d038d07360ce81cc838b06740e247ef87421fba936c07d24d94cde03e9336a4ab020492a53b386fe0de419353b1893e14229d7c0f1005109be2c0814a84d309a41b8826ea75b01d492d52bf84464afa97cc37706da4be29d5c08f008e10da8fbc3c123ed084e03981d9258a188413e828304250b8e1e782e2a7530b140a553a780e64d123b5c78b0ed54df611c937ca74b112c236421384264e8e186838aa743187427d921ca73f187436952bf83a209dc33c92bea57b4af4318539d803e040a9cdc08f001e040a936c1d9064649b29ccd3210c614e5e18d835aa60f160c983534583b24d123e3c82b0f8d4e361f0938ca72b1a5c2b0812509554e4e040925687ef0f7c1fb420383a2080a9c8c31d0dad085603e81d906460852925c1d924954e3e28a862b087d4e362738418a63f074498f47d18a861f4440e87d8a4970c64925538b813a15829c4c07b24b54e1e2f186030cf218c299ac31d26694d163129344a70b1a549c1c6250da54e061fd85308e5f1f7c397808890031cc44008630a6ff2004398537d8cfe18c2262c4c50ac14dee23e86390cea1972402c82510091cf6411873c901f205c407537984b617a422f935a8ec71d8c155537784e20aaa95dc1d125751e26127828886d720d43c4836aa6630744110933085ff0bfc99c528583b2492a270c1d92509137626e854709c14dd62f993738d0a4a8a939c61724e54dc620b936f81da1cfc3d3536d8b0206c29b5c6170c6d4da61bf8288a6cf18dc2ed82510cbe0a3a95dc201055e1d8e95d8762a6cb0dc414442e385c60d729b1c50126c30c740b7535f85d60d729aec2e305b20e2a9adc6390ca54d662fa8438a6af173c2e88028a6ab0c3c1c5535384e2040a9a8c3e106064c7499c9327a64e1ea2232c46508c615829a7c05f26591fc641287f10b7d4d360ec8212a6971ea432e87df10254d2600f80dea68f09dc32e53458636084a9a1c3df0066)) (q (ReplayFast.packedGroup 6 0x160405080990ac20dd40da552f8ad65262a96c3ff088154ae0af8165005154a624f852b09b111461778450aa4f093c147552587ce0fac23355238ace537aa90c3c30b32059c0e4551f8b12305aa8ec4410872186492d551b8786058c0e25519a4ca169aa8bc0d1036d54562ab85510a19544e0df9511a4ca168aa87c58d150554362e685cf0ba21aec97680288edf1be43b7550b86ba0ca2a84c57328e6539a228c5fb03e90a462a0845109750a36148837905191f662b387d8a943159ca5087d8aa0f126c3bd476f8ede1c129d9d3b3051554162fb81f4aa07032c0d855018ad21e5aa7fc4a7024d53f603c820ca9af535c41654fb8cde1c2aa7cc39703be0d1c16a54ad825252b2a7bc5730e0953d61038358a9e7206c3f7425f814e097aa77c0a729dd48be1b0830485a348bc16854f1a9ce48840d545b38af216caa77c129035d53b62b285210b3d48fe065923ea9d7148425e54e983be0b42a73c64f0ae61c1aa72c5730fb1538e1b282d0a9c304a425d54df888a1182a6ec49b0a2e13d2a6dc5950b69536629c84bca9af1f2425e54d5840e4bdaa69c6a10fdd5346419948ca97f1aaca5f54cf8af616c2a66c0c5017200a2a65c55108d953268f181c08edf1dbc41854c785661abca59547b8ade1bcca3d8702a98b155c23654c3819a045aa60c62f0de952fe15994b3873652caa5ec57d036552ee3f887a4a96b0eb4a5a54b98946049a3e5c20701ee0a22392c7cb0e4a0b52a5bc74f0f9552d62be9470a9670b4c3bf882d0e0552c61d29488a95f127c28554ad8d420bd2a55c0c9035d52a62228482a94f4ef423654a58c5e1bc2a51c0790051528641887af0b3d527e066826aa93b15bc3cb549b85d61ae2a3fc3c528fd526609681a6a92f48bc169549590521e5aa49c2f906fe099aa48c0a70355523e2b786a90e05523635487eea91705040d95489877a0f5aa43c3bd051d52162be93c6860f056418354838a9e135a2d9c5950b65520609a81aaa8ff03e490345b38a5216caa3ec0f9051d083e30d820ea8f71c84416474b8f5a1d2a3c5c78b106151e62fd81eea8ef20b4a3ac7210ded51ce41787ad08c151c606481b4a8df1d1c3a0546d87760d4c8ef44d189a21ae2a35c04f03d951a62fb81eea8cf15f491e54658afa06d2735d00128ca01ac0348e6aa8cb400475480671cdd400602d805d00be4002a31c5f1283551862fb945f808a07c28f5c07723d51f16308820089831dec3e284c0a8bb4ad420c545ba586506aa2cc1f501aa05229c6c0792719515e2cc81c8866b0cd418354558096045a9e8c4b727a13ffe03c8ffea8a70e9c1e846658b9a1992397c72f0ed150be027942ea75317c49d454518b3247a2a27c5f72545513634c82c2a67f012499f544b8bfa014ca005449842247dc9a6528780fa4a1aa23c04f0bf60bbc0f954458a0a496aa21c5e5283551062fe8053081550fe3bb82aaa87b181401885e5100150ee31e8252a87300b4a1bc059011150d601686030cee20064008088a733180c33b8475273150ce2f883f52532113c12a86daa863014ca0147bf88c21eb43df531f8c164c7aa17c5f7285b0b9c0f9542b8be20fd29bec5f126f950a62248640a84f0adc19452c981124b24100542580fa500aa11c31506b55086313821084c70b8413147358e261cd4058541f8d0618c29ccd399082d50761fa92350c614ebe037810b01324ebaa0dc03704ae4a62164c03d059207922a1c7c90a8550662fd81f2a82f0adc1e08328a82b0ea490a5413819a11c2a08c04500e6500aa07c5f703e1503693a87fb0c614c0e23b9302a817153c2d85407807e17c4a0382c90e3f1e8438f81e4a813492c99b8436a80f12cc1fb5405845e5012131c26303d950162f8929924760fdaa01c61b0bee50069a6821103e647dc0f853ff8bfa07ca9fec37904d54fee2fe81f0a7f301c404753f7808a07b29fac3ab0b0606ca9f9c03f0bca18c43fd924d24ea0fd494c844f04aa4c6a9f7c10b011d4ea601f83f703ca12b49d453db8c0e4f6a9f6c60704520802238c46b0a9211c29f5c61100d609dc23a90f897d300f45f453af8c2201ac334935304014e36142862124d54dee08e93af25e93ffe14288349ff33fe42738ffe89974dec8e944c5899613127a7c069271903be0778f4e87a70eec1e953958072116c2dd53858b461ccc3f145bb89261ee43db924d253a16ea87dc2b705e1204631282108e7f0afc97242e384a2176a077c0ef00e6410487d847700ca4e149d38d451a8e413430684170f4e203c39f84350c364cdc82182111fbe09c40bc904f1f360b8c10990491022411a39fc47700ca4e9c826860d082e1e9492690450e7e1b74821904b086240f42f193030b3a14c425684d107ee00f47cd5385a1f6410423b840d01de01cc0ec903b270a10d430d904304224d3437686e70782412c82685f30d2a49b49b3939511f94e1681d90450dca1bac826938520954ee626a840aa4e718f404dc09b04a543ee939903e9fef43ec7fb473f8e7e4112939c0ef00e6495a39fd3ed0dc64e9c82642ff843e0bfa288c3bf07ad03be7a7903920824fac9f78435086640f4821806527721eac3b5861104ea081417e84770f4e1cfc07780ed00061e9492685111fbe0c0c93953efa7d641049208223208903be9f780eea4a317a4049803904b602c492883f4a7d7) (q (ReplayFast.packedGroup 6 0x13c2fb846f070212bca9c84df0d1e08846d08d0f1b6a117c25b8b448d1f552c55b44af84b636746de82212ab50e0612d823707010aa612d8009113a0dcc1c2826b0abe067c2a681a1095e08dc15492790bee11bc1c0cab726e6117c6f942a98c2a084413882370662096c1b9838119c6366c39693750eee0bcc1548343156512be004861504b62274009801506e60e14135837b1ffe084434785f7095e174c9b3468f9ffe02141b9838504d6157c2a6846d0222410422e8972895f3ffc00a819f034249e42fb92cb0326339c6de81e388be49420c9c3810ab64d1439d4009913a004c00a8373070a09ac2af855506f615341c0855b0fee1d9c1458009032608b411d82370d1e078c6c88e33095e3742347c3810ab632e46678cc1095f17dc30d93450ef1078e2a6855f113a15542ad87f7070a0dec3b3828b0012064c116823b046e078c237802b002600541b9826b095e3584aa585550ab655546de8dd924964d1492b84290a1912be25795571bc512be30483e104b618e430d84af1afe36f42fb85e90fe6117c2ed880311361a3c38a44af8c360e042ad9337268a12bc2fb87798bb61ceea9c869e895f1554206855b0a2636046978d9908be13c45a341e380a62ac20c9c009070a0dec3b3828b0aaa156c44e837304d635a40f18c7504b6064c1f78c83045e08ac64e8c8b266e4d1463d8cab084a10bc649850b192e13c423a8b528327078c63a825b18e60dcc1c2826b113a0dec3b3828f1ad219d4015855f0326066c2a6819d08de323c2f487f308be202440589e3149e1cec3cf877907f215c4071827101620ab45a18095076a0e4c2c981bf0ea61d1c39984af034d078e44e808d034206741c2837b0ece04041474009870a1d9c138889d06e609ac004802b194a19d40f18c75008e0114661953f197217a4155929924ea1dd20f1c67504b60aac3ba880524ea1fcc0f18c83996a014c0238c82996b323c0228d80994b157c2a68cd7194a096c023955c80130e141bd8767051609c444e802b001254fc65e85eb25321d6c3bb82ab0cea1a0470c4009870a0dec3b3828b113a0dcc135855f033e15340d0927908de013c0d0819f24f209c40158009196a343268ac319263132d633a81a1033e49e4044872b0e5a49343bb8cb49a1b335c6f5825b2ab532d6155825b198617a4aa583f48013016c02f81a1033e49e40ce8d0d001205b40b58cb5063234540c08dc0996b016c004924b1a4a13fc0c081871a39002633a8639196a00246994d258cea18e46608dbd0013096c22f80089a1b016c02f8d251c0634ec0c0924b1ba132f6a9f8cb91b2219d41558775100a1fcc6c08ab180a234340cf819d030205d46bf8d2f063205aa3b3c767197a55446c48373070a09ac6b4953f1561361e2c6951299c700ac2af85550a9a156c044805f030e360c2148d86956306840ce8ab104f204246714d89990635ec11d82110c363622aa8ccbd0ece55446bd822d045e084430d8c9caaa355443b38d692a7e19d40f1875b0eee55840d0819d0212337aaa8ccbd0ece35a4a9f8cb918ea08b41b9838504d606840ce9551156132f644e87671ad254fcaac8cb92abe08bc10b8ccf19b232f2aafc5eb008e19d431c802b2ac64a62aacc54d0abe2274023846f06e60e1413587671ad219d431c953f2ab2557c2f581e32ac71d6c403954b0ca5558613c82aaaabf011caad8d80aab3011caaf95591b01557e023822f042e2d3c22f8de319b23682aaec46f1bd6556e22f8ab6a86b117c1fa47678ece35a266cc61b04211d9e2a6855f0342067c93c846f113a01141b9838504d618e433a943518ea1d9c65e82110c02186c667823b19b11d9e1108766a86b096ca1a955988be2d3aa1ac25b191e55646d082110c4e186c6ec8de300be177c11d94351bb9556613b82211561555e22f95558bd2554e3f9880919631e7c1fa47678342067413b860b00ba08043b3880f0cba04246588479198d554613c8109196154feaa8953f19a5554612b825b1b19553e0d0819d0211551e10b9040913b551c1b9838504d6067c0d0889d04b2096caa78cb8aa8306840ce810904e24b2244ed54706e60e14135855f0a9a5504237954b1139553e0f881d70b8e00a2aa6c3b5079522760cf81a1113a227c014554baa96117422c8cc2aa97331c22f8ddcaa830dcc1c2826b2a82067c0d083e724f200a443e954b086635ee6bd8217045a321a6bdcd7b0442320aaa5d54b045e088c6bd554b9b12085c6d5554786e60e141359541033e06846698daf2a8e00a40eb8d8d04ae552610b887caa8f0dcc1c2826b2a8236bc66981a1033a0f9c1f48de71bfe00e4308806b2a92363412b85f1042e4a64aa38756aa93171c0f855478cd24f34997c201265e33e2aa0c55f033e15340d081d900520f9c2e3846f2a82334caa381f11b19551e1f38de704ae227caa1c45b1c2955062a6855f07ce11bcaa0854d0abe0f9c2378259113e550c6618459198d550e1f39542aa8b017ca2d55418b8e0f9caa0825b113e550e22f845d1bb955060f88cb8912701ac40b4891833e06844498891005154fe12c8cb899b306840cf9279198601140278c7519664de425b8cd90bf60604a9c8cc0aa7b05540dd553b8c4e0204a25553985d207baa9bc0af035154d61f683e90a15548e2438567015e06a43a59522aa6715a49058704aa63) (ReplayFast.packedGroup 6 0x1ad4866536788824eb421b535780e608329a7c3fb08cd4d260f48268a67f099c998c2d707154cbe0a081b6a6570b9c1344d9b8b02366a983c24d28514bfe3ca83caa5b31fbc09486a109b94b0e1da81bea56b0eb406a826aa4b30f0c1c552578756378a928c55708cd45e61d4814101aa06da87cc64729ed3dce12491dc8fe337040f8804508811a9635287f09e930eac0d94e57875207ac729c24904cd390e32f86610bb538fe02494589563181c5584537833654c2148c537052138ee1ca95329c670e74a914e2f8aca53aa712c03f28093866302941e9c2b003c9834e0f8b2254f2701c3992931134e11a84d2806f00dc9be472782464f8238dc063279912761f28726856b0f9438d424787ca12720eac1d50569025e0cc809683a7074c1234dab873a36aa699c3a11a6537fe01f942a8f8b01ac3e24df7807a4f426f9c61f288937ae1cf94e69bcf0eb4a384de38b02522a6ecc5f703e5098e02582629ba3088c99847df80d21f7a6e6c3bf240d372623e86750c1209e431c865c9a4345e436e86e50dc6459a3ebc19b0fad1f560ce87d485bf0b7c6904d0d8bf23432641c3e91905370602993fa9b7b014c97f4daf8ace12342d24dab8aea54da6d0c57507964824a9b4d9d8ad60e6429385a3248e54ba6cdc1b3036a02649314d99874215dc3a38829034e52b43f74d918ade04bc1d081a69b1b01bc1464d8982a647526c0c5890ad6168a0a7c14f037935fe2c88155037935a62cb87090b6934ee145828f0132528a69bc395291d34ce2bb81a89a5f13947a4430b8b0606d2184c30b06ca0c22692c049035a4d2499f4d21823e513268ec05d27d9345692692752751343602893b899f300fc2f883f699df01c493d4ce799ce08ec1108f7299cf394c1118e56996f067c0d08cb684034af41004ce380ee042266bc4e515e9334e0268440994301bc65040098be20022665c5f1007e332a667c1531a5532e60358cb8801300fc0044ccba7a20b3438f4cc780f648ca661c1a1033a0a1403c80fe9983007496c4cbd810a045a39dc4750e7532e630890f8859317c4164493f826604bc49f4cb783ae012c0144cb588ee4ada659c085087532c609981e49957496438247eb84761faa405c05110153296024810e9943042c0034b93896e2e4a649cd1527f1323e1c283730336068406c80dd0096099a641c19f03420764040802898f717c401f92c3253131d62af819b0a9a068406e80d7009a119a639c4f111f92d1e10d8088968b01f418c820c968700340844ab3a1ce0fd2558c5df045218c251fc0790211278e2bb83a10e09273e9458985a3ca0f2a44ec0812841226e9a2850c907b35841118d489017067c0cd932a9007088411d8daa8ec709dc3b1931e9003116c01c82570be200260049298895f12bc2f2940c8eb750fc3ad47f788ee01949ca47f384420174397931e8fd708dc6e447798c3618da3b3c7670ef225c414c899c8ef30a5c14f89788ecf25bc4c282a512fd1cee30492b688a3013c228468f80be4ad49a744d380be50f2265c06526e112be117944288e7014498443c98a2a11020f0c19f03424d5a0c9c61908710026658875e800f22741b9838504d6157c2a6800719a600242378de703263284022953f011a385422d89728327001c1b9838504d622740048de70a9a157c2378cd30056004c00a81e11b1a013c0c98e2f04760f2425784731c7512beaa782850d1e36ba239c6790c06132c70a43c9800e0dcc1c2826b113a00246f38015002600ac669854d0abe11bc0f08d8d009e064c717823b19f250e4395924d23a638520c9cde703c236341e485f70abe0e141bd8221046e36bc6e6861b0422064c2ed86411ffe4d9a1e4cde703c236342fb8d21010a12bc39587290e5a493433487770f764f4471f84d30e7637fc3b38daf0c360844a9c82711b9a10e40cd819d0a2a18dc3378e15055e4e5422d8477092e11cc1e489cf147e15aca8947678342067430887eb265d1cee2148d211bce3894aa18be889a7017c02e805b1bfe36bc69b8619250e06046e644af83060224712805f085237fa0f0c22d28c61d7c3cf937d1c29002666980532a7e011c65080531b1a08b40288d210056101420180090e561ca493a929d25320784a2185ef058a38bc71f8425085e37fc712934f0d761a5472140098112060c02f8e25084637fa003c89d06e60e14135855f0a9a001c257825b0012011c237808d2a9625ca004c89d000e0dcc1c2826b095e096c1b9838504d6157c2a6846d192e117400444af8056157c2a68c75008e0114021846f198654fc65c84af199e552c21a8cb3198615342ad8ccb09b212cc5a244af845e134c3af879f2526331a003c007196d073e02f867f0bbe08ec3028800800f001c12d8085113a0dcc1c2826b0abe1534236873b08ba552c70780530cfe08ec82081cf28861d5c3ad8777055609c4aa7811119de0164257473b8abe1534236825b010a0dcc1c2826b00111a3e02e86072a81002608b8972800f227401580090bd608b4aa2802b000d12be015819b12e624ec41e845d2a9602ac028871302563462003c22d0bd6506c3ad873904b6516c00380b108ba552c2128df687030fd4154c79b01110026154825b010a00241b9838504d60e046bd8d9b0d0a2aec34090408703096c004889d06e60e14135855f033e15342ad81a124f2)))) (q (q (ReplayFast.packedGroup 6 0x570a161c32105855a161a4834f17713bd67278f2b03063bd2aeec06f2bba0402b41c00f001a0402b40d6232af159fe022808e81ff007c00c80fe8587048c34e82c2a9030e642b89480a88b0eb4a22477d843a3b6a167c77d059d28760968a1cacfb2c340ef8b6688df51e49868dbd28d611bab3dc6a9179559e60978fb29c9b4c340f680451c9959de77e930d207559d61ca8704ace7013436d5497a92e1c1a34dc6230d3559c609991feacdf0edc5fa566d874e144261ac085031d1c1e1cd870689f7173427d4c33801e007c0a54b49969230d45b4864b18d52d266198647169130ce6198b66acd704b47cf46bb8bf21aeab34c01f0032040a62cc6ad18b11a6634c86b6accf48dc7015665857e0c9ab31c3c124555986254869eacbf007c00880d8acbb007c06c565b8d5e15bc09994b2acb31c2ca584a1d82662872b2bc39b21f15956b1892212939594e1a092091c0559460a4812f1f3d593e1df964d874a0f5ab25c5772c6559261d88bf4ac8f18642ed559587865652aead5d50e9159161a183caa87709fca1d564386e20f42b20c207051158fe12492152c7b099cb1dc04b1bb158e602281f2ac6f1d3c4198796ac6b17cc31b85cd0d6d58ceb12920ca81b186ca065631873215c409a81a6ac5f0ec41e5521f8e8e487ab16c5c10d6d487e90f8d32ac571d1c0d3562980a64ffab13c5f30d6d589641887231c05588e0088019011d3a462bb83a11d2234cab10c26b04ce587e0259418ac3b1544234561b87da0f9c26b561980960124178561797ea58563648c62ac2701ec037843aac2300340a3560f851e0a2c03c92e2ac1b005c00680daac171b5c8be525f880e050c92f446f8afe11bc2ab84deac134fe47285607abda011417855ff8c5e57fca4756058be61ad4b01c5cd0c6d58061d192daabff149435494769867193c61955fd883610faafdc24f017e3612afcc0db036d57de2fb85f305ed57d66e084708db3174c2e586d8abe714ac24f882187f6497a3c3c787104157c603e828cabdf076c0ec828aabdb0bc4ae681f0a5831bf496055eb893e14ac2bf83fb09ad57a60b1815d0051579eaf1807d05114fb637d93ecabcb012402582f6abc70a3c14495e18c424d32aefce871cf6087473c55dd801e023aa1dc09f2875576e3518714aa2f160c1d59516abb31a5491486b4860f1b2418355d7894e15823aac7552bab1d0c0c5543fa4ae0eac0cd85830fae3854a1f55d38b861ad2a1fd43f1e9123b647688ef00515746414948eab9f209ca4755cd85e217ec17a55cb8d7e144a92cc2b724b157261cf948eab8f50e41c555c58086051aae1c07702d55706037808eab7f013497e55bd8b320732adcc5712b7156ee22c8dfeab7304bc29284c2ab6f0efc8f455b58afe119aa68c12f29a156562cc81670399477e1df91de89eb1b2424d851702b613d2748c74f2b2908ce7528e9104663abaad9c5590a961362ad8c1510315482690483ca829f16440a7546fa8de0642ad5c5712b5556be3198686ab5b15c41c995ab825e069aad4c06f00e60a22ad3c34f06a22b8aad2c12f23fd568e2059441009a0992ab5c3a903d255aaad0c5cf0baa198aabec6172afa1b52acfc23704760884889559dab2e1d528f9c3a123e53ba60fc906499173ba41178ea28fd71fac64e82391915566e75c82231dd1566615b8324ab2f1d0c0c754438742510aaacc3a10aee5562abdc0a72af556564198706ab27072403b91e8ab230ea409e80cf035d563e047958d008606baac6c041011d562e6468239193d5626038816aab0f1d1c699558586fe0992ac1c6b505f145e62c09178a9a30e848f9874f29a14c6698c93f8ab0312ac2b0557faafe08c41129038aaff39ec10c8e78aafb171431b42dd85ba0e2a9cdc06f273555ee3918d32aaf301c40b855778f8e1d02abac073102155ce14782890c4255c6039934caadf010c17b556d878a47d2ab5c0cf04c955a60a881c8a65f160499755678ae61174382556587620cdc1e55443a3e61fbc0949442aac705940e3555f872a1c0aaaec70f20f120363878d788cb7203432d555b83ba516a89fc45f227d55663829557a44234caa65c5452995555637e824d0715511606a9444aaa3067c15c91f4aa9f15dc1d09545034d528e07e94a2a8f71aa4292947aaa2f04f4a8b554b9ea653f48285545a4421fba9d4d1e901324ea2aa1c3292a8301f4108553d8b0a1582a9cc6b505e949269248652aa6f04dc09e8028a69f15fc9a75533876a0d3c4c28d7eaa630fec2385523a3ca06faa7bc0a71a6553ae1fe9366a9cf0dfc1b8838505c552b61bf837105e5528e07d8028a93307249028170a9170aec34f5471a0f242f437290cea8c70bcc17a804f03e12d263248b48a8b70ae40145459875247d490b82bb0bb551362bf83fb24a2135a6c6c0731b1951162c181b6a8871a8417c4de38b060eac6f187d703661f5470a943f826e00a2a1ec28b281a0a3aa1cc4490896094aa15c54d0abe31d42365429a13e410410e9056a80b06cca0281b485c7485c171838aa843012ca07541b905234daa06c0792699501602480daa7f706d40d980490db54fb615d838aa7c33d747b286e31eb51ace20086b30bfd4f462e285c10db14f361c59217049a176a99fc3a9267d4ee60f58268a75b261494653a9839247a49bec07702054dce00f8170a6e3) (ReplayFast.packedGroup 6 0x37e470e869b255d5d5637e9754acf71becb3d537f8c624dfcb9b57738c0e1bec394832d253a1ffc96981070cde18c436485e11c9659ee174967aaee31da41969736aedf36b437e838706fa0a2467a866d2482187c6fe576d8cea1d8abb5d7510c3e38d412a805d0ec619ec70857698a021b4ab23c6fd0df60fa4b2357678dfa15741c485530a9637c46ed83e90d355d9637d86b4aec71bac70e57618bfa1becbad575faea217f41f386fd0aba0e242a9854b03ae1a6c30f86e51c9219c4861575d805a0222badc4cd0d695d6670f86e51b8938b67168dc6aeaf17ec35a4e098dca3822baac61f0cd95d4e2e086d2aea31bf437d81d707ce17f42ed52d584e219b240ac6fd102a367c6df8607270e4c746e9866f25a920561f486fd0aba1bec1c485530a96075c40a869b0bb6187cba886e51be15d469c386e51c9120562fd88150c0e1bac6db4815902a5d3e3758e40ae9b1bbc3718dd49c5b1b947164cb984ee32e2679cda91ba233caba5c4590bd22acc24b5299844601ac1004f1584b24a62031c063044609d41004cab84b23c524dbc48d0c8e32aa4d1d74b136e193c4d1574b8c9619244d25749874e06baba3c4590bd2105c00083f48403181c1005745abbe08d41149038994b010c6525743825e5754ad55741873e1924655573f8b1a15a4b54573d8b2e0efc0e441e7807617bc0f3561f85d2587ab9dc67b0ec55ce60658470ae6b00b4b9a4b4780622d1ab9bc05d2e6b088404452d38c224b4aaa9c45f0072554ab99d03b20a2086c73e567d807e079a5e9d67d17a55cc62bc84d6ae5f0e9cb43561180325842b96c0cd04d12af63258abcae57149c2d34fa99f363e9c7d4822d086a396ab94c153076e08ca8f3c5790a52479ab93c5770b3e49143f754ed9036557a22ac5210d5215cc37c849b0b1253b43f087e30f8e20a425c87030dfe0d8c22a877aae4b0f2c38c85a6903f15ac4a347d38fa6207ab22c38f2c89146e2c4851b0b45535ea4e86af29ad5c8e03c8cd889eb164427a530380ca4c0a9edc22327b538560cd8e14adc70e4cb7156618be61de2a97c3992a5d0b0616096609be701fc6f95721870a0dcc135571f80624102a86c5c12a1950ce01f94329a7757bc69d476f872a1dba9bdc07726f532ae2b48caaae3b100c9ea8028ae0f0e4cb835125845e085c892571ba53620f4130821d2e33320411d8d62ae2f534454e571586fa1582b87d70f01bd5c4e1d983b116f95c461cf8702ae1f007c0a3570d873a06a2b85c36d06515b8e1ce96e2ae13005c00680deae0f48240d4570590c21aa443457038b1a162455157018bf2102ab7fc58d12b5488691094e4adfb0ed46bf56fb80fa4bd2b7cc7471a66029c1d4826b06fe36628f0cd991a660dfc8f052a1876a4a82b7bc017001a035a868d0d10b495bd631385daade749b428456f1846a086c8924f2d8c9e3cb2b77c37706da0bcab76c01f0022036ab75c45f1e055ba60908146adcf085c1168eaaad83075cb6052e7abca4b9ab72c09f071550f61bf82b728795b8e1d08b3eab17004415c813b2bd94cbe1d5932ea7ab128c9ea52e585764b9292cc19d24b136861ce8da09b97562c11b823b1b955b861f685d70b9e1b5428456dfaa6e06cab6ec39303515b060ed826692935b044a449a18ace15944d056db84b2095c79656d98d6a518ab6bc5f30bee0bcab6ac05d04ee088430592baada715a42b28c10ada3148c28e8c54a0571b2481556cfa9a230ba756d59f1d5a088c11c8ea49d5b567c757821f1d853a5eb678ead042e3a5ab67c22d04424352b66c58308cd5b2eb0c80dead9329346d589bead8f031c01453d585724f52b62c16f024d54462c6951103755b0e2b4856b0ace284ab60c94b05422542972c6b125c95afe2b4856713495af617b82f5075207c29e6c3a9279928862b4856b0aca2882b5dd09d20b242ac7ad93db20fd44fe89f9158aa471aa4a8454938752524a998c37706da0be251dc2b905f114fe29f834d067228ea932c39307220e544f350d1a4ca06f2119c58d2a2206f2113c3b52a45087617093308433086411390d1043a08d41194227843208f41138232a1a33a4c11490d084335aecb5e8219046208cab5ed11304363b0ab5dd0e921ae089474c56b98bf21ad2b5bc37f06e20be2b5ac50703915ace03b80792b315a8e2b48567151525c64b7897097ff15a42b38bfea8b7485ca2d838aa0bf09e413a905e92e325fc4b896a315695ac62e685c10d695abe4a6895105362522185c0cb0615482e69b839524155ab64a5829712995aae2c683b52d53169493281bead4f26140df56a58772361a29fca3d067a29c229ec78d0a7a14fc1b556a3852a259251bc5690ace15946164a35ad4628dc14b8a34ad470a6c1508a48aa2716341da9512ad430d2c19b8962ab9b0d4456a5539ab9a54e24b7d69b12de0a844af569f8a4e1bd2b4ec391072a25ea58ccb19073e2e1a9b9c01726e55426327839f2a115a6e14b829b12b925c614a8970ad3316046f35697803200340a65695876a2aa2b49c3b91afd5a466e0930d08e15a3e3a38d33014e09a2b46c51f02aa1d546bf56258aee58943e1568ba61a51ac0d7568987160c34144559d9c1e147c0aa959c859348ec164567b8bf61ada62cd67b18b22f52b3dc6ab2cf55a1e2c081b4abf301dc0b64321803e0044afc40ff81fe)) (q (ReplayFast.packedGroup 6 0x39022decc232f1210342de873d0ca610ec037967f021637c4668473d8b7a308c206838706ea194c65f80a704d610ec022922303e1194e37e838706fa198c0838621051116f63fb866f184619744428ce91c6233440768cf51ffe36b41108df5193d03b62f4806508ee124c2dd87b90f6e000c402924d253a1cf4ba380ed0b7a0a543294ce998461fdc3378885197e4de4693823b047231dc67493a707b6340c36e8d00997f22147ff8cbf27ae08ec6fa8c88a7af088c4424cbf844632fa9bcc47727ae4c729a3c6210cd91fde32e866f0fee029c61188852f121a346f8823b23a608e4111879d0f76124c24b859d0e1e352c7ff86212ef633a4ab8804506a65e126f8c0a7070e0dd41358e311a7b096c5a74d2799ea088c6724c23984638f461188851be2329cbc982370442374c6d9942f266e349c0ba8d3c9be3197422c8df118465e24343866f0dfa0e1c37d837503ae17dca30934308ee33f41358df580de37d26f8cc230cba5e2471e8dbf88b21a0461d4c238cba5e2423a934726f237c4718867718465e2432e840d268e11d49bc8df11c6219dc21d845b19aa56cc2e0838706fa36fc0398211051e5d3e085958cab67197422d8cd5110a152c2ac82391b9e50b4b0f84df2f22390425b8c40a6f35e2432e93470d0d4dde22d88e2a68f11d437e86fb03ae17dc9a389070bb54d1e23a861b0c6637c46dfc38706fa0a2c6df4df188b219cc6114dbf9b6219ec13b8b948cbb37a46df8de51bbe1bf432e866f0ce64b746f6465d9bbe4ddc6f6847526ee37b43048df11b7e37942fb8ddf2f121bf437d81d72686197422e8813198a1ea420b805700be4d1a9bbcdf11b7e37942fb86fd070e1bec1ba81d70c2a176c00a81f104d636fc6f285f70df61bf430a8fff1b4633044428221268f32446fac10b2cfd19766df8de50bee5e2437e86fb03ae4d0c32e86010c2a186c6f68da30c724d1a32ec6fd0df6176c66089031202190c6fa86851bda182432e827104ee33646d153439846238c31985da9be336fc6f28ddf19d611dc6f893430f4d37c603286fb082e1054300860d09c61b4c6f853438dfa203c6e48ded0c2a198c3428df49b7f221411c823b044636fc6488da300e64d14445531d80ca11dc9a84885910a3542445cdef1be11b2e94e866907c2074499c92d30d961c5458b864315e52216bc493432f364c742fb9343111604a4bc481d7110a5d94ad9967b1b8a060421a8c98910b04a437e86fb0a96156426f8e1d096e5d3c58188850c8e176c3198b00a63b4d0c445803d02525e242a5855926ee17ec26f97570c0a48d470e84b716062bac3239378a46b4a4c91a931caeaf384471b8459096e2baa9bbd3432f124ddcbcd8e10a6ef4ddc9a197892eae116433e8aeeaeaf18149a1888b0df619fcbab5377a68617a4445803d0df619bcbc686050c624de43fd84ad096e49349499376af1b19bc9a185e9111600f4bc4840d0dfa0e1c37d83751c22116444083f508761e643ce8045100e07c412a935b1c6a4b2c135976f275e36b29a1d3431c2d5d5e9bc84ad096e4dde35a8e1ca6874d0cbc5888b02524d0cad9840d08725e3421b534391164ddcbab97951c8217b425b8e312f1a4d0abcac88b26ee5d5c3028e41096e1a0c9bc57578df65d5a9bbd78915e614bc588848715f5222e6ad9795288e15642a5888b09ae5e24bcd9376a63b181433e931ca6ef511cbce979f095a1bf4bd0942d05ce1704a358e3104aa1a0c70c87fb0ffa49343bb83f700024e6471e93770cd95e86a238e412f3a373c3758e30af3f178c2f68e36af3b12b4a23979b086a4d0c2f68e40a6874d0c651579b88b22bca9a1c05f00660aa49a15793881a10ea445c88b1ab55d3e57886a915d550d601c943491175e54a23979308b25d3c445978d8bee1bf437d81d71c825e342ed861b0c2a36c4bccd3eb1c795e3644284350962389a445c5f7288e1bf437d81d71c82328c2f6805f00660224395924d07ee1cec71e86150bb61aa4445574f88b61164bc694471b9e5d3c718578d881a0b9ca358cd508765e340648148af2f126c2a191feaf2b346cbc89793af122bcabc8c4591a455e3e11d8ca29b7313946dc578d808a0b9cb11814aaf1717ecbc5542d809e50b2715c6dd2f1638aaaedd5db0f315e2e37d94472f1536ee1108dbaaf1756cc35a57898aba152c233578784f22e52bc2c38706ea09ac0f6578384ee2b12bb5d64703ae17f4b7a8dad1b820884bb54def8dca1b746df967b1bdd391e72486dd1c8d19c631c86710ca55e0636e8ca89583329c644838706fa0a2c1118ac0ac8f075c2fb9646958309dc5604e098c4a370c7048dfcaeff00cc94956f58dfa1bec1f496f4aefb5d3c6e746a59b7e37943758dee8ca320143528650aef7188437e84770cda0a1463b47a38f461052bbcc6fb270534466888da92cf636dcbbb86dd1b715dde37d97769a230fa437e855d0712154c2a581d70dc636e434d85fb1a2134c62a983e703ae17f42a586fd0aba0e2434d8db92cf61b746db4d118dd236da3efcda72cf636dc2f0805f2ea2014c9cc8e191b661fe43ff861d253a0cb46dc87df011234c40178d1105ce133c97857778c4613f43694e4b8bfa0f9c37e855d0712154c2a581d7283e17847038e2b0d361b8c7254de19bde1ba46f057758dba430aa0fd41f0dfa15741c485530a96) (q (ReplayFast.packedGroup 6 0x322431c847504ee4d2c96b40ed81da140402c97510bce591c30f86868bcf0164ba88633010a10fa280c0ed010a01646e082552ea21404bb58681087e185430b861b0bce1a9402e86288d4b154c2ac85091b4a36a423a8db9188918a6110976c8bcf154c2ac85091c0a39247148db304421394583450181da154c2a585b10cfa01646e0850104762c3457c848715de03344b4450180b218a46e044fda85a136a076c4fd0cfa016411d80ed1b820e1c1ba850104d513f602c8dc1070e0dd413580ed2ea213f4310842f1b5a1a04110850081db0164ba884fd0c4210bc3008dc10aba154c1be854b0cde1984076859d0a5e5104227846d019a4ea408285e71b5a0884bb745e78bbe179c11d86308bcf4f9c3fe40ed80b203b49c0866f00b25d4427e861d0c42108c21786011b820954b1483750706510426684cf05ea1a3438783c70d4a37f471b8dad1c72088415885e70d961dca352c0590d4a369411d87de8d4b01646e08255156208a43fe8777056118a61c3837504d516f633e86731c6913f602c8423085e0214ba886011b820e1c1ba826b0d0e1a04280823b044236b43128dcb2c3e13f2280c0591b8225a457c80cd28822bbc2978487161913f66fe8e371c6a38e41f0805f0bce11d431c8691082e23fca5d40ed80b23704076855d0a9611b406080cd2ea2014c1f385530ab2075c21184fd0a0216f431280790a2654ac08045bd870e154c1be828b0206564c08245018c3a144ca95807725c513f602c85fd0df603b41fd86b5084610bc6e0855d0a9611b406a80c1010a5d44b14805306ea154c1be83830ab213f4280861d0a26038417a971b1aae352c9208ce08a0318a428090011ac635b46a585df102d13f602c97510bfa0f9c37e83870df6154c1be855925961894147851300fa49e40b0820c81db14aca2040598f3e591c6b1805901da16f4bc484fd08b208ec57944fd83ae1e7c27e96f50bf6591c352879f09fa4a1418d888a89fb01643cf964701da16f427e867d0bbe1cf46d1805d100a205c13897551bd91cf62de805901da1e7cb2384fd0cfa5dfc92687fb156208ec688881489fb37946d680330bd2116439e83f480b31e7cb2380ed0b7a37a471880330bc601646d882af8452181c341937e80b3075c37d86fd0f3e0fa427e8e3d0c3e176c2fd8e4101da37a401996471c6216f444e8fff04e21fdc67d868300b202243968777055e1b741e390c3272e5df227ec79f2c8e38c40eb88391b625bd42fd8e410dd2389c040862724b613f4bba48399bd21e7cb238e310bc603b402e88168d8309dc36047f78f3e591c076823b1c611976339935a81db16f4bc480ed0dfa0e1c37d837503ae19742fb96471bb63254a3088391c0209ac22c88851c0a4d0c6fa87f6910b1bf437d86150bb623c43428e0a907303b432e96470b7a1a04700465d8cba1e7a404cced00de4fba3fbc47919d91e7e0768d568cbb19743cf8ca308565e2c71387f18dd239023cfce310cbb19743cf8d630fe237b421581d70df61bf41f4861f0bb617ec6f047f188561fc43fb81d72dea17ec6b847f783ae1fc4b7a85fb0ab2152c26b85bd08b25e2403a87f70962357a3fbc62715d6496c3fb86e90472371a3fbc5530ab2492c44d47f18b7a116433e83e92f121bf437d81d70fe2187c2ed85fb0fee36dc21586e91b511fde11186070c3e19f42ef86fd0c621fec926929300024b5410047f19b661a1c1118aee8f3f19741f486fd0df6075c64f8ca70c3e176c2fd8ca90dba1ba46569777193519762de865d1922116464f86730caa5e241c3837d0fee1a1c5c68aef10120a2c6e5807b268a59ecbc08cac8cbb16f433986552f12011403a87f10bbe1a1c3cf84592aa610ac40493ef0cba33342fd86e919b520265778655070e0df4147889d171a09e4693479f8bbe01d43398655070e0df43cf93ef051e33ac44e80631b451e7e1c3837504d6331422e825b1695197607681d70cba01140f882550aa60fa40eb854b0dfa15741c4869b0bbe16f422c867110121e7c8e98cdd0dc610ac71547f18b7a19cc6f284591bca1954bc4854b0ab21a1c2158e230fe217ec71b84d7096230aa3f8d7890caa0df40eb96f50fe236b4915827717192016114805d04011fde1388277113a322239ec79b2e6d1b06110805d259119766f797668b7b03b46fc96471c2216f40768df92c8e38441f486fd0aba0e242a9854b03ae17ec34d967b2eb116f670e86dd0dd2387cbbb8e0c81db03b444285bd1c22197470e823b0472088c64c8dc51b4e4e9c957465d847608e464c83db1b8916f62fb80ed0cba221437e83870df60df42a5855903ae385c2de8e1b0c1218e439e85db0c2e186c70f8da70d82332414582770442087c64c8dc51bea0f6ca178cf11c3a346c26f847d17251b060e885e907c250d43cc929d0e2a1b04969473d802a503c0768e170b7a386c31c86090cba17a444283e1070e0dd42a5855904d61cf46e2942f2c3e346c26f8e1d096e37dc48888392bb51cf600e838706fa08dc10f8c991b4e37d41478cd88b7b03b42de86851c4116f637e92dc81db197444286fd0df6075c61185bd0bee185466085db002a503c331838706ea19bc342826b0e7a11640768d051ffe36ecba78cae8e7b1a1472245bd8cba16f422c8e310cba16f422c88852f1e08e41118dcf1b624e9c1ed90c30dba) (ReplayFast.packedGroup 6 0x13da449c3e70e8e34cc05384712a5e22e43d881890a2a15dc0ca86f907d2227c0588093012a5be4242877b066213ac276969f031e18ac659488b8a2a168c40b858b0a5623e2442c1890a5e22144734887921a23bc2bf9524902f20542d1418983121dcc404d4d1122d06261f383e9086e202440b88190e8218ac21c8085110e53444868351111604a48f9818903221d3c0a8851f106624643f795350d421514b0d488b87d20f9c1f684dd09b21a842a286f10dee1afc28f8509123122162bd952490731174841481787ce20e2404c3e7102e20243f188398e8e20a43f487f71a661fbc05384710d52239a40bc5870b1a2054a9a83e92dc2059c43d48158b16162447e48098aee1ff629385a28fef0e843a388292ace34ca3f8c7f111c6123448047f1890e122c47847e98e8e20a496c91f28fbf116c22c95588f3f1d1c41491f3096e1fba3b9c3e707da15e43b984d90eef1a84094954e8ee70f9c1f6973087f312dc1fc47638082334a164c03d0be208ac16483f88e7b0c4c9d1472d826604b44e846cb959a04bc4e446c1a79e080a352c5e50c611a6e93783c119b119f61d394888ca70e9c6cd46298bd250d22f3c5e71fce13a484c45e789ce13947f944b5896a3e842588fae896b12d425990868bc3427437190a68b7b15e42d84559845e08ac83744fd8456455a1c4c22f1ac50c062f2822f1c310aae02980ed190654ea076c2ab01da383402c97512c520e246e282e91c3a1ba436f830087131b9c37783019c3e185c70842ab860203b41558e10860310bc02c42ab855603b46e297632ec20162155c0ed00b25d44b1482e90556189495880592ea20aac30d80ed1c210aae0768059055610bc70842ab855603b402c8e1f2c520ba436e8e1c85570164b1482e900b25d4430e86170c4603b46fc8e1d1b4e384470d85e1112503b602c82ab086203b2158c0cd022503b615880592ea20e2427e862506022bec02c975109fa187431180ed1c0211d471e44fd85620e24ba682b11c5a0e261c482ab00b217f42a5855907b613f21c4c059055610c407683891c4d14061118b14871301642fe82b101da1bec35a87f08603088c11c8d9e85630aac02c84331ac50aae02c85fd05620c04a1685bd05565dac02c97510c0237f468b86150c3600bc70286c11b490aae2de80590bfa0c04a16962905d20ac4ba886011b8209541f386fd0df6075c1c48e071a2e1784017823b0d060abca0f8da50ffa4b2c3bb8e05055655840ba827119da34d418c94fc8713075c02c85fd2dea0c0469880592ea258a42de81d70bfa08ec2a983e70a961bf42ae83890d360c0417482b101da180402e850101120cb43ff84231c950c0615880592ea217f41f386fd0aba0e242a9837d0a960e0c0eb85e7192a3234b2396f50d36187c64f8c89064e32b41808ac08bcf0ac402c97510bce186c3138e088bcf0ac402c8dc104aa5d442f3976b1bfa370c6d28615046e0174b9d8e048bcf0ac4076862b1b9601646e082552ea238046e78db10c3e5d7c02e87631c790ac602c97510562189437e83e70df617f4965861b0bce372c31486531c921b946e946538c521a0c23a868715f118a60768e308bcf0164b1482e905625d4430d8d630b7a0164ba882b10c4a1bf41f386fb0bfa4b2c11d8e4700be03b49cc85e11c8116f60768ca285630ac407686830cf638f402c85e72ea110362ce870a85630164ba882b10b7a03b420685e78c2a38c2206c40d01da0884bcc45bd870e0df46448c9f0c2a0a2c653847504ee18cc5ca42b1856216f46448ca704464faa2dec0ed04765e64206c0ed1b610ac6076840d1b62016411d97510c3a03b428082b12e6d140602c85fd005e430c69186e5285a373a158c0592ea218746e082550e521cb4334929d0eee4ce43e292d3056209c419c86c92ee63752206c0592ea21874b148cad0dca3234174978081db0164ba885fd03ae03b431485bd193e19f4280840d1929140664f838706fa5bd430f8c890d0e329c14582232f05103602c8dc1070e0dd413583e70bfa5d4407686290b7a327c33e85df0bce0264300840d0ca632242808223253218743188271195a1fe43f486cb18fa03349be46538c5203b42de8c9f0cfa01646e0838706ea09acba885fd07ce1bf437d92cb0c4a1a1c6538cad08ea2be46e5961f2f01179e64f86fd070e1bec1be8c7700c6322431392cb192a1a1c653828f0bce5e1a2dec62900b237041c3837504d65d4439e85bd0c4237d4329866f0d4a33b46fe8da50bbe018a352c5bd00b237041c3837504d637d4329866f2ea2187431086290c021a9423b8ce51a0633d4693806b0bbe18c43fc8669253a10c49968cf28d4b0164ba885bd0c3a18846e0838706ea09ac39e86292c520f9c2a9837d070615640eb8df50ca61a344d680cd017251048f4843101165c7435e850902de1c3c1a983268b7b01646e0838706ea09ac31485bd0d0e1a946fa85e71352016421896291b820f9c2a9854b0ab2075c066808b299a510435e813b09b6342c3858d5f07b606146eb46a58e7a1a94702473d884e0162352c6290d0e16f402c8dc1070e0dd413585fd0a96156421384311bfa37ec3528af90472370c1ed942d1c0e345c26d84b518811a9602c842700a611e4404462980b203b4ba886012c8e185430d8681086614022f3c47708ea33f2280cc95194e))))) (q (q (q (ReplayFast.packedGroup 6 0x240e70b825d1142240c471889e9107152ca9247398a960f9c1f584670e71210e94383d08e7317541f48059124e00541f380230e72036c12e8e011c7a37a470b8cd508ea4dda12ec0150046036c07683e71142210c8208ddf04ba3322421c48710851ce602c89270e72220c45088e3113e240c12c83ed81da154c2a585d507d20fac1f68d9308ea360a481c0ed04b24102471c0ed0baa0fa41f384872082386c6ef8df908fa117c12c8cf11992042c64c822d00be31ea450c90311c6193c45048838baa1a1c1f480ed1c0238f46c78e1708ea10d4441822d19451ce62a5890b0e72385a5cac5d507d242347ab847921292e4e23b84751ec12d2eb7390408bab175402c8926956315bc24d813329ad26a61e181c8926b08b410b822f1d5d23de21a8116909b53dc089483f81da0992148c49b025e0a443bd483b869e5c1a06cc83b0046005406c884d108620fc0578f2c91c30e944d4488581f256522eac85307ce0fa4ad08b4b0d0a10dc28a8b9311c224d444288f70baa173c2e3866d120e0ef4243858b294222ac558809297272e4c5a54aef95de23da5c9c3c7171b16743874b4b910a23dc8548aef890e241a1e9c3a307a52bae883822321c11fa63f4952e801309640044093812621ba04ac0f9012922160498853110a21ba049c09312692b0622d84591e1124ae39c91b690cb2194049892a95630eb406481af04d250b4a2949d19aca19fc6b049c9a0fa5bac850491f919e1b2448f49a98bd6084c9da4969873a096c0d4492381da0e1c1ba82669233192c719491783023e62488d6fd23ca5532486c1551fe9242e1f583e708ce1fc2480c2b72bd923fead5812f28dd23f60ef80ee8e331c641e548f9890e169227ec22f09f923c6a4a87e290e7162c2c6887291df15fc26f48eb863a0f62473c5c70bae1adc92b86b4917312242229472914703b4a00489b8192044a449c57111171ab48ff4887828a137a440c3430d560e543cb94b310660d9497f4027804e00541d68880910b0fac1f38583019611a2440c0c92d32052c0d748618912537a42ec0cb265d216e25a8fa6908b160c06581b687a70d4c1e942f587460bd241bc5832a05205e86e82211d3d20568c2845f1e5d0bd615b835305e920261ca9564900f121ca5047e9a48e169a3efc911012621823e6d1e303751e7eabf973280b3016449a479d8f3a11f423a8f708f3b44a423b8f748ee716542844739926a1ce4478864f11451ce63238649113d1c562f38fea8e2708bc10b912e8ce31654285465d877e51422f5c3bd255913de2f58f1488d7095c748425d84ba11aa249c2571e6111ae22f889e871316341db90d0860715fc488857b1246160c434856306061d1c3f18188860704bc1f583e7034a029c23541898b0614542b185a30b16055e481809310b902561e291e880b3024c0ab80590af615f442d88650c8e4284244885c80b3024c24981570312173c2e38027003a00542eb83e7012a1c4c297852d07060dd402c86b50da61c346b88d752e0a06cc0a582f306a64d3493d88cf1a960c0c696409582ae16c42ca8094831342a42db83e9213635e424985d50b9e171c013801d07d6175c1f6852f0a5a1ad486697050afa15843698597219e198c0b690c91fea11d463941578126171c2eb8157031215e42be970526e106260ab85b707d2426c1c480930926173c2e38027003a0fac2eb83ed0ac216542cb852f0da61ad40b690cf219a3fd427886a91215055e04984930712055c38983e907ce10e421b946110de007400a94b5011d055e389866f0b3a0fa41f38157086e1a148519085217e412401f974a82af0fa41f38157211a41ec81f85f10cde424c12c84592b7618e4924415782ae13dc0c4415789ee055c82085f107d2007400a83e7004610e4850955304b23c0c32e847d1eb2042c97193b725d215ec06c465d90ba2284064884489ef11d448343898b8e0fa42eb83e70aa601646a88d791aae351c6ad83891ada11d435e88f90d6a1aa46b84389807e1a146b18389246a359a249c19b0aaa171c2eb86bd2e0a1ad46b743dda44236aa049c0931011055e6ac8d5b0e2642a2049c0930a5e1dca058c3c50391024e049892681530e8c15b83531b3102562e785c707ce18dc9b3409382ae5cac04a809307ce1f8c3a38d33014e11c204ac493012a1f8c3a388291a66117c4f1409582ae5caa049c1572e5620dc24981570aee065437c83dd07ce1f843f187e50f621f343a388290f3e1c848f98d330fde278c473803d0c5217b43f487990f3a145429588070e721a8c475812b0b12238c05480b101260254440848109061dec1a8867109d61bd2249c15703130f9c83e415782ae124c0c483e709ee19744868d512116353c389c5ad0b56480a32ec189092614bc49344f78b8e175c25686b509ed19163a487c9097513de1f386a9210d124e0c485150aee124c24387f70fc6205c29594d111f1124e0c4857709261f8ca68888a89270f9c3a38d33014e11c447b441187460f5a0abc1890aee0f9c3ef94d1110a221c44587e30e8e34cc05384710fe2062428a87df29a22214443857711161f843f1882913c61fbc2f683e70e8e34cc05384710c521e7440388e70a56205447586a323e604ac41b87bb0e721e6401e87e50e421d0c3e683dd0cde124c054865d112502a605486450e261c540ab84110d8a) (ReplayFast.packedGroup 6 0x8cb1381d703b2205c00980211082045c06f8887117722ec4874887802600942bf83fb08ce155c44348bb8d5622ea40bcda5102d36ce07c828888d7359423592169b63435411190fc9b5b43ac12b8f1e88d711ac0eb904703b2085c82e488983b2075c8308217209511ae1d383a30b9217640eb885510fe222443e86b70d5611ac8254da98d56219a6d3c013003600840cd80d7000d24a61d296c0917f22fc35589289083212c35588409b4b08b410b8eb49b4715eca534d9fae8a577c82d821b2089366e1da88769b2752748f8964499e316440aa8cf08f7f065c2c987be9b1f3fe47fb90f48f7f11143df48a58732594a44ac8950d56229242bc895025a215a6c1c87f0d5622226b7c58d0b26312a6b6c17f1d09358e12d8257208d357e460834111b1243e46086ad121d22ee35488ba9aa340ec10b9050866b0acc19a49a3891252a24bcc61927111b8637091650dbe45d2370c6e10dce470a4b9c9a312e625e4323897a9a970a3caf78c9a930b26140de4d47856e535269dc57907f61e04297855709b134d637c856f0e6534c683b906d0dc641ba696c5971981349e1e29206910304a44404d2382aa14741194d1b878a03e40e24d17878a33ca688c34f2a99342e1d3857d28ca33f40d94d05a3d2564c6464d03894e057c2864d018a3a360267ed73d19aa373267dc525069e5d0a239c4db08e6135a3eac5970fa933d61c785772ca533ce2cb9207002a0722678c3b50eab1d540de4ced869e0e544884ceba3c64a2a674c393069e339690495aa99bb0c649ab4cdb8062517266ac09900920052669d1e919a30db40da4ccd8aca168a664c395291e47c44044cc58b2a4ec2660c57b0b69005600a91ea8ca700543294cbf802a5c7265dc0152dbd32de00a93cc99670054aad4caf802a516a656c0152a6d32a600a95e8994f0054a1f4c9f802a378a64dc0152945325600a945885c700541714c91802a539a646c0151b35322600a8d3a9907005465b4c7d802a390a63bc0152a5531ce00a926298570054a664c23802a4dea5ecc01525bd176e00a92ca846300542ed4029802a00a2101c60700ba08c45ec833f04052f662f2823100621d9493a834903c92f0e970931c972b013ca014b93899e49fa595c6fd268d2ca62b794d6899711dc265481190220ca41064b2396562e4c591864716512e4e327864917852cae5e28b2b0c962f625a3c04300e204740b8931702951e6e30d9570806f00dc3cd975c95df0f1c95d4acb80ba2d1a497c58b1b3924ae076822f044635f2493c6fb0bf25d6a48fc22f042e36b2485c0ed123e242c6c7491f84b2095c66a490b84b632ea483c459169d240e10b822d1911055e07681571b2523de6248ba70cae319a473c6fb06fa0e0c19383250c2e5da2471c121240a0db40d948cf868224420d2c12f0349231e00a83c104920adc8fb955103425c84b0c80292d66590245bc3a1015e53c2455c37f06e20bc2450c0531b8250549ff489f802a02ecb63488f802a030c95f487b9fc639f40ba8f9e90e700546528029016e0512396c349069e2b2a365c72d0d9521be00a8cb7000d21a62658003256d0bee00882fa90cb1a54b32485390a6219479584591e45219622e845f22fd214e8d08f3108b6461a421c8431d0e088482d48438476088c73d47f189e2423a39cd0a30e7242323efc0f9078a498236ac3c528f9175e2cc80948bab3a0c1f6d06b03023e92049c17b20d501662a585530b69005604980590029055e1168ca6802b00543874093a1520fb448340278a4e42d200ec3a10355005600a8853074a007406493fd004d0076437801d10f6024c0ab8059124e007443985a50fc61d1c3f091e3251a54bc467946d118d055e429801500b2249c2b185690ad6379c4344027802a214c0649453004e4cacba4409390a6024c02c89270fe248fc0ab848b10c90076049892f10a60074447829d116d173e1a992808b8f149c3f443e9877a48aa1f3c0c904c90e260a983888127214c02c8927002a17542e783e90bae0f9c04980c9247a239c013946d0a8a1b5429385c72dc2247c8e2918923923ccc2f695532185171e00a80930192175408b84350d0d0fae1ce95aa86071aa4b884189831243ac11b8e9a831308ac1168ec481b31c2cb364023a17208ac11782172225005600a88aa803b0efc2ea85cf01f20a3c880828d06e2210a00ac01d07ce11c406c801d07d60f9c00a80232d9a035a06cc01d247e171c1f4801507ce07c40ab81890872042c18180d883130164493801d247e062239cc47d1eb10c0e2ea8b93172906261f583e72a4a56d418181890fbe1f8c1cf95d087db17541f4909b08ea432206cd04104b2428200ec01d0e720164385892a803b1ce402c8927002a008c00e80df01b20fb447b80150046037c29385d507ce45fc8d091a311063caa06cc01d0e72036212ec22b1d7d007639c85d50b8e00541f3802304ba036c00e81f12082223c1168edf1c9e3b3c76e88838bd2554a00ec01504ba0074047425d80b20e9c0cd89270e720fb412e84350a4e17541f483e722fe46448d091a30bd2554c450847d1e564c6c7c4425d8e7200542e381f1208209742e7801d022a223cb738211269a4b6c13d873c8e730164577892687db1754343425d80b2249c39c825d0a4e389a12ec059124e220c481825d1142238c1f68259113d)) (q (ReplayFast.packedGroup 6 0x3ec401790a7055e1a962ef90c28c07321485d86a50c06431a352c7571ffe3d92301c23b1f6200bc01d904d1ae6429c39d88ec80771d5c7b28c851f62430c3289063217608bc01d867f09ee49d43fd86a50c061da67ff90c68eaf321485d8769209a179411787571d1a109c84c90a7263a4c8470c4757a186321485d8769209a08bc7d8803b0eae13da3adc22f0cfe13dc12c875a8ed3321485d8fb1101e00040178e8d0ed217f40298d7300e60aac451909921861884863847d1b92204c3d49350901f17f40298c85217635cc4348e8d197601cc15588a32132188403290c708fa4d443d3880f1b92430a65dc8691d1a321485d8769a0c637443b487a9084e32ec84c4869990a42ec7d8823b030205d483b8ff310d2418cbb88dd090d30c64925807d041a4d3484c82710c021884434847d218d23b647690988ddf1bbc8594cbba63a429a648c1831f613216642842f216532167d8843303063a3233bc6eb2195194633b8e8d0ca242646428427211132168538c851eca19dc74686512132085c216880121763c34303868327e5321633b8e8d0ca2426485393db085a42ea3afc45921851d5e3af832d286d194633b86511d1919de018821715961cac93a84f72185196e15790a68ca3429c308821724823d9432890bb0bca386425787f9275e3c32328c21724823d9432d8f0d00824ebc08587570f3250cc328465b842e2004328c433211112be34184ae8c731bac83b400588b218e433b86030bc60f7c23a865b2e8e4a4c6ff83f10f4a001401e904d0ca23ec4a2390ca8cb711d431c865b0f311bbe3779076870310bc21a90891d1a11642f4803300be0e023dfc6f90c8e1efa5e1c1c7038a15146684b9585d25062498c011001a05c2257c22f095d24ae0cf8c2b2e4124a6a9792471a0113f627e904092433eec0ba8ec0919f0e3c46741a58ae2069245bc575116d247e0768b94912704d44494913833a55b21fcc03d07f1243e02e973491e701ccac648ed81da54ea46cc0ed2861230e07694249183010c9fc48af8a523312456c5991a05173e1dd85ce859b17c4b3e41e7859a079a163c379058d229e076941090eb17dcb1c486b81da35f242cc0ed1909213eac9949890970f04b444719875632ea2e4c37728790c1e19f830685975d44a25421d81da0872163c38719210afe15f869e84e715a458b426d894613620edc2492569075e38c85a2804b33ac3f040218776006e1ac83d88027229c494801b114e076c0eb96c104d247741c683ad014e230c00985c911b1004e46180a710d609b401083b3004a03340098d5f032a029c0ec81d70df234cc3a2874f10661fbc16382cb06d609cc81c402590d6212c2bb83432e0d00864358025115d006e00d802111b9172642c80258aee58dc69940219252229a00dc8a7109e076c0eb83e710d6075c0ed83e707260d3c00d954d0f1a1e3c3c991e30e8e5a3c3d788ad0ad616348ea91d702f2168a00dc39303ae172443a968f0f1e366c1e540138026006c01280212e0e23042b588ec87cf0eb41f348cba146421422c90be9177417c45d48c18aea5c1a45fc217045e44da0eec92903b922ee7a882771ec122ce1e0832e915b09b4490489788ee2f0a43bc597039109b64358931069e15dc0ed81d7112e229c43b8747105234cc3cb80a704da230a43bc3930f1e55341e58877076622cca3f884e912f0e4c42788970f1e55341e58877076651fc45948978e8e20a48f98d331b56523409480a711e634ec489426d875209b244ad2450a35224629685b6911316f42bc9482910f358c784825b04b23be243fcd9306ca596a43ec2b32cb521c612b8e2490cf15a4aaf48578a3e1b24379485587263392420c58d0a4e20f62b485a28bb3147c67845d18a4a5d0a2e4c1d903b60f146d9446b8a4633320eec1dd077a229c45982951119077649881dd08d617242ec86b7114e174435588c28ba3075c6cb82591c8111ae0ee837507a211ac1a9888d03ba232c45385d10b9218dc0ec81db0036009414a884f11660a2414580f90d0a05ac43b81531a8511ae0ee888d03b2075c495891f1b1507762e485d908d6210443e887103ba0e8c1d383cf0d6e20f44448854907b221c45d88670c9222fc3468433086a13720eec84108d6004c0ed801b03ba00841c5854d0336157c00380df08ce21fc2e485d90d6e066c2af801b000e1534009802101be119c42b81d9086620f46c1487f8b92004c01285d903ba075c1fd81472b0521c60ed801b004a077443f946d0746225c1c5819d10e205ac667487f90fa21042e481d90026076c00d85d903ba21fc1c580071b4e1adc0858289112222546da827519fd221e0098025028921fe1e785c903b217640eb86b7112a44ecaa4910e90fb229c1e883a7074611ac0ec81db0bb2075c446802307b2589c43f8685051621f414a88ac90fb077c0eb834710fa36a4877487f83ae076401185d10b9218da433c1d71182243c433487d802600940a281d7121d21062358841110e0e8c694887c90ab0094009814503ae215443f890f825a243a43ec5c903b217640eb86b7102e21f412c910e9a5307640eb88951b060964751822121c1243e12c8f9a910f21041eb4857804a066c009814503ae34a46ca825910ad210623581db03ba21041c581d703b235ec6a2825910f921061e783a7074607642ec81d7111a) (q (ReplayFast.packedGroup 6 0x4e009892a8ed3004c66a475f8026345a3adc01319e51d5e0098cfc8e77004c682471f8026342a38cc013118d1bbe009888e8d4b004c44f401580260052329c0130ca51a660098cbe8cef004c38c465b802632b2328c013195118e60098ca68c53004c64f46078026326a301c013191917ee0098c7c8b5f004c63b44ff802631ca267c013185512be0098c228463004c1184029802600a2228ccf90be21c7a033c06726790f260298b9487034d3c2ab8820865b15140e44301845a3ae20eec2211d45004e0ee888d00260a8446e42ed8196045a16dc6c900090aa61d5830a84df2b0477f423d84de06ba101c9c9158220e2100c5790a5e16ba0ecc17f02f63a120a6cdc1009e1372031d2852de500ee2969314806f07a4659400580c6418c0ec80051d1a00ec8448033029a1ffc19694371eca01e401b843b0882189c100414da1860534859806320c6076401b90bb007642249c390c70c42001474680330bc619fc318860521320204853977f0f421cc4100c08900b6496c27f8ff2829b00dc01d80050791018e01b90bb000a3a3401d90890066178c32d400985b61a62002d0c3006e42ec00290630c0e076401d90890bc619fc31880630ff63d94926806f0c523c340858099214e4a4c0009353040100160ec8037217600ec8448d7300e600143008605213210ac85390b3029a430c22c8009209a228c2fd8602800b00dc85d80050d06429a002c00503b200ec84480372176178ca0e875f214d001601b90bb0076422401c803d007e3c347d8904d288e432c86180050c7107668618037217600ec844823b044608bc11c8e8d20c6413483b80051e1a078c44187691ec900161ed90cb006e42ec6b98d7504c6084c8638005213210ac39d4005a14e00dc85d803b000a42220a6c037217600ec8448041008601147868fb1209a12cc4384103857a53fa01bc03720c619dc0818e8d03b2080c7d8942f0299080e85382030c2a431c0818e8d085a426401b90630076422423a92d70f4a49343af8be88407040c746842d213200dc831803b2112080ca1783db1f62432c6fb8799253a147c9694203a0ee040c74690a7085a42642fb803720c618dc8678685218e11d410f8cb8829b41dca2384ce8207080c0819077029a4134a178c90840742cc01b90630852426411090c30702429a081c03720c6089402e803b211200cc154803b211200cc85381030bd2430a081c03b21121d7c1fa40ff80ee040c07f414d8dde00de0a68e8d006e3ec40c0817520ee4cdc7f9414d829a3fcc01b8fb102f2076621a90b2829b35cc453904d006e3ec499b90770076422421a90b30456501a01bc61b03b200ec6b98d75029a138c01b8e8d086a01ccab88043085a42cc66c83c10bce047446093e3063e00a461191e9049e153c2a28551071602940d6887305da038201bc0371fe6080c826942f02f641da101c22d214e00dc7f9805b00764224019808906021caa01bc14d09c6186c03e803724b6426201bcd7300fa247c826933720ee08dc08e803b2112429c019805f006e3c3402480891a2a1caa0a6d0a7007642240a6942f209a4cdc7f982031d1a01cc021842d011e4264034823d1eca11dc20a87a506034934add90c2847b00ec8448fff0216431c786867b08ea4e52101c14d285e413401d9089266e3fcc02d822d18f60964861414d829a3a3483b823d213210a4101423d829a3a3402f90771ae608dc11e80791ffe247c863904d0c12336a11ed077029a3a3411b8f651d1a017c01d90890066429c23b87a3011105360ec807300863364138823d023a2304216802901e6429c84c80911eca01940a6423d80e63364138861b2ae20f046b988a7209a010c83b81d9007642247f98329057a00a4048842d214e4264034814d1eca0264786822b1001053623b936f082900ee01d90bb029a10cc746403b88a241340a68e8d214e10c4859823d2132181401d83010ff24a747a7931d1fe63d94328906303b233542578f0c8603114482690a7047a0c0484c445180761a9486584d51a1a114417791db02911a960a68e8d08621cea11ec14d084e3a32101c1872165053601d814d217610bc8598203209a50bc11e44cf8dda432a11ec18720ed080e377814d217610bc859818720ee4cdc0be8ff2829b08f40a690630eb618ac042803b214e10fc10184cf2882413211ec14d20c600ec1fe90a7040641343ab942d00fa203c83b4203829a418c3ad90990d06134a0a6c6a507f608f439486691a3a09c4101808500760144328904d05ce36f48ed94c31ba20534b4b939d1ec91a9601d8d0d21961ba485984cf288219da11ec23d0cef1944826423d840600ec2fe82e7121e3c3411e83fb1c7d08f601d8d0d28821ea486542038076080c3ad823c840741dc8318203209a511c33b423da0ee08f43ab807d101d08f684c90770d4a431c302823d209a00c47ff8f65196a429a3abc75b03b200ec2fe942d20ee1d5c407c17b1fe51d5e01d8051023a00a440790b3099e1d5ca20480f810a4e3a352c23b00be429c35293988eb7108c85986030076430ca23889d209a09c4018875a8f53133c39d47579c2a038239dc6e921651bbe3289062855f17f4a16403b855e10c401d41038206070cb72403b990a42ec15790b30076413437783db0c051bbe37790ba8c071ba486542af9d1a180c8318c852176) (ReplayFast.packedGroup 6 0x57c30344618a4212342b386a90c8e4a7c416882f10621f243d687af0b3e14ec29c846129de38ba6d8c41d087136a64d38da7890e26b243ec33310f90c0618090e09b4b1cf469485fb0515366e2fd828c9b2f0064006814a9b2b148c62b4d938a4e318a6c5c5272139360e2fd8688916708244594d7d87f614bc21c4d758a4e32126b9c0cf00510f9625183e49ac70ef46afc70b24a535761ff84708e3b1c742df4d538ad2169492294e49a9b1d1c8f04d4bab0e1d4a6a2c62f068e1bda6a1c39f126534ee1d88bf29a531bec9414543876a2a8a0dec57d0a85002e0de800a8b7f06f42df47c1837a1f0238ec1bd0e391c5e0de87169a2f0eb46484d15877a0e941249355276927261d194888407080c4e44d0b878a06741d482491cae50549f6892301a617ecaa88d4a897f0fbc25f4d05886e188c9b34d038756324267fc5771c0533f61d98ba699e709241d683c5033a395c9f6956b0bf60a3c6a580fd01f655442a5867699d755448fb817099cb0ecc4524cdbac2a001266ac6b9216133469f686d2998b162c6244cbf8ad6289a65dc3372759211e423870299734d04a974cb58a4e5ca2656c8f517a132a62938d8691e315a44788840994f149c2b48850993f149435494772919326ea7e820d00fa4402648c57d28ca06cc0248c8d878621cc04c9206990b14c485a49258af635a218fc31f02462492639c35d0655308e1a781d69267523c922846a924b01f40b8491d89165d0201ac747105200d248ad28b120b478c19c47358772122c074973e86731e343f08827079620f4376886682370ce40eb4035837a0e842bb91f3035243e408d80350e6905360f694790299231e384867c87cb04e441043e38e8a1f844138d332ace16920dec8c70a4e231c0de856b07ca0f8c49986f9032a308c9c248fb8c6a1a3247ac3532c01237e59491e891af0ed4b8348d5825a0d2490043df876a482a0dec1bd07be2492403c3bf0b32201c32e41cd8b3216bc0e648b5871e5592454c0bf01a200a21efc52707bd21e62cc849f0b02066c0e391e919a616bc1be938a90db0eb4a55485191e2168a1efc8d710da0f7c49948078ed207221efc3df12391ece2c5880687c30ec40eb43df918e0f8443c856910a2166404a88b507be237c47d89152d320a5c45443dfa47e0f7c47a43e18ad21be41f283e3032e16349c243df837a24941ef83e50b320efc32e873b0392564c48280e3122a057c377848707c25d2446a87b29847162c4824481894e057c09b93c487c30f841f1858b09012f0e5e18b2981ea03c4014492d878a181c0e2490991d20f0c2c081c523d205742a886ef04de2372474c0f52a35235e463858912660f941f186f90ad2235c9c248958ad222543cb48e599de045246ec4ff26d9218e07a88628e770e9c1df873a91af0f7c1f08d5d1aa6108c6a648d58f8e5382466c1f90611231e0de8924917b1aa445b486381e213fc41b4543875a1d3405e81b3019e1d7a25dc5430975217e296930089730cdc42a41bd837a165c35e84b91266245429288fa90931b5c16d47cf8e8e53da279c3fb108e231a25cc7cf0a4a24cc35484f30ae20f7c1f284b90f9220b4a4644f389e6237a423c6a128991f3e0de85970d7a24520dec1bd10f113ce0de84f310f11efe384964c8e67165c2be85b489e71c7c43644c18b5208c20decc2312662ca4279819707ca1f3c0de87090e6615f491e80a7125a2414260891518e623d42b984890f7d1cce399886c837b1ccc46f81bd109215bc423885e90931be40cb83e507c61dec3c688cc908f0e542bc803b2a66218a0dec8df072a1be4279819707ca0f8c2be81bd1a6a23742b9884711aa0554424803b11d12126a6788d107f6154442480cb0f01211e2be884711ca0c2c01d83ab1212233c45e41bd876a13cc3a9878f037a23140bf817b07be0f8446b48d18afa00ea466c34f11891f3e37c84f3032e0f941f18129190a1f3c46687531a6a23742b988d1072a23561da834f1309234646a838111a11f3e09487330f9d321627983df07c205e40ba88d7a11e321483f48c5872a5532399c6f9032e0f941f1857707421dec39987450f1a209c3a991f32b56380c381928d02521a8446288cd02aa05dcaa688d523ce235a466c1bd076a237a462c129118a0bd44664c85884e3a1263ec57d0b6131ee1a7920a98ef0ed41ca81bf23c60d3c94444c18df20f7c1f283e30ade1aa42604c73a99e30ae2a8934e984713cc2db476f8c8e1dba5f4c77b2b9d2ca62c989049583191c4f148fb87be0f94354856f255234da3e7d48510d913ce296852f09e624742c88915032e0f941f18d35126513ce29684f30b26164447d44f38f9e145448e83e507c20554279492b87464b4225fc4bf0a6a130a389c7131b61247e130821c921f181c0e6487f84920dbc15e8267242a012c0144343868621fa476ca152d9e30f2471c3190636545246ec3e307ca1cca463c57f2a9e1fbc09488312af64efa453c523293a2ca441885390f5e11aa44fc3ad111f032490a426f8dde4f940524203840609ba446c06b265a4ca467c4883809259740a348738b2e21c632881c888a300fc22848698336238c2b04839844208b486f481389d21394804480f849e0292400c029028a052c05e96868ff70eb40da429386ee0a4a3d4c0f905191e8e804901109ca40323d0c22f03c9)))) (q (q (ReplayFast.packedGroup 6 0x2c2ce870f133e0ad62028dec847f0154b4784cf075207a439841e78c8612742df400b981630045c484e303ce149c222858b17fe16843f087e30f621d1c414823f032a5b8c6d595ab0352069c59f8899015a02ac09586f90e0a4e1438186430c9a1a8c15a87c1001619640738e9e847f28343ec89e083cf11142c58bff09c6095447c87e30fce1d1c414876d1bfa283c46d8c210a4e12b40ca86f913c61fbc69991f3270a190c32686a3015a02ac09582b515d21d743e0800b06a218b404381e703fa08fa5dbc12f176d36e62d781c890f3133c08945818b02166443c80c319a510162cc8481080a030c05b8b290b5e071a202c599090236e45e185af165210126dcc3ab027a06ba663cb6f0c8e2dc2661c0ff12e110168f483791b72334a0e7c4050bfd03fe02a80ff039e52c265acead12d923ce1248e8c839f015407f8249074a3cac91c80d304ce073c9da946d172a3c320e7c05501fe103479589232472034c33783bd049209c41e381cf11e65804685933f2c1e4b8cae08cc3198e35246aa868500ae210c30892ba91e703fc79581db1969073e1d2824904ce248c91c83bd25de17ac34288f3250a4ed41ac933f05ce35946b08c7f1aaa341c01781ce9e57015407f8f2b2a4223d47984f2b80aa03fc64783bd04920e947959601043a099a795c05501fe0d649da4c8f991e5c82748c98912b603a44d648a79d2219b207fc055114e03fca368527137615a479540ff81fe229e4538f3192b63cb64dd88f113213cae4ad9729132d229e02a88a70b321cec65ac9bb1322592c4a348a780aa229c795946d1a6a32d44ad4f2b914e03fe02a83a5033a16641df865d2a4207241e8892301fe4cfa720ce4110853b3669091be9c0f381c88d82211d99381e11b8e069e4741641108e849e2b427c11190569c433884711808e996b32d44cb4f0da3b657ac49f8149131e3eba781c23b044244da77fc23b045a441a77cc24912461cf2760cee3204605d47e74eb987fe10ea383c6cf0da21c1a75ace3d0c6d3abe5798afb1d3f162ca544e91849a099a746c20710fe21bc1c54e478bd60c347234e4f98a22fb42938e4b8ad25ca2723c3bd04920e94491838a9c8b1ab454d4e43843a0992720d67f25351c1e18887069c7f05ec80f4e3d8836185c2874e398a8a4c92039c073011d38de756889d087d38d61bf812717b138ce21f84390bea4a8a718ce830442415a717ca8d2e522f9a716c3bf2a4238ae1ac83d09c5317149144e278d56205a712c33f06922b22711c04700861362710c07100ea52ba70fc6cf04610afe25282be9c3b08542854e1b82c2040a15fc6cf057d03fe1bf80fe9c2f58f41354e11a156088c82c485b808e5c020b9c1731cb639f40c28e84844b41ac741822520ad12de42d90b1096e41fa706ce0b235619e48d94e0b8cea19fc8d64761833e1d82704cfc51db205d480f4e07843e3ae2702c5690ace2e3a383d55504610b4616887069c031d0cad8405580aa267a6e8c0e91ba137f66098a0f1b2230826fbc46b248e3642012c02523b12e3621b8047087d01566fb8055171a35e46bb91f71bf92686319868a869b0ea48fe411b8a8e494202ac055103e268428a811b069924f614d8988869b5bfc2d187ed12da1e541a696af053655341c9893c8237149c02a95212e26046a6fec35b2d4241e2359c1eb0c6a1aca08dc81f128e26b44cb83930b16046a6fdc3b114f137e61d98b989bef37dc4c8892f135937de02a89469beb15a45194777abd61ddcaf94df18ad215ac5064def8ad628ca6f6d5211bd30d5c5d890789bcb0e541c98a329bc726c44a389912caa26ea6e1c19f2bad26366e180c1005124fe49f8943025a26326f0c43f087217d42054ddf876a59126edc9ab090e26926ebc98f20e937561d681b29ba31634b544dcf97620d5c8354dbb8c762eee050844c97630d3c4abc33f12ad2b560b4816100512b2e52f8d3714c5255e1a48bb092a34c145dd86a9176d1cc65ec826a85bb0cfc56a405580aa14ac4d0405580aa476cb5f8dcf2b2a149cb7f85a30fc620a44cf89bb1a6e26c202ac73100f60eb430185270b3a1c3c85a88a70e62476cb5f80e30a4e254403d84811ae601541e18dce80ab1cc4215842305ba07a409e805485bb476cb5f80e30a4e2544240873100f60eb45ec82dd036e152c92c8dce85bb476cb5f80e30a4e2544240873100f62f641d6819b05ba09924a8d6ff0b461f8c41489512a26267a4a8c95712a234dc4ac47318e6226862ce870f004d1cc62ce870f0a561cc435c8dda8e63038c28a91db0a5626846ea8acb017a167438783ad09c61cc40d98dd10a8e1514ae54acb82a236ec6eb47318ed2196c84d8ff500de01e4747906525a605ec3d590790e620b9c565904e914f26c44c88133114d376e4c790cc914f26ec4d888a7132137568ed852b1342145407187fb0a8e15146ea8dd10d7e144c0a88dd7aa22256a6ead5211b9d374e15b832e9ba3267c4dd89b10d520d3ca764dc39b8600a26e7c99f137626c466489969a6b15a42b289ae887b3764b14843c86c70d8c69a4dcb8d5212f216ec0ed05b936ee05e8dba9b930e545ee490f878a243a6e3c33706822ed26dacdb51791371609988a69b872f646c24dbb819e16ba6dcc549014936de252869e9ae702f46b94db597da310c43e8c508a7716641e291e90392) (ReplayFast.packedGroup 6 0x29865308511187929862888b910016144450983bf0b32072432e815f1652023408b80c5169d284e2888a8d0ad214441dc8a13184d14465308da70a2129860058a610a22121c2938c510ace0f74a7288310f5e168c2c3858d152e0efc32e80f1039216bc04681170186286a530c511090e298407f897494c32984288848717312986288800b090e3144530848716b12986243856717fe298406481130a4e038cb528a9697ff0efc2cc865d2b260724078815f0b5e2dee2678b1b811a045a530c52714bb121c54b84870ace16342d187e30fee286a288c511149329244dd94e510621ebcb954a4981fe25f23f4c9bb29ca25f23d0caaf29ca295a288c00b1bf21fa45bd8b1b074e1e842ce870b0a211e865308a6314ba11843d08a5f2d32292258dc7e9001616746fc80d90a4e30943f485670b4e1f848f1859d0e1642d42958b1b020e2ffc8644df98a4e2dec3f4800b0b4e1f8c2ce870b1bf61444b2783a30b8d30965bd87e9001654841dd859d0e16494c2938dfa97fb2ebca728b2096f7149c0058e8d0a4e1fa45bd800a965f5ca45974b7b8b1a159c2d287e123c64a2c0dc859d0e16393c1dd925318491fa600587e90a4e381474f8a65077e166432e80f1039216bc0468bfd158d1fa6293800b1c0a159c2d387e310523a7c3f4909d0a562dec2028aaf14f22a74a72833f0d52295c83590a501920bacba44b7b874e38b471847e98016381474f85a70fc620a43f483a316f646a4288852b155e271ca468a9c96f7169c3f087b10fc62dec32e80e329fa37e471d86551d5d2dee4148aaf138e52345bd8a9c8fd338143f44e9f8b4e1f8c41485672a4251b47184e058a4e3814746c58d037238962b385a50fc620a45d78c230f2e3442702c5270ace38942c685a50fc2478c94587e3105251b47024e4384ee4192718ce31155d38ee6fc86851e291fa62d387e31052159c2e383a51c5a1fa4718c79714dd38962d387e123c64a2c7274e1dae522fe2705d729140138165e4950118a1171e41487470b8e28cca7289e88b8f36ac2e38b2c9bfb20a45d789f329ca54045908d4d16e930962b38c249bf7169c3f18829138e2abc5608aac8c7f18fc2264df9a14637b613b90568fd329b43f489c49bb7191c3258a549b9f271c3f48a6e9b9328046d58b329b6b38742844d11a8da2dd2661ca1b2516271a654c52318bd30b652b8dab138d309654b8a1b2e521fa45f683d3179118fe31f838a96f714ac84e4b1b96362dec9458aac98472df4b948a6497ff195c54b972917d92dee530972916f52ff6a7e8e30946f30f451b8a8c91f3159c47c4beb8d02382a46ac39911a924761a88e248f43162c48e45e58bca1e82495c3bb125521ce1e18872956314645584bc5876a37ea5c7c0ff136517b6037974e87f317b41fc4b8ba76a09241de9721074a390a5a6ce112d7526161da8984950b248c99f4857867e215a38cc3a90e3118a60cd862894b70ecc1da8a6492ab0e440eb46438766262215ac3b117ed002e4aa82b50c86002c5c58a85184a0ecc51bc58d13c315a44f0400b92aa0ad4321800b0b16296c1da8a371c0a27845c74a37876a162c94591e30f1a1f84b22829708d628dc688839513de376c5e2849d169928de51b89e11859296e52d96a315160ecc4f04b978a4e0d3c1da8a678ad22e5a509c64d172127060748d8692ab190c15a800b090e159c4e080ff2dfe2554b4e83b50fcd27060058643056a121c4e08a13072a3142509c3b50b1a284a4e0c4870ace297454a83b3052e0e541a78a511c760f2c905845d0f1e2a3cb83882913825404064932f14cd2e5e1ca81d696372a4c5f58c410a465ca2509c5670fcd1c761c887e68d23163438e42b599861a44321859d0e1e0ad461389ef2d8626042c587e693df0e541c98a1293c30e543f349dd87261f9a4c0c3b3172122662b587e78a4e308a3e0c56b0e3b0e4c0eb46918016121c321869101fe260414b89748d231674348870f05691a4600584870c8637e450d8393090e0d3c1e58c510fee1e3a326c0e91951190e600800b090e302a11fc23f17fa121c603423f891612345fd400b847e190c0058a651c0a16342d287ed0f2a2ebc462834b158d190e11f8b88815b1fbc34880ab9a66278c05680ab0c86193438e476d8b162a5a11fc23f0ace059a11fc23f00161db414d8afa8edb162c2d287e123c64a2c2dfc29b148d08fe5ff823e893b0324997423f847e002ca8785a50fc2478c9458c0a847f002c54141d584960934226410387520d6c6a640559b562d02005c00b00aa040c5c841678ad230f2081c29b15e50156005810300aa059c5cc858b175e354c590416782ce26b420295211b9d059e1d9969b080a54840b341d38722559202ac00b02060154b4c95212e2654842028db502cf159c2c588f91b8e1fb43ca96451b920f2a081c10302ce1f042b3858b11f21f8c41481d313e253944ee41d38ace162c47c87e30e8e16fa0b3d26507661d72081c7e7020637e43b68b96820727cc2b3858b11f21fb43ca87e310521d1c3f0844500aa095427181950726475cb6e95ad1c0604a409580ab175e1be4b3a955f10121dec3218693093a074c0ea836b2e262dd40b39595020603d411f47e787661f643b68a328fb30e4c3ae47c196362e5c1ee89ee8edb0e543aec527069e5c92398c3311a9916fe6d58b208017)) (q (ReplayFast.packedGroup 6 0x1b5c2078c2287c7159ca368e3105b728dc5fe406dad3201b4298816f1fd607f60ac815514f102a6b818567015207ee3fe87e310522d94056d4e518d102a6b4c80e700db0324ba496991c090156036800b00aa283c05481031452147472740a98ace28a44e3851d0b4e2254519405580da159c00580a9033a0f1407c80ad2a3e149c2d187e30e8e380c02a8bbd0492498472b83a903cf4fb42fd40ad815201b42b3800b020607f4529851b090e1f8c2e3874728da1b5c05641039a3602542a980f9078a06742f592611a2a01f4330934c815301b42b3800b2e0602a429385a30fc61d1c29f80548153002cb8181031a0214743f187471b5620a42b381e70f4227945b880a9165d079e1d2921f0b422aba081c00b2e06159c2938d9d195a0f8a073cd9507c501b600581030dae01b451482db140101b6005810300d902b616d8dc880db1b5c0f385670a361f8c41487470fda162429381950dae00143648b7d0d8a23245fc8bed0df247cc2228adb02564e1405684eb09de07ec073808700d9079e29381950ace246c5f98c690df20e84a68800518921b1c361858b088a121c47c93852e4e1f8c3538747105247cc382812b03cd103e51b82db14f10f8e5f997291545040e005810307c6159c0fe851b0fc61d1c02a946d13c907f663483dd16c9040e005810303fa0f8e5148a0f1466225452e41fd878606742b381950a4e169460b951f11b630845c4851b112a1be41d083e30fc62ef43a388292d1e0adc1d48d4d1a6647cc382870301da07a41c582e70256115c3518ae904964e1432884991c6a302c02b80ab0d8a103c31681fd0cb2184a2d2d46d0b4a38962c48cc48b4b149c2b38d9d0b462f743f187472d1e34ccb1480a70405040e2b3800b020628a44f98a37138d040e00597030ace16945578527150636742d183a514de040c3f145a580165c0c2b385a50a4e168c3f187f718d22ebc51bc3b91a45169600597030ace16943f091e30a4e28dc60b9693171128de2b397030b4a1f8c3a38e03074a38941dc8d2317a231a4081c3531a99002e7b8800b0bae040a348c527076a0d3c2b5869082071cec0818c01151a0ed451b4f718206269a39dc103134e002c2eb81030e7529263258c1c8207040c6d48103149138be2c58c0a8207040c2cc80950015368619b8da09557162c47c8d530fda0ec419b92fe94a72d6450d83dd18a11fa6529864f1555040e08187e91c5d3d3e1e092d09aa72fe46a98b328fd3040c3f1882901fe1fa2717d6ff0ff9268633089a0848f064404281108207040c1238e2f2e55040e3f18829048e040c005889f0f413a3609f81391bd303cc07b80289ab303b44794247848e040c00583b50b1a159c44f83e78fce27841c88b70848f040c123858d07ce1ff45a087e310522ffea728c2087cf002c2b3859d075a092406483e717fe1c3c0d785271bd20b9cb9495cd20f114fe3a38a0f1842380c90f83a91779069e1ad853e82073d3c1238103034e167438790791ee21d3c41987a0834f040c0d38e8c82073d3c0d3859d048e040c387853f8a7e41e2081c1a7048e16342ce870f1bd235643f087e323c64a34500810317f13d3e0d3824706b53a362c68b2f0ff9069e0058247034e3d3c7464f71869e5b22746c59d101a1c3c6bb90791d1a3d968fb872c9e9f1674406870f1d1a35dc8fb835c80ab015450741a78016091c5ff8f4f0b3a1c3c83c85270b1a159c2d187e10fc6478c3a38e4f2dc6069c6d5817723aa2d027a7c00b048e2ffc19885270ace16342d187ed0f2a1f8c3a38e4f2dc636acaa68b4097ff16743878d771af247dc447c35d20f21cb61a8872c848f002c123888f1d1a14461248510976b0e9cb9792ed0ddd223e123800b0ace16343fe87e10fc6478c414928d111e2fe43cb94e5176a2ffc599488f874e159ca36888f2d163ccc58b8bdd16e2149c0ef90430a56318435c86ad20953ccea72879716592ffe0648b8a965f1f843f191e30e8e4a346e445a18b1a159c5978bff0b413cc615189da9c3b149c70e4d598b1a1ff2123cd59048e28ca6acc247155e002c123858d0ace1ff4597c7e30e8e380c3f091e3251a2fe447a8bdc8ffb159c3fe43e38742159c1f149e59c0636ac59647758fc21f8c8f18747251a1a4e7018bb48b4f382c47a89fa855b029c5c5424780161674123870b296252241d190c50c8e193c591964b13c9091e00585a70a4e393c293866f0df2002c1e3856704e2138c0ca83dd07425344b258b2d28da2cbc2c58445090e23e49c297270fc61a4c3a381a70256091c3ba82ac965f2cbc52845a7877a09249da83a50a4e169c3f18829243e286ca80848713f635645424a5da8da27ea2d3ca5d0b4d3caea938f0d8226045402080de9d5f51dc3cb47b38a4e1eca6e1cdc3005111865578aad074e5a642308a9c9d3f1c2cb274e2d874e38b2746ca570a4e2abc3d98a969c9f28cc50d87b313d138ee1e7838a9c5b10147164e2f890e2a5a702d46d1b2e14441258109022537ee3278c709bf3162c5ac4da782a60cfc3aa4c25890e2fb25ffc48718a129863a383ea8a230e9c064826a8017144400589a6942715ac50a473b82ce149c546858d1c5e168c3f18c3d10525404a368bc68017144461e851117222984005851114261664613858b073e15a429385a312661f8c617874710521cec38289691429) (q (ReplayFast.packedGroup 6 0x7ee06c85670b1214742d187e123c65bf40fd889f06c6256a0fdc0d90ace162428e85a30fc2478cb7e87ed0f2a07ec4c886432c8907ee0fd964507665a645d78343174507ee06483ad14de1fec0d7854503f503664d98b0b0536227c5d340ab80aa159c00580ab01b20d9c5148a0113d2162428e8337076225521b3c39306ce34043f187ed0e8e1e54ab28dc886cf34ec5f98da116c903660058055015603644f482a113b5036602a800b015603642b385890a3a168c3f187471b5625f402a83930ace162428e85a30fc61d1c0d480a723ae04a46d583c713ca06543f091e32dfa30b441487b10b3a2dc437c87f710ce1c143508457270a0d9c590870f102a370407c82b707860be417b83710daa0a2432a8a5306360c6423f84eb09da40da1b3c589091903665148b65198a36ac3a387e30ff902ae2b380ab06ce11542c4851d0b461f843f691e30f061e54b7e849901b2251c4e389f3140209241e280f9066e0ec40ac82892c5e07dc91740d98726168c3f183a901b20ec4b89921f17f103662d187ed0f2a1f8c1e5834b066e03645fc44998b1214742d187e10f060ecc246836107260c1c500448d87661f9a22aca291a762fcc6348337072658bc3c787f70eb90d9e6e383670b1214742d187e30e8e11541d88693140111562d187ed0f2a59140eb839313f50d9e69d8454815712342cf85670b1214742d187e123c65bf436382b70156271c2d289f28157159c2c4851d0b461f848f196fd0d8e0adc1e3859d0156291c563880d122502ae1c985670b1214742d187e30e8e06a405387e123c65bf436382b707521dd4055812b8752092441f891281570ea42b385890a3a168c3f187e123c65bf436387ed0f2a0d2c3ba83930e8e06a4053972107960d9c1d791d7025604a40ca87e50e4220a45d788b11bfa219c382968f0d46115c0f4821d270a092c24c86511c6a015c05586c50c5a5a7a3bacaaf243e2992363c3b3053627744ed46c393c228ca2cfc2b714521a44551859f174e169649189128b3f167c2438c488b3f0ecc3ec448d878e11862ce870f111d11565e888a5145103661ca81d706625be44e5405580aa03644cf43898ec2052a1b1c24907860eb40cd921504ce248c05e88f307160a2407e887e85b707241e1899281b3015400580d91366159c4dd82db1322495c4d88da908a90b6e28e85890f2e20c43d78da90b3d0ab63648ada842b26cc424899681b3159c0058947136634043f187471b5625f44a38d010fc61d1c70189910fc21e0c1d289471376487c6a6898906620d4c4b685a5132d01560058055042a0364a8f8c17183e14746058567091a167c3f18445055a2d04a508c20855b20a4b4c8c21182643e424d836281b30ab42ce80d8855b002c2ce8d632e06159c15686c3091a0e2428e859f0fc620a46118a3708c20b6a1c4caa307122fca361cbf718ce2ab428e9728855b167415642db8ace0b6c3d046a7877e03246f397490a8a564c93d81c887c703e41f142ad8776357a10ac055055a1ecc10a8a0f183e340436387e2842b002c35382150b43212450042158d4e159c2c4851d0b461f943a187e30e8e002c10a80f91a361dd40a8893126e6279406f9601021a0cc461a42158ace162428e85a30fc21e0c3f187470b42065408388c9042a1b0a464c84916f90856222848d0ace16242d187e10f620852361c84917d916861df8bf7146205647018dab17b62dbc1d1877507a22c545d683310b411a9e2b385890a3a168c3f187470fc21ec40ce86a70d86232404a8d1b0aa6345479889e89193286c1df89f3020e0a6432b89e913460e9407183d111760c6488046c38ace162428e85a30fc620a43a381951c062b0446482710d85232624685670b12168c3f087b11a22041c4648445042b195c6b589a308fe4e1407184eb2202001410a905e919351b45e447b3855a01542b3800b18ce305c51483bf1892162c47c89190fc62d943a383a51c060f445e883530eea2c2c14e8ba68eeb0efc32cc2490b4d0ab602a856700165c0c32c851d0b460ab43f18a0f183e1b1e4148ac118410ab6b8186c7055a212453c42ad8ace14742d187e30e8e348c51b8e0b165e1dd41af8c23055a06a2363d7030a3a1b1c556848d28da373a363c5670a3a168c3f188290e8e348c51b835f0d4e43e451986c38ace380c5ee88f5175d1a9e5188e0328da2f6a32cd7030ace319c60b8a29154636bc3f087e323c61d1c9468e0317e651b45e841c7838e33bc08643e3878647a40e2854507c5184e47293c68b8f2f245588c428b4f03e4af38d1a8b4b05642d0c6c911990f8e474890902ba1bbc40e810d008606c20fdc3c307c647a2036c08b022101562b3800b00aa01b40fd951f0a4e168c3f18829113e16820fdc1fb01f2025468d8545278e48f408e86ef081f01c408a41fb877a514c19885110ace5c0c0fd851d0b461f843f187e523c620a43a187a102aa383c0c780e3010a04520fdd7030a2207ea036c0550ace002c2ce806d2a3e149c2d187e31052103c2d0cbff1681103eb4c870f190901b602a8567001601b4207853f0b1214742d187e310522ff42d086d7000a1b246128d528b43159ca368f33162e0a545b8453f96ca31243d98c68881f0efc0648de72e921514adb83e3839203c400a80a98086045a036c5670b3a5c0c054851d0b461f8c414806d07c6) (ReplayFast.packedGroup 6 0x16743878baf174e146c3f18747105206a429e825b164227bc5d682a7158d074e53883a9175e149ca688ba31422294c3f182b72b2a26ac0e981e9165129c65908baf0a4e15ac50889758fc61d1c414897494a72844b8983930fda1e541e58a13866e2df2508c56b0b46162c5cc4899913225524fbcb650d922cca4eecc310d922f9a4c0c0c7022d1f9e2b287e69133059c44c89dd1302476c1d989e513c20a7c5174899872615ac1d9834f19d21f9c1e585890b161e3c3a391d70252310caf9889893030a5c4c049dd878e167438789dd02ce27be1d4824d8d12527c346824d266527760b382a913b92266662889893bb27744f283b30d8527962c58a1a93bb499444c82971bf122661d98898939703d459486a51ab926ae0ae93d49347314432b8c70911f0ea4a4f888f06f2092c3624981853e2dba4aac955131125d64b4853c92ab26444aa897501fe26cc2c483b313c20a6c4b5497593020ecc14b89751317162c4f04981ad3a0ecc4d5858b0fce495c69a495593760ecc4b78b8f0b120e5440f87e6929f35343f1491b994a4c2248cc0cb0225244e1d3968a8b03218c2c04871878621c23a5c56f0e9524261b793ca91f342b474481831f5523ce03b927d19c523967d38f9302fa396a470c07f02d923760078b4291b702340458028919303341349629282522d608e92cc9163092c449c1170226022c084488f818a4d22408c81106491f4663682a7162113d61c988fe8973126c3e884f487630ec425c486785420a5c56144078d4a101a41fc3c311d220fc0e248579b7a11c2086d30d27ee0432424c353056e5b5c31b87790c2e173a41fc15d0d4a044a0b1c16302ba1a9240ac6ad026a58c491b94f88ba3054c19f85d09013147c6c947fd876232ea3fbc25124591f6636b8cdb17e9101e238846d080e112c01445d9869e17623d9c38b04fa0cba3d0d369065d1e46108832e8f0b1b2419e815b09ea1e14466478ba90252dc4494775825252423aec49b1b951d2e24d8be88e93165c35e471d8b1e541a382c78b0dfd1b1e1a394e88d8b16646dc46a38e12593a349c573297d196e2bc84da8cb30dc412794048cab0eac7a481370dde06d20e3c405038d18b62ba864b015e36ac3a588608b7f0adc17c45a586ba3d3c1ad4193832611022cfc8e125dd159e6b9874c891b12347014309861214d4b94453f82b20554539453d8ad259d2276c3912a650edeb76960d02d908a611489f702662842114c12d025e2efa0b3c05502ce08a2184c3b70d92053a114c22900aa002c1848c31187a146c3f18829112a34dc5e39257185d0c2602a8c01187a002c02a8c310a361f943908309178e08a492b8c2f0d52215ca368be68613002c02a8895186108a602a8a13001601541148a1513de1a4461885890a361f8c3f6874710521e54b6e8e03187a2a345e396752aca2f9c15b80a70fce260412d812b169d08a602a8a1300aa13b429e8c01142a146c3f287210e861f8c41487470fc21e0c28e8c3d23e61fbc09486a105ea2f9c0ac86c9067e063c18486f504522bca29ec51b0fc61d1c50a8e03178d13b60058055186113ae1e18bf689770124b87445388b6114c25d42918e8a0a443a4448d825a575223fc65b036d115e0ac815514e11156474890901e2180c46e84ff06de030c377865129710f8619382bd02d90a463e4819505210d9e1278f0c86c31abcb3841c7875a03241b381c686870eccb22426f86a643ea0fdc15902aa253a0ebc59d1ae9074e41487472885039e1a4898a81b3093c7a740ab94b6591202ac0ab00aa159c00580d901ce09bc0fd85890a3a168c3f087e50fda478c3a187952dfa075c1a1836112fa074c4cb4361878a147407c81c523d205442a28f4902520d3c0c5434394ae074c53c41d7ae260d0c19b81d686872ccc14b8b7c83af162428e81d7060f0e441ca8b7083f726cc5f98b65066e0e441838cc503f509be2b38dc7262609bc4d989970b1214741f0426f84de4c4c6e38567060e162428e81d707622fb42438aaa860f34ec5f983cb0f1a1e4c8f187af1b122a8c04a8c490b0e23e2137d3131b8e159cb89826f0b1214740eb426fae262fcc5b28bd1174e0acc1c881fb116a090c29e40e78ace0d0c13780e7060e0324a0a40e78686039c183c9b3132e162428e83370b46075c3f083610f060c1a073c3ad0192039c6918363038f56446f381af0a8a04dc59481c681cf032499783ad17e6315c07383370a4631a4ac881af101204a409b87911c022f0a137c3431b8e09ba1a1c3af07625c4c5e28659132d09be2b3826f0b1214740eb8395071e2f72137c9b317a25a64634834318ad036605580550ace002c06c845508ae12342c4851d0b461f848f196fd08fe09bc24cca570542291a246c9b316ca3314246826f81f202544748d1b0a8a15440ae826f0ced12361c885670a861f9a22bc0d90ace115c2c4851d0b461f8c4148bfd052e0a6c55f44578ace2d9467e8cc50e3911560058055015603642b384550b1214742d187e10fc61fb48f188290f2a5bf422b847f92fa0a844b6445788ae0f8c3d0445797fa0ecc14b96451659115606c853e83f70e442b38cfd0fcd03662b380d90b1214742d187e123c65bf40fd845512b625b414d82a7131233cc4dc445586ce227c1b1436781920eb4ac887fb035e23a42a5813717b249621b1c5bf14c9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2efc4d948d3a47e26ca458c59d1b2521765b889e91bee2d7a123c9451286350c49d423f80aa009411f800b048e48fc29387318772163439885691b0e168cb9480e90fc621745f647319bde0ee43988d8687d7163451085a30fc61d1cb948bef16620fac4ff485d87460adc1a98d9914351cc60748c508cdb1f8c3a38c4314360fac5ac42478016091c4dd95f30eee05044a34247916201541dc818f0a4e091a243ca970cae2ab211fc025031e08fc005923f090d1486b8b89c6890f149c0058735155e14842438a568a431db42d187e310525c440e9c6a10eda0e7c49981d3001508fe0c7895a83a757ac54e4025804a059a030d2551b690096012823f00aa19b44d9885d00c221741dc858d03a60e5429089050a2a4a2c2798a168a4303941dc858d1b0e299c14b80e906622d4c3988a1683a70a5c5388b6280c303941dc858d0a420e540e9891500c1074e072852112ea0a6c0e989d28a430ee462a8c470a42270242ec3b90b1a167442e8d9311a6361c2d180e90fc620a461f8d37188d234e2b4856518a922c62b4824d8aca3182012c66d047e009402a859d0e1e093445888d2849b0ea41268b8e91a725bc46948b18b3a1c3c1d59257116209344a749758b1a2884a8985a3052e03a43f18b5728362d424b7c5690ad60a5c4f3494f929e234e29388d2929f15a42b2829716b9234e14b951301d22d62458c0ff12dd20f604c80288cdb08fc02a876700aa495c2938df1077219b23b3d6d30772149c336cd8701d2302a11fc055031e2a8c336823e8e6b15a42b589c48cdb2a0c3368a7107660a5c52a898b14a119b607f96ac847f2a0c11f848787522e3ca4f80cd11610ce633686150d1908fe2938035076608fc54d898b151d08fe1d9823f0b46162c63d8a94847f1f8c4148d37052e2952119c39f2a1e24ca072c569197d00d62b485651535009601a8c6700aa1d9c41e894f006a0092030c521187d009614f8c15141215ac0128c04806b01544a78767107a00d414f806101ca313c1c9856b0772163494580e90ea6478cb558747090e475c0948339195257cc61c40e58772163451783950672478c9458a1880c328c42b59513052e03a462681d316a900d602a83b90b1a00d460e8a0b0ad20e844998c0f0eee08fc6e88c06806b163402a803500c215ac0128c09074214844db8c030eee2fea030ca0d0e6a281201ac055077216344ba89ed0ad608cc6c385a300c203943f188291812234c3e1803493db28144bad28b091654624a7c18f00aa2a0c14f8aac907b0aa40b347c193c231923b3c9b301fe1d9a398c3a9129e20f20e9c3a9076a16342b485a30f821cc43f1405596ea063c02a852702ce262491f83a313e615ac532858d2e52168c3f181d316f90c260aa85270611091e7488d8680ab063c4c4816700aa091c4f88a64908b149c2b489751079091e1d580cb108a2174094852713da0ed42c6834f13c22e842b28ccd2a261f940718743048d27b65318a5f159615a41ca84bf8d5220b449987c929b1015652c80550a4e2e1c42087e30f8e20a425f89ed291a26bc5c044bf970e0eac422885d02522e0458c86a9097e504a4f8c58d076a1a444f089f0963329642c68b81170e2c644994ab184c211c2529c70b0821074e15b83531b322eba02ac05516fd063e0c78a5303a62dd40b3946d03d20efc5584a53831e26220e9c18f03a62e22431c5cd2c59063e0c7886314a627ec5e8858917ba059c6808df70fc626bc5e74a5397d22f0c1df859914a6002a431cbe9177e2f0a087c45510c604e40e29579021d2ff602886c497d3063c4c84bc3831e074c5de4b43a3b6059a4bbc02327ee3ab219ec62f0679233631a94ea8f0f155c4bb433d8d920cf446687870de929ce19e94c092ef15fc1fd84de911f24ec4bb94d112f507e63648996831f074c0c78a7317862d0c0b38527077e276c1d1859d146651b41e88a01193607e45f48a712e5a223c51182e90a621aa48984be9852a27a25f3cac3269d2f0e5a18bbfa47e059a5a1c1670552283a539c18f03a629ca597c65718152c8692b81d695b715a42b29257182129ce539899e8e77298439d4a7382ce29cc8ed894694e7059c1d18a7314c2251a539c1671366147453989470b064f1c094897d137634d44d8839f0eba4a9ca474a73a4ae251a530c583278e201c0da418f94e629840e9818e8eeb15fc9a783fb2a62155c3ba84de95871574ae34ab18b32294e32e81c92b2603c40af89ef8d4a0f5646d8116831f063c0b3858b0ad630842938df70b4627bc609418f877e0e8c0b3858b0ad616741ea946d07ae0f4464d833114a6149c2d187e50e862ac456185990392564c0a8815f031e1a9465e4ac38b3a14c482c8e1104ee1a148574ab1962e53445824a53877e51b40b3857f14a616640e4959302be101a529c1670ad61b5c0028ab114a631a2558c1671a021f8c4d78aab8d922fe21eac3a3077e1c2c08383d521920d4c32b8c9b162a3ba45fb4a7382ce29846288afb29a2310c14a8b5914e30334a984a61935a059c4dd858b1bee26c42b58a538a4e28462d189ef8fc626be3a389559a66029ca98489998a226cc3bb94d1188514f64d996d11b021f8c53089ae83a714f40e98b748a7b074c5e4858b076627845ee41d392aa22640e9816683d31b5c0028b7d0d922e9a0e9c2a913e6074c1c9856b078e) (ReplayFast.packedGroup 6 0x11a60058569137e543c50841d38a4e51b42348569095a16342d187e31052074c26f81412be6234c691835f0e061a843c3934e89bf15a4b94858d17e2350c59944ad83a648fc005895a87d72a74ae48a5683a7149c0e942738ea2211a0e9d46d08d2074c139858d0ad2168c3f187472e52255450042738b1a15a42d187e310520e8c13982b706a6366442e95c9144509ce2c685692e5209cc6fb8bf084e716342b485a30fc620a4b9489fd0d520faa0e9c52708d212842b4800b03a65c0c13985a283a711a42b4800b0eda168c3f18829001611a44e38a5703a61fba250c00b0a4111a62348481a47e26ea234d46d08a228cc2b58e1c88a3002c55740a5849e03cc22580bb0149103646d8115022e03dc35243eb94420facb94971113bd0fce2d4866287634accafc432382de2432184c8bf15d50bce15b8f4f01da0bca164c64710c10ad6b1587e2848f49c49c4423f8a8e53120e2c1c503924bf4a654205a996013471c41ff846e08ec83741e79dfe322a0ebcf032b350396047967f2add009e620812f1431002e072800b09c60b14012802703ae059c0f389ab07f615fc1e281650d62128497284df028624b4303865106461e220f3c4e30dae4b940b241e39f66060474741cd878a06741248e570752079c3ef416591f6360a013c1670b3a009ca36870e804f167438780e5058a009401383c507460f44198816501f2495c68581cd25fa54c20e6c0270016138c1fd82c5004a0f144988e390391059600584e324ae0b1401280e51a1616241e291e9038a153c2a8815102ca04540428cef104214540e68d811bea168a0e6d5970fc906a6117909e82cb138c9b9893124ae035c94740278016138c1628025004e03f431c80f90a4e039468585891442168c3f187471052091c0b289e312d2223a013c00b09c6149c2ce853101ca0b140128d0b0b120f140e681a91442168c33681c5022a3d6c013847908ee01c485793df211d073616280252bf6545c2c1800b09c6149c2ce853101ca19bc1e28271038a19dc328805700fa01c436b90591e4600143078aef0e1d06a6162802501ca342c0058589078a47a42a285510a4e28842d187e30e8e091c15a80a708d9059629e897a81cb0394206800b09c62c82072c0e5081a002c27182c5004a0f140ce81a901f603f40eb84ad02ca07247fa869927aa153c2a2908b0c0e050c7d984df039a05dc83c41cd9af20b1417285a505d209ec8279065042e11420b2c40d0016138c07282c5004a06a407c81d7095a03ec0b3844f07f6422c0e681e30ca2050c7d9816520f20b941708319219a413c832821719950596164904f008a05920f1c35b2d0224c483c8e8f002a06047d941cd833a35e407e83c519d612b407d80f904e2073417e92590ca209fc13d802b219241941f9860b0f3219a410281ff00d639044bc909a839b0d6cac58170835306a4206800b09c60b1401281d702ce30ac04a41a981ca103400584e3058a00941e2819d1af23d9c0eb81c5035247dc11f824f0ca2100c84581cd218a03740f18f0e847f0a24147926d06324fc4a3841cd87f60f1471c91e883530d6cb40907902cb3a3c11b929681cb103416281cd0049009e2ce85311b15002e0058027058a00944d980f9012a2efc2c380e518d228a445885a302261f3c3f1400b801608fc162802502ca03ec07e81a8847f0b1401280270bae03fc00583a30e76288411f858b048e149c2d187e30e8e0ad40538d5d0a750ad6699970d12f508fe2938a210cda168c44c89e4835314acaf9823f035107361d183c507ad06a609d802882cb19740134163843a410a0adc9b9054625f2013c167058a00940ad802701f216741548d0b02c603943878c490b1628a445896e30b461f8c3a381a9014e04440b28f8d2352120403a82b482cb54c4298416381f20f14ade959502ca057c352830902220734022804306b622acaf1402782ce16743888163004d0ad662483b124b5058e162802502b6146c2ce87110a6215fc1fd80951a3642a46248551056a058c23445358752033490a451b858a175c012448b84920ea48fd44819f1a465c23b91a8856b162c2458c15056a1f021d8c47908ee471c30f91968613093c6c2415b9366149c2ce82c5004a002c0ad870f216a14aca9080ff06120ec42c5885d128e21144cf43b197da302c6648c4286132fe46308a330762308211fc49f24bd056e1e284812a2e181cafd81cc829f056c8154035922e39ca012c025047e01540c781670a3a00d451b85690ad60c241dd814f0a6a28cc8bc851a8a6b15942b58563278e288a184c0350a6a495c51b856b0612280229aca370aca0c245f8451b856e0eec1d1819b17cd00d60b3803524ae1cd428d8aaf04e71f8c4d789c6806b059c28e80350a361f8c3e38aaf0b12148454e89330eba0e7c094944514ad08fe0128055031e08fc29a8a37053609ca29ac23f0766162414d89e1148908fe11f8a3715b637c211fc167150215a428d87e30e8e20a411f853514f645e44df83a10fde1a843ba45358b1237dc8ed89be847f15a428d87e310521d1c0b38a4d2e220e7c350823f24ae1dd44df423f873e16244998a7a829f04a41dc858909c628dc0aa85350eaa053c19886bf284e5bec940402580aa063c012823f120a24544588730922b03944e1816715425c0c6fb8a9911622842482c025047e)) (q (ReplayFast.packedGroup 6 0xe6602a8025138e175c2d08a28856b09cc02a82b51402392c51942b58ad60e6409682b4871f033491c427384e60e642b58343004a54bc0968747056a1f8c2d1858b1c4a221454b434384e6592c4dd427380aa28cc02a89e5194d01565a1800b00aa09cc59682a115a509ce1398bbf00aa1f1a139c0550016264202ac02502ce01543e0838f04e60d0c44a89b30ad2059c44095f28687059c01280550f8226ea02ac34302ce0ee42308055071d0ee61a1895a871f059c01283b90f820e3a1dcc343155e371454e438f936237144dd43438686059c44c800b1e590d0e2c6827306820e3caa687930f5e11ac0dc83b918c109ce1398343177e22544d987110ad2074c2938850877323c454e4343804a09cc4cf81670f8223c4541427393762efc610418f84920f0469485fb026b09241e0922b1ab2099a012c273026a00940c789f3125e2e62139c27308c20d0a139c167026a00945d383430b0209ca1a1c135131109ce09a8025031e2ebc6e28ba2826b00940c7813502ce0d0c13983b907ca1184b2587891452206c0af840687cb059c4a389290eee26ca1dcc025031e3714b258a2284e70d0c012818f026a37142b48273077211843ae8167141e1ddc60b43b9982633945114343804a063c09a816706861b8444a88d2868704d40b38025031e0d0c087875d133d0d0e012818f026a37140b389b1061620dc70a846106da5ce45fe8c56826b009409a83bf068615ac012818f0692149c6ce848d0b0e55a21a1ca33026a12040b34135804a063c09a83b906861e3c3a3952f14650ee6012818f141e38bc6ce4273903e09ca09ac13502ce00944dd810f8b02043a139c94719ca267a09ac025031e31442c58c2118c20ecc3f340ab962a195c57d405587ca2a8a012c05503a6009453780ab1b3a271a055c05503a602ac54e876710b902ae02a885d004a29bc2b2846b0fc61fb43a387951c0602ac4e38bbf1505015609a805502ce2ebc6e28ba304e627cc4478777174d09ce09a885d00aa16340b38bbf1712233c0558ba70f261ebc23583e5174504d6291856910ba00940b3846104e604d41dc877717a10ee61d085692a5e04b43a782b5106614544234135826a0ee465c928a84e7217423081670a4615a4012864d0ece27ec5148cc3073614ac13947679132059a326c0250a4615a447883b9877222ac5e745238ece15ac1dc858d004a19346ce8bc8826b310c5e4852302691d9e519885d02ce1d9c44cc0cb2a611d9e42e8bbf077200943b38899179e1594455c5231b0e03a45e443e581960f9244cc3b90b1a0e3c05583410f265a9c3d780e908d6310a42ec85d12b5223e02a892913e521760128f2c8fcf0e3c3f348498242052a1f2d28f089657cc29583fb07ca236c6d884fe88a31144514484580e205b2420d30d28d606c240dc3bf28ad203681c82211cf11f961b7970a8fc314745db47df8d922f8a3e7c22121a516262e093888a3b04b40998a0688c311843ef81670f9e1f9491f851d0b1215a42d187e123c6002c5de800b2dfa29ba3f2c4610a3a16243e785690b461f8c005816713f626bc6fb8bce8fbf059c230818f001603e43e0851d0b121f3c2b485a30fc61d1c08994f713f51f3e230800b17b91f1e0058bbc88c32254230410f86160db441b80cb021d1186494816708c248fc5194461858a11823e0c0f912311e2607a840f22011dd61ed90608edb1a0c85e475d876659148f895008a6b5cb429a8706898715bc26144078afe101a3aac3c127651d461d188488e7715bc3ae47358ade531a398c5712b491c461d3873a8e0f2324b4843618ade0d8228dc3b50a35122e062848a8dc30e9c530431780aa2dca012c2c5004902d61e08da481670c5c3834003816a000c05946c393e6195c50d46b1adb6410234cc6e12185064e0c98637088104d61cc8134890f121c53241358aca04d415a44938926096c6554493892643fa348c1150ed2045a15ac58d056a168a336c6ab18c1183e35586ad18c1182e3278a488b3b08bc1168eda8a7b192461e452185422b12261c6af293a4a9c261451b87722e2226fc9fb03be276a25fc6ab0e0512b631193888943175c5e84469868e5292228c6c9140110361638640840b1134a9e41c5839208140e2434d814a1032181c81b2e210ba62af8ac2849b331c5a7423380ee57c20e9c58d0ed903660d080d8834f03e408a40ff854a0a8c4b2400b82ce074c1d482c5004a0924005859d0466527c5c780ff069a48548ee8923049a1c3c6bb8f4f0646069a126ce5704920ef4b0088f52aa2087417482d70dae32242ad869f0bf508ce0e983a9058a0094124800b0b3a1c2ca588233049a2e3c07f880d064635dc7a7424d83a60b14012853502cd08ce2ce82c5004a002c0e981670e1652c41d4824904662e3c2c4880d1aee3d3c5418aaf178a2782119c2c5004a002c0e994b107520924066972104ca03b47a781a683a7059c29382330b1a09345cb8233049a21043f188290ad2074c228925716820c0c60944518466093442087e310521d1c0e985691682283c1f5c96913c50f9e50794d11825093611983eb08a2495c126858d076a0f9a228c3eb04660ed4348858d0d850fae0e98c208467002c0e9846927ea04a492b845104660e542b48a9d097e0faa119c00b149a08cc53d44698016074c22884a108d2271c52b876d1089) (q (ReplayFast.packedGroup 6 0x593c2d6857b0a960efc1d283d10e92373407a973d033a045c26780c50eae048c0af815d071654741ac82612e02524a1eac74907a9121609788bc87ab27e437c876f065a51fc1ea89ed0a7212142b78b9113e62df42228ac1032a5484413871d174d14e65d1833f158e27cc25ec62f193d0f5624283d50ede0cb4a3f812f13e51216a3f8ba287ab51fc5cc876f065a51fc4f9857b13f251fc337948d0d520f5441687c90e6200ec47b43d593f20e842b786e10a2a1dbc6e680e32e7a0544a4686a9104e20b441887b10e861f243918731097a56e40d585410a72029c241848507aa0cfc64f818d00be4f021eacdcd01e25cf4a3f845316ee05741ea476fa8fe278c50289e728fe1dbc50095212e2627c4b8989d113d528163b78a012a4251fc2028b7d175e21f45ba4a01a8fe2e9a4ffc3932e8527f61c98cfa8edf1dbc4f6d47f17311dbe4f68445091215b42c7849b13ce27e43238e130edd27e6a3f8bae93e30cdc42a89f293db51fc3378b910e1a34b24f3d47f1711278e2cb86bd17452746509885492eb26d486249738d5215bca764969a0ea58d4837494f85461f9a47ad34f0aa21af244ac6fd0ac114f643d8e6903023e4a01ac53d006a061c0c28e588a7b39b480681831f29093612688950c9614f244acdfb18751fa66ed8a4f0c922a2a353c7e9151117760aa815914ed0dce0cf8373033606741de85dd1bd203dc650802b000e0f44024804d0f8205b444a95c306a60c6435386cb0a9a54a244acd651a32344c34089c48f83341c63f81751a5517761b983bd07a20e140cf8373077a253c647972104ce034c2f6961f10de322403b807900f6177447a81eb2c3e119c3e089690d1a1c24421889492d327444218b148f8315542ad92a3085e17ec28586d72915119e2af854d08cd1776b9080d3070a0dcc133819f0336156c138963f2c5207cc0a286a711de17743658d651a1e347c3e08c78929f066c4a79233001a01e403796f703da35eca9f895c929f06840ce8353020206740cf95c306e601e40378c7f129e200c6b2942b12e5253e44a82211a9122560ce8895199e223a353cd7b0d4e003443748038e1252223c8c00710de1c7e1c2837304ce31d2353cd7b1bb2200c64e8223190d0bc61c180ed05e10cb638f832d00a90cce19982b30d5e525a196ce2d06590c5e4b4894f10fa0c5a329c3e50a46389c250432d8e3e0cb402a4613a0e23a240c08faa865b1e44309832d2201184e19695b70a8a184a196c6a701f203d4329871f0a6220241964791877e0e9c3c881af036a1514adb81c9015212ba3c8c8e907c60efc06186ef019202dc32889e3057a094c2e985cb0da61e42196cbb5077e48fc38f83a706861b5c8d3832d01861bbc05b89e304a649cc86185c30b964714205926b24b64624899919508b211d44ba432d835e06d493d832c93cb14c440489c119a9278e1df83a70336278cadb81c9024600541c5854b278d278e1df83a70a8a154c3b093c693ab17d4346403787520e2c6578037018a27524f0cbeb1c1a19ec34191ca93bf435c1108e9893ab0dbcac249d383465942005c00b14391f4600587d090cf002c43347d980161f6244bc00b112d2716005974a9387002c5e949c1801631624dfc00b2d2926de005966e936b002c5a449ab801659224cec00b2b4d262e005930292eb002c9f4496f80162c724b4c00b17511246005849092ab002c63544978016125a24ac00b0929253e0058b789287002c5d9493b80162f82499c00b181924be0058b9c925b002c62d49298016318a48bc00b154924560058c18921b002c593490580162f02478c00b1795234e0058bb8919f002c5ea48c980162cea45fc00b16cd22c60058b5a9157002c567489980162ae244ac00b1485223e0058ad8910b002c571488180162c3a42ec00b13f121460058afe903f002c4ea480580162bb23fdc00b1619123e005848e8fe3002c57b47ed80162e0a3f3c00b14551f8e0058aa68fb7002c63647d3801630da11ec00d003208f43fd47c780fe01c421d47c18cfe20123d7c43f0f5e10ea0f1c1e320f11ebe29794408f2b1c34a42870a88a714b42ca94ce852304bc7d28d09025e15c428c849b0b22065c148845303491e4e2fd82c7051d1dde2928da68a6f165c90385370eb51d9e364851729ba1f4c53946fd8df61bf4118433bad420cec4c9429d853a0a6c4ce475d8bee18da3a5c36d27f91cee6d6825904b63c42388d06d1cfa05f47f146ed8afa3d22370c57b25d1193603d93de8b47179c3f880048b43002c516458d80162c9c5b4949d16b5162e6b792c28b0f161c53486a914d9161e3558e448b0316047668d2122de1b9c8e745818d421f6c69091c10dda45c22b5c6e3000915a600596848acb159458186ab1599159635486ad15a1118628b84612b91149e2c881970df21d2a291c00b18dd12860058b10891b002c554448180162daa235c51708c34a9c39d43e580162f5a1dcd3bb03920db49fd439980162fd21a1c00b2c2d0ad63248647166909ce28b873a83a7002c5d541678016312a095c00b1835015600589b4804b09241d4812b006e0992005c00b004a074c13984610942015415a827302ce11840e98a6f17a216346fb8777179d0ad60e98bdc80ab01540e989fa84e726440e9c527056a09cc1a18025073215aca9787470fc6168c2c3809503a5) (ReplayFast.packedGroup 6 0x2704198890d11321634458839b105a1494099877f0e421bdc11782d4845706eca3688810456038c2d0847b0f661b545da89c10d72202429890288f671444a36891306320a34342811500e24f8c5da89c10d72202429887131fa222ac099885088f7038c23d816902c21bbc089447b83761444a368913247e066c07183cf07821b543d08bb504120c344e086b91a7e3ff46db87b30f2640cc4fa88990fe2201412b847b08f254224fac22f0c6a40b24b4c0131c8d22061f185a0845708ac0dd46d5837651b4a7a80f70f411b1e1f284a109021f4c0ef864f1ff508ae198946d0b42144491f848d07ca128424087d30d5635bc1cd81df0c9e15cc6f582d1104e0d94a6441bb8782514c1ec93b5037627a42d087091e6228c20ddc3d9110206ec0e0c5230e1231c20ddc881037608ac96d8371290e038c1e0836f0652054436a838d07b24ed44b4848d0d564834413882d23c61dfc0e083650d8d07066b781c08d8f1284363848092d31c246278b1516de2ab40ef83470b261aac9068827105a478c3bf94e30381233e57d82a316b12206a3693b503761a64b12866f157e18bc355834712d11f8e52382a314ad1a665b882a3162d06eea368bdd28da08ac96d83710daa29bca3693b5165a51b41ec86990e122f6c11592db06e2521c07183c106de0ca40a887c3104e478c5e4859303751a66a3683e48ab3592c3f1422b84560f621f9cdb7058205b2115c3c128a651b496d836f074a0c9c1948209050a043434c80a507e6246c40f85591102233c4868bdb0c9208aa440c34520763e7c0ef812d13d115660868685022a044c0208ad50ab203ba40fc881103e1feeb2588aa87e71c242bd8115244a488c9f883f30d6e10c42c04699a8da0f0496d836f064e0a141d2810d0d321c243fd89f527e228b24fad2db074a1a64384824c917322e44fa8abd15e127d63248647156d22e661d8abb0c9e2c4a3fdcb15157e0f04a2989db15e62c5c45c8afa8d330f0496d83a528a627d434c88811132207c40287fb11721fc2115d047045641c234cd46d07824b6c1b78327050a0e9408689f5136a06245179375086a1a62517c10d136a28b24fad2db074a51b41e0836f064e0a14086868513ea1284516c35122d608bc87549f593ea0454a36810d09fa0d4451690f11ed243a44c590e50dc610ac7b64a2da8da0f04a29832906a2246c12c822f13d224340968fbc94571564822823920751f2e1e087ca9443220444c881f07ba201250fc8811132207c45596250ff52416467890d10ba0f7448249f59102226432788048f430f043d047e188b6474c87384968a3b1f8428e89f48f932f6c09687c892870614834492f8d72052449f898f1f7d22be4579017228e05ec76b48af915e40240be8ebc915f05fc0c38e6e858714a445782c3295d245619b8341128521f64698915126621f449d43b382560ecc0e94317862e24ba47ec12f11e11f4637c85228edf1dbc33787d08edf04ac2918a1f065a1684337876f01f2175c510816707ca095445c87d3022a5a4447e84a0917315dc05788b883ef07dc6d94a218cde3a7c2404a1f8cde1c2cb2784810532074a50ed00b1d7e05f48aa4a178c7611b23bed0412de21df475549a393462eba4e5c9cb1875247648e8c1e942742bc745817d1fe128467f890af02fe41ca506c547281528261ae8a0894170d441a78ae885bb0d3c16e4a098e5a21ea503cdd318e516fe1d485be940b0be415b835a9027204c8a84a0189ca139c81749fd9fde27f474444cd899a5c024fec1751f5527e67f881751f5927364e68adf13e7534461049f18dae27b600282ad855a2c2a4f5d14122b2116c78f49e78a7e054c54349e3830e3faa472c8e513c605d40c18fea93c73a140bc8e689173191c45c8ac093bb2274b91843e93a3176462949cb9722195c61349558bb2319a48ecb2f1711245e59493ba8a9315249e448bd8a924ef23efc57b2c3a533a3d8ca0b060e28922ecc7df1462317c275812f0bb113ae3ed8aad18be1ec44fe815102b213ac43b47df83460c1e3d88307122e33b44aa43078f6226e451894b5155a0c1ca9947c997b604cc50f47b193721f6ca3f8a31175a52d414b8b6e8297127c253814a8edf0f1452947318cae2fb22e3c7df182d150604a85451bcd12f662485c718a10cf634091b88037104400d42e98e920cb4b9e83d528fe19bc08384bd0e620ba40ae876f0a820cf23b7c9cb1b99150632b866f0a811cc625e947f0cde041c3a4832d07aa00ec2bd833d0cae150612690be867b310c57d8b59143631441a8839d2bfd0ba625e947f0cde041c3a4973d02a20f541748d2d06790ba625e947f0cde041c3a4973d02a20f54174833d867a195c33786d7049a46cc861848913b90cf662185250a810ba66e6973d01ea05c4a3f866f020e05441ea85970af61b8428a82e90cae0cf447b42e982461b5c1df876f240a0ba41d183cf123a1cc48bb476f8dae3924398c29913ed1c76a8e8539809a045a25ec597097a16c429c80cd022e10c4238454198920cf657d833d17d914e60ce83bf074a5cf46e680f507a200ec39395550b2e03c422685410a72133a2a0c11711b614e64919204897b0efc1d283d10662593c3a48dcd01e20cb4b9e857b0b5a14e42f688db02be12f413494410a8112f66178af3142a12f461e454190a6149428f8c568a73)))) (q (q (ReplayFast.packedGroup 6 0x51b4109839d04aa0cc435f8bdd15a651ec1ee8bcf178e11bc94d93170c2e2f4436981550b8a3fd4384936a842751b410982491659084e0d583bd28da084c3df8b2c84270254102831b077a0a241b9828b0c3a0c44a368b2d0cc60e94aaa4205a8da06aca3f8a6f28da06ac1028bdd29a24c5c5e74205a8da4ed4596946d0356489c5ed83bd07a20dc404a820517a2383c0719231051d08163a988290f862f720d5d46d07ca06ac29185a1241a20c43918cff0b4106ee0d581bb012a0ef41029643039f346c9368db2835706ac29180950d7e51b41de923f074e514c288968b063a128424083e50fa61b1c2b994e50d5620b4181877f02f253e20ddc3bd1abe5964a3681bb0a4651b4b2583e48377287c4a789e8835751b40c5c34906a222aa086c86b0442216204ac095021a148a04ac095035631c404a818b118e28ca0c5c09528fe2abca3681bb012a06ac58b81cf17ba31c409683bd06621efc4018709071a16dc28a818b0a5e2d8c40a8c5483170554b46818b16e20d943a081df059d073e0d193170d7205240e78bdb179a1c24b3c41cf825a3ebc3568fb30e1231720d5c095162e02540d582a316e106ae0dd83bd035619bca3683a50026064677c922b27e2488c94d9639108502560c8946d03760254109964b0cde00140d183bd03561af429784f30a9e0c040e7830f24721b8c59190ac861f427c34090b6860314bc2bc9635111211cc26d840308021f743bc832e84bf1db48544213832251b404a964b026a2f6a0e7c52f0b6e0f3c35e85950aaa154c2a788f50af251b40e7951d022a58a402680991ca6037a0e7ce230216167c12f80de835703dc20786d4826b1c2429785b6821b0f040868213026a0f5c1b780e30376064404a81cf03560cbc1428688835752c40d1820528da054418c81ab0e0e12848328217209d084e07b837301c606ec0c881a3012a073c102946d07820dfc1c3824904f609fc1978151035615fc19886870c56101c08e84a302c2166c2b087870d421fbc1c0882d0a2a51d20d5c1a3120a33fc2ac87451ade1f3209ac1bb079e04341b98191012a073ca3683c11a5204d418c830f05160e2c34285fb0aba03b4491934f080206aa09ac1bb079e04341b983c11a52064404a81cf026a0a2c104873d0dfa18d434341358376064404a81cf021a03dc07983cf026a51b41e082850d0a17ec1978045057a37a4203840903570e3ca6985fe826b0f0409a828510fe0cba086c1bb032202540e783010daa25a40dd8191012a073c18087a1061a1b542bb83a128da0f0408683d706e2521c32f82130226029c35284a302ca049c39f81290d4255140d54213871e1fbc350873f11f6176a086d46d037604340c88095039e0c043d0830d04121b540d183c1079e0e141098f2a871f15dc0d188310e46380c4824213879e04340d186850226045405a80a704261bf420085ff0d42555c3f743858f4215dc1d083c10226045405386a5033e128c1fd92c1024e04a40d5874f10661fbc42386a1086a1cfc2ff85db0d0d0c060d1946d07820c6414485eb051a0dc408694890d0a4a6c40f420581f20814081883f06cd073ea36870b2cb2068c0e78a1e85a704b41f242d183ae51a40eec301042e0772115d3f1244607bc18441cf839e413c4e1964b054624320e7c46f12e902560c881a328da052435c8095039e2704168822b11e10b46a3689c10d72068c0a4812f1fb508161e080f922020c646d941cf812a51b40e78204845704b47ed42058d7243320e7c095296206440d181bb28da05241d08331255616dc02285150d562f3c09788ff045a3e6a04ac191045651b40d18149012a0d3470d89e4812b06440d18095033e0e141b980b50f9621e204ac1bb045651b435c89c11ae20f3c1e08095049248543e5838b057a133a05ac1a106e63c3204ad46d037608ac022870b0d720f3c1e0809510960e2c05a82bd0c6a073c6f44095a8da06ec0c8822b008a068c04a85850d7205241e0837f049e0944786844d04f60cbc1688205024a236c32942d18b36386c27c8ad50a0a236c08b804d087102561e7819d01f2025447489690aa63c3412fc24f109508ae0dd81910e1251b42bb822b2c662f6a115d46d0d72068c0a483310456592c5e7422b8d52327c09786831f9506460dd833128da08ac12f8709032228c416889db13f6288c1cd95fe85a351b40c889fb04564c5c12f8709032228c4514851f13b61aac1518d4513d220644149657071e28520c8c22b04be1c24a368511247e1e540c88bdb0d560b44126847a85a351fc5da93171d1a1b549f1811483230b44355839b0456097c38481bb0f2a04a491f851128fe0cc43f1824d0e02209c41691e30e861dfc1698365119e164c0c8811501c606fa0c8c1bb0e121e54a3f833128da02140c88c7d0b2a4f8c36a8bb508f71ae48604191825214540c842d18456519c053923f04be1c24288946d16460b4441787ad178e15cc4308bc885a348fc288946d178e5394596425f8cfa51b44fd946d045652c402285b70cfa27a426f86ab221e14bc35c404583da4c340228116845708ac33e85a0845753ec0dd833128da08ac3f38bdb0a2248fc48986ab0736270c45f89b518764a548858573105e1ae416887712e5e0da412f422b837651b411581510daa16842888913176a270435c847b07ca12840ef904a88f7) (ReplayFast.packedGroup 6 0x346c8f485d701220cb408181bb06861b5c07581990a624dcc4988f0d00c6006c3d486611be61a1446681f11012469c38991331f1649048ca4199834e03ac198947f0ede02440dd85230bae03e43ed834302060cb41e291e90a9e346c67793731e1a20841fd851511de1a84a7985a081d751fc04881bb078a0f441b882408123175c07c8d1b01d624c404840eba8fe1dbc3ed80f9107e0f8c07581cd033228840dcc2a109010666a3f812a81d751fc07580f90ad2346c1f1891b039e0f94b3585a081d751fc095947f122a148c1ca80f906ce24642a08481054203e4a3f89ab0a461f4468d81510bae06e41f2892907321f4c159864f29ca209c3c1833503ee0c14366836b033203ac67b43678b4215dc09589ab114a0f92048c0910229073e1ad80f91a3651fc3b787db078a0f8c41f831906ba36cc0e683668123346c03885d728fe1dbc3ed870f133a268492d80910ca20d6c1a1960a8123175c68d80f9078a09c40489373049e0a240e7831922c245f47c191530c1a132a1c0c9eb1e32116478d4369875611fa1b2c47721290d1e1a895fe867b32441aa8e7c86773f6c7ee86dd1fa90c4619d896484df05540a98ad68017002c47e885c82d73d14804900f1316402a031c31900fa4d34031826f266e57f2031c26f063201f466e928702d6018c2a285530aaa1664ac48c9324d2499ca04835906b6007c2e083bd07464f1caa8838b28be09ecb5b96b107f63c320b5c31900fa04940b5826f093e4a1c2e08cdd24964cdc5c694090b5e01cc052840a84df4e4c99b843f266e0c6403e957919ba05bcb1195e128fe1dbc34387da84870e8c13741c183822f6a01bc013006d09061de85a683ef09041b4824303a60c141e281f68147028c1c5430f8b3203d4ab142dfacce2352123cd6f0ff9028605084c481e71aa428b94f2816b00241de81ab016a1ae41098709022e519ca3f8095011a044c0228359029237a41e8836f06e203cc506812702de1654031828b27e2489490e858081e714b436b830f000902d608b9467042606ac38483bd012a0e8c12380b501e610d4218834681e7044c07b80f304fe489490e852d011a32bc48589f70009091e1d1960104260ef40d58709022e519c004947f012a044c05a8a0d01e603dc46d808d05720b7c2a98595195e1b5c0b7827b04fe049c1738247084e0cf216fc2b9141a16c42a58caf04f609fc1b28381024e142c173824786220b7c219824709261c4c55d42478dae221c12343118dae0c421c0d26702de142471495d928be5ada1b2c427085a0d1e4f082de867b0b7c188c2e3061f221c4fb42df840630ea109c923077a025412493b5296a00241ac95510916051c6f495732bce1f04542400984264ed4a5a8249074a0ef404a85790a5e1af450685530aaa0e2c00484d905be2222004c40108061f7400484da842714bc1098371049e0c3c08a811701ee180c98b951d08060fec06f430fa62e0254a3f83bd04260dc41e8824f02de0d649ea88da848f179c5b24213a62e091c1de947f012a05bc10993d529720dbc71543018bba319a109c213022e044c07988da84274c5c04a947f02de23d41de82470426578c085852f11c90b8e86182cf8cea0cf2123c8f5059e0ef40d587090af202540899317022e091c36b80431bd204ec090852f06b20b8c26a84330b010b8e26b9635086d0b3e1de80950092084c5da80df01e6578a109c3bd01ee5c24144925729ea514a0d5c3bd012a006a0c8c15502b229d209ac9e70a7e2f92059c5c52ea502560d580b3244e4ed40c88135012a51b4022821305c60b3c3558b6d1626077c1a3903a85c7218c99d42cf962a0d1c87781df16dd084e91393170d72070458a834720e9070635586ad18b902ce0d58095077a0c6c0e083a50f7e48ac2f5923124460dcc05941c1838204d410989e92c962dc2109c1ab0662070409a80950d7e0b3c35582e30e12084c2db851529e6276a171c191038204d4b258a30859f04d4a3681ab0322011458b81df18e21c248274213a8da06ac022809506361c24167419183560ef404a866f042606442bd830106360c44115837305c60fa434c430184264ed434c4191842607040c893b5146630f45b8862d18a106461098095063619bc1de946d162e0a8c5b883a50bd60dcc0c84213838204d404a86bf07361aac109830108d22064414920d21f22852180d64b13b5084e33781ab012a114c91882130c2e2782109c66f04250b8e1de861d2462488c91294db0dfa0f3c171422b85121fdc14642138da6171431b89e0840b04b445b41c1826a0ef40d580950d7e231c91f94530a220cc40e08205073651ec10985950d56093494a882d0e421bc431786bd1609084e355824d252a20b439086f10de618bc28f8b0a840b07042888698838306ac1de9453066248fc92988c7026a025435f8c3b03820e6c35585730e0620b439086f30a2a147c63e859518cd04d6a36820517b604d42888ad305462cb209ac13514b9081609a81ab28da231c4fd4135a8da084c0d5947f040a0cc41de8a6d0742025435f947b14d228e4188831b026a2f6c11583cf0602292c91585eb2446489430e837306071bf417143018c5e0e84a3d8a690f8620b439086f5262e147c535422ba8da0ef4a5883d706e208ac1454135826a06aa167c2d10b6e10d41844213812a081418e831b0356)) (q (ReplayFast.packedGroup 6 0x24f44cf429d853a0a9c4dc464b865a0d6a203c031045a02221cbcdcd0e190e4633a90a286671aac75742998f9207047eb40ad8e022732004c57d1bce101c1c880ad247a029c5b2800924ae30c46248c6918ae12242229522801315f405693c70252101c1c88c3117a2192c14c8397174e002404a8c5718d20ccc5f940ad815a305a1c8c0ad247e101c2be8de707210cce2b68332880f02b4633857d1bce19e420386d7182e1c240e78d6902de40dc5b28ba7052a0ab2203c407015a1a2a33cc57d080e3d248fc80b7026e195409e80ad18ce054448b86790d1751b460b46798d16489c38482e711b6045403c81dd0cf11a2e53e815317bd101e0568c67080e305a299c10b1f01101e9138709074e101c1eb44bf8d16193421d42418bea09021c8cb3905462b82056c57d1bce2d940568aa301221e1a056c391022a02b45e8808b0ca902b61c8891918620ed42be8de716ca59143c7882901590e463ca8bd11bbe1e545e880e30afa379c5b283910f1a1e3c8f18829258614cc25f8c688f2b15f46f38b650caa03dc3c3c297174d1e0e1ae96768ee311e423a8f568edb22d4220475d940a0d723a2d18f08ba461232ac57d0ca91d067d18943211d1cfe80d902709ca40d2392c42127260c9a38ac9e90c9e280a383cc2115ba193c55a40a381461582381d0412e3e00fc76747018bb22c1a37cc4410def22d40b9462d888a1be42ba8195025e1aa445b862d1671192636b80051b3e0ab2248c49118cd0e069b9893101bd0dae4f5836b0701182e59b827916710ad661082b5167a19243058c3a85670acc4f4448b8216122a37ac5450a8e1bd22c6d3b90b191bd697585088de71564378c7ed11920a544424227844e4a82373c3e917b11b96225889280171ae400581491fa11b764798114821b240c086438984920f048fb83888dab0db49b246cd88ea11dc7bf42df91a61aac16f46c78d02166235fc60908ea19ec1cf46af8ba6026c9f644c7898e5ae2353c3c1049256a20d3c149034d1a661d48e57031d13c634c86a709d213c47c246a79a5e3d1a34ccf871f16139c7a6467d95be1aa4573467984de2902330d21320ea1b9c858465f800a34c437386e5215519661f286ab0a45195eb2683a506f2385a06bc24f0492035a329c69d0da512463648bf688d7019423b846b08290e7e20b839f0f4d11ae95c8490873f1eec24a4361a0e63a2c0bd8ff084f304bc23541df873e077c1a281330d5e1c941b0427784ee09e413a900484ef3d0c13b8f4a8c7f1e8c31f914709e245a231fc4e7102518be4ea92228c5b163cbcb4629806a34342204485953a25644a98937090a252a303d439013611b22ffc16f05f64bd448045e79b824f622eed29d0831176e350856507460f4c0b8927b147511ae235948e8baf0e841cf89e88b4f12041ee87d28b471e7c107930e8b3f4b3c20b45918e96498225bc40f136512d625a84b68aa737a4407429d92ca0a744bf453fa23a085c87941978b22065a207c5530a7d0e761ce840e858349c41604537827e14da11ec3ad0479166e12486588587165416142c98ae60b222ccc033138912e630d875c85e30dd417842e985d21dba1eac3d50edd065e0cb84b88b1b1bf465b45858dfa325219bc341066e2b222c0c57d23da010c40e457f944a47cc632455990ce25bc14d88988aab23741f48146830f061c50e425584aa215c39d45539402409427891c08a9f168c38a454184920e941de838a8a7f40648c984e9233511fe23f89b88a7b18fc2b04517846a3fb2286c7e90d4d1416343850393c226e226fc2bf0d9e1a5ca8a844b15a913562dc803a899708fca65846d0a1a112470f44a38c4e02042ca925a89171da40b940e7869e039a243d041045a3afa23fc9ad0cae262223dc29b054e2e7a0bbc0712af248640b64035806a05dc29e447380ee2f62237c9f91d1511a62678b290225103e8b6867b22ad10267b280f8880f0eec1ac4035806a24840bc817d1cbd0b76340867b22e5061e16e81871c7d0f3e70483cf02f2060c7384401890e055447b43e9803e006408443e381f21c421e7cfc51f2e05f4730439d8d0619e48ad439b94fe055460a438f92aa171a1c2c351070905de0bb817f02f6398a1c6c9d1181d0e1e58385d915c90d7e53f8c1506be5a321c2c34f15c90dae22e913e86cf42841a1c683216d0cd68378305a0d23d4c4c5906a85db19ec341916c85bb3b640bf8e7085834e4c9c48288856704b40978b24848310cc176840a83ef275420541cf8e1206aa0e6c68527be10fa0e2c1f91365069e35c86cb0aca3efa081c103038a069c3ea81ba838b069c20e80912b1a07140e68103083616640ce857b0a5a22b43b18441121e0ff42318503112907360d384290b320244a678054838b069c2cc83c52d6906ee9ef95af24b5069e0dd8091078a07340e281a701f2040c2cb857b240e23d436b81c901f6181c2f68769039e035c685892e839f0f140e48125033a18a40d986b906ea0b044278465089210ec31986350461069e04883c5065a4ed40d341c5837602441e2835b06b20cb468581a7834e07120e6c1bb01220f1406880d3126207120ddc091037614ec1ff84390a5a01520ddc0410a75069e9b9893101ad06660cc8f1304b23ca20ccc25704b643da081c09100a903e61a882dc81d701fc9ef4091a8fe1dbc3ed80f9078a) (q (ReplayFast.packedGroup 6 0x2c2468511025a209c8f1928c841f04ac005848d0732083c3a98d6f2519083e0a985230e8e20a4699920d014e0f941d1820f04d6505412580550016224a107c4810aee1d1c41483ea83730ce4344412b8256015404a81d30372128414a848083171aaca3b92948257062c09541b9831604aca3681b9041e168432c82d32a9e148a107c3a500aa025400580c92d32226c0d7823d186604220dcc99d0e1e062c61088d32c9616841d6805501921aac33796991bce06bc49986b90ac604a429284c31e7646f43f0833283170f1c10781d300161234291839506220154250834b07961e348f1858b01c606e444f818a837306e4250420f853612820c5c5230b42015442687470f1e0c442918395133a0f2a0a9c523001604ac2468153073104b6096848082a70e5412341439d42085c75b410f88b2117479240b7841e0c5a005c0b70286002c29587d8816f050c28a818b0016148c05b87d90b420e8408791df10360cc40a897431259043e02a8523016e168404883b3133a043c0a94143867a050c02a82df00161f6432e80f10f12206c0af8029066e236c08b8807096a24b219ec14305be0cb42d085230d42553c097892c8287015416f800b03161f6432e80f10f12206c0af8029066e0cb42d085230286137435087ef10621c8c69980a716350cde023853885bf0b7c005835a862f49549ab843e85bf062c8ef899d2ab9062e02a800b0a46024403785a10aee062c18b81d30ff60a6c16f893a862f002c1df83592435062e02a80910de60154022800b01221e24106818b06b2354425041b1836206cc1d69310862326fc00589aa861739a46b6871085ab01ec92142758a3e26ca102c0850e2205ec4f141ff8196385444940ff92fa03fc4dc414f829e26e41d089b1068e25b20a7c1a3134e0154384814f03fe0efc351841112fa24fc4c788b683ff053c1d0895b132e17444d8414f80aa1c240ff895b0b6605bc4d9851f00aa265c36b852f029d07fe02a85791ad1071e475973c832f10d42db419592ba02bc49c4137934a2514057897a825b53943e9401d80d6167a005c055012200741d9870f001611542d0876f0fb60f0c0ce899d0256148c1c98cf5079615dc1f2878f2e0e0adc053868909f626bc34685a70c2a163200ed46d2a42002c22a85a1026e0cc4250801d0a460f941d08577032a1f4409689290fa619640b3851f088a1e5ca79858f0666209c416877b0e861dfc27782d5046a063200ed46d11d2002c22a85a1107e03c40cb8b2910e2194415e8551297204a40e38117014e148c2bb801d0e9e20cc32c87ee838f042c9474197802227ba09bc09128da23a400584550b420f0c90d83d106de148c0cb883f01e204dc408419787ca12043e986590409002e0cb806f2a42002a0cbd46d2a421c3c4048c8482a75344499413f878623a441f887701e204de0ae89ee821f2154496400b938214c4404800a82070bdc42d817281a322746da40a3814614f205fc05528ce029ca428141134e26c44d6856d017e1c244dc89bb0592191c3548704817f01544d389ad290a05044d8856d088a0cb44ad857d07a6265c0a994db136605bc36b81c51a82065a050ce9109e101be05b80a1021e476c2c1832d00de1f5ca3281b3017e1d7c4b8406f8142043c03785970b060cb41b6837106ea072c1d59593039204dc06888a9191a59a40af886908c60d54160843b020603e4b1a8d7d1bad04de1d580a127860db42cb81c9023a1324238410f81960c2c0878837022e0db470a80430eb5028605080b780aa071c09f40a9968a26a410640a181421bb409b813d01521014594891702ee0452054c0a10dda04dc68183ab28ca0cb403780a9016e06f46b98275277653f40ff8e7d20a208844b64275837a01bc196876900fa07fc7a9905104ea257c1108e7c83ff5a8418840b781421bb409e83ab28ca0cb419b40a98142340c32540a181420cb405480b700aa15f40ff896712ca25841a08317191a258c19b83ad036604a4349896a866f25c436d8d26862f0cb405b80a1015201542cb8085019e14da0ffc0a7065a08b411b81ff019e1e0a0ffc237045a32341aa81ff1bb240ea05bc0a9010a028419680c901864c3409f8c8d06aa0c5c0618c8d0122168c05b85690afa165c1b686c5109e113436c89ec862f024405080c901520214061813f191a4c3419683550b4602dc2be81b3062e4eec07a860325d21344396856520e90c5e2be81b30eb6070c08a413f81220c5a054c0a101520324048831701924c340618091065a15f4646868b06aa39f42d1833712ad02a6196805500de02a41d68d17067a5a844ab40a980aa01bc2cb832d0a6d02862ac91ed0e9a02a41dc811d0afa0cb497480a109a204fc1ae872d1bad156602a80a9812202a40e383178ab20c5a054c5970afa51948f68cd306da03c4054875a8d1717b40e593bb168e06ca2b4c57d06fa0dd43ad81b28a8b08b445c45378afa21041ae86bd0d721cb44c790ef1d9208b44b644d389a645ba1dcc57d0b2e0ee2050d46506ea0db42cb857d19a647b40ce875b01422072264d27f099214da037c06f00e22304ac691ec80df165c9dd81c900de0db4ac74317865a024437841c7865a5a644368de7019204a42a281c70ad230cc3458523062e22ac447873510a11a2e0548870862f071c0489699065a21f414d83168cf3) (ReplayFast.packedGroup 6 0xd9c0e042d387721ae4164811705a60a6486081c10b0e0cb430983f3216e08ec2b2432d822a045c6b2836f07a201240a492f10012032c85081551a7202f433d8dbb20610a6635c852f065a0ba414c43f388520ee416986b907e64fc48da919d23a21b1602f86be87e7045408b83b92c7615941ac80952e460152169c6b91dda070476e86830cf63b949f88eea83f31bb484981f90d8a04a477782c907723b746518d6507a20dbc08a89fd0c2601dc39393371d6201ac35f8eeb0c2a1a146dd93350ac2209496385d305a60fca0fcc6ed21261b142278e9b1dba10bc7688dff0c4a1e64337867b0cd23bac0fc811504e20a1475880550f891bb684986ed01921bc2379d4212be91bc6378844f0e564934362842f210637fc82346f180be00bc09486f08ddb424c02f802f02521bb4378c08913fa184c110933720b91bb636282c900be04a43948669022e04544fe86132142359c99b86bf20ba42fc11087c51b764ce413882fd11e60eb40e1884f06ae0dbc1c086e1ac9e0d6a362c12911f10666134819912f90e4e1c989848d7b0d746e9835a8d570e8c1cc46a3893e5ba2350c54f11ed14865c28521163d1a4e1dc83988d1700445bd44f98ac213e4092867182ee2ca4422465da7c633bc021815d8786057446f43b5929a25fc4c38983076a31ea32dd2f9039119660e087c91f95195641c89351d41194680384e7224114261f283830b2e10dc22a8e290a11192e2b786fe881b08c42fd840c843739fc829821b2079180e5a580550c062032312c49721ce37fa301c22d042e09644838ea680ab015411682171d61179e1348203110e2d3a2edc5f509a917461aa81a12421071e71e95fc8017071c0054197832e002a1cbc39700150026004800a8b7b1954005413f827e002a2dcc5e7001516de338800a8b6b4f7400544a38946002a229c4530015073e0e7800a8b031604005417782ee002a2d9d3d9001516c632d800a8427084c00540b5816a002a2d6d4db001516ae681800a8b4f31f400545a3922e002a2d0c7df0015135626a800a8b3f224400545498a92002a2cbca0d0015165645e800a8b1b1d24005458b90ee002a2c1c6ed001515f6370800a8af71a8c0054579924a002a2b9c7bf001515b6646800a8ad3231c00545678e66002a2acc85f001514f6439800a8a73533c005403b8076002a100c201001514de6d1800a8a632224005452f8eae002a296c7d5001514ae696800a8a53330400545239a4e002a02cc0590015144e2de800a8a23521400544f1ae7a002a277cdcd001513766b4800a89af519c00544c9a40e002a262d3010015130ea5a800a894f4eec00544a1a44e002a24ed1ed001512369db800a89034c5c00544558b72002a0e5c1cb00151116974800a880b1af400543eb8f02002a1f2c59500150f462d5800a877314bc00543b38af2002a1d6c59700150e8e384800a873316dc005438b8b6a002a1c1c5b100150dbe2d6800a86af15f400543558af6002a1a3c59318910d06215864d02290cf600586210af6285c118406d851a0334930806d07824d32194d38927260a32185cef30cf63b8a169c0910ccd07e6005857b0c2a16a433341d38016045c21a84330fbd06f63b9800a83674074810898b1e99065619b843a815f269c4be8195054202bc4a04153801652141a9893e8297002c0248769023a05dc98b803b0afa0382096c00b077e165cac9973d1f6a3f5c732822d0bb5033e17584d72b8902f62b084c510910056005857d075a06cc00580bd03a60eb4124801507821d842b34015801604b41ae81bd0296074c97a8015269a2ec40058625296a07e205ec00b296a04b41ae81bd0296074c97a83ad002a066c1c1837d2ef20c2c19480bd019e4d3427f950d02a5074e00594b505a6365c0968015040e2ec41aa8081029606f429782468297002c1d6857d0366002c00a81d3001a020403e8d97029614a433841d38016074c2b3430b84920e2c076927683a7002c00a812d296a0064b1184a7023e0474185934d0782542c18d852d03a50c2e00585950c4a189c28941f983f226ca00ac00b296a0054096835706160eb41248e1719690ce6a5e800a8667263c8bd430b80160c2c296800b037a0054a5a816f025a26cc1ab8bb104950c5e8368fe309ce41a2185c00b075a0b7c00a812d296a06f41aa958f00ea0c2a188c07527bd0c2e5d8824685bf234400542d380160eb4a5e42c98a5a002a161c16f04971b5c0fc4247936605bc36b863e83f307e40fd9010847b1ebc005401580160eb42be80150365083e145864d0511074e102830a802b002c00a80cf0e99059e6be800a802b04b41ae800b075a15f40da80bd033609241e08d2905160a2400a832b064a0e0c15e8389100201ec161939e825b002c1d68249290a231c9da812d02ce598c911942d04cd059e00583ad049204b4b109467017a4ed4a5a94850336081c39e84ff02a7263c6b8412d801652d44dd800b296a264400594b523b6269c2b9948502524ed419888c71372519c0539657105e1eb416494bf132904ae1d182f8801704ac005870a8257002c3ed90c50d0242a2064c117019a508202ace9b04424362005c12b02a6148c005848d073226dc10785a100aa48fc3e98573001612340b38d6f047a074c945875310521e5c09683e5093a0324496974902521dda11ec055247e))))) (q (q (q (ReplayFast.packedGroup 6 0x31040138a191b2252dc1394265892200120f0c9a7135a12244dc41c782b2115c0aa89bd178a215454e41a5893604bc0d285710c89065e50c8c41189a0e8447f410f821e430a004c009136505761e1815d039104ee1df816e826b0ecc09d826c82571b0c518409f813e0e9410981150226010405c812b01da17dcb1d8261032e51b421683a326d64fc431b8435011607842cb81bd195e05bc1e681c7142104ae04f811502260334219821309860e941358197074610d4045826719b20dfc095814b026a58d42988148826b045421685970b6e10cca36957d038e099409a8277174d04d6465813484cb07f439f41c78b2e16dc350412b886a165c21985b5038e581409541c7886a10cc2cb85b52c6a12d445d8ba2813f0e7c1328105013e237404c8ce3147e042c084805700f6071ca3680cd09860fa405380e3074a248c19786ab07460f5c19683af27420b241a3839115450d1e002845107220d1c6348d4b037d0e460fe8ff4865f51b49f886372afa0cbc2e285c30bea11341c88438873f0994082809f11ba02646718a3f0216042402b807b038e033426183e90b9a17042e586170c2a1134491832d065e0e4475a86a114250e461dc83d106de0b24b0887c12b010cbe196946d07321a4c2cf842f2c2227f4760846f13961004339845909224052196c3a30d11071e1d28dd91c2e0cb430b85c10b9a0e94135837f06f20cbc2b986b7008a071c1c8839f05c60f5447b8b151b1e3a5c10b865087ab44347789139042e00c21cfc2ad09221a045a54391a1860ab41b9ce970dbe205a196c32d06f215cc31b804526b10cb61d28e1684d718544534265874a0dccb1f8249077a2a14b00409f874a027c10982492d0609945c58dd8813f0e940828893013e09aa184c16f03f6071423f9034859b37fc91d82cc820301e408043078e7625f2169c3090d950af60ee896c856b0eb41c5424d88ba34f20c6c66b0bc904ce57081551479016623885e6808b0ee402c80bd086a011435c81330cfe1a048d741338c1e0932022c0bd086210d4215805907720114346836f07461ae41ae872d02660634126cbcf0d522f720c6d14322ba45bc8a787e1131614cc79041338e5a0d7435c818d02661ab47df914322ba052422c862509862104877418d8d7219b48a1915d0bd2116424b90e707e101165ed83490772145416480bd010a06340e086b90862022c02c804506b20acc61d824d098605243e4865908b23f02159c09507760d5423894130b6616a471c86a50a52181c2af855d057a38ea022d14322ba0a1c22c90ef1876504c022418d86ba1cb41c682b5056606342b78c20856b0e3403789d30f6106365ed838d02660acc60a839b031a55dc44542b397b604cc0968cf10012274c51241a3845a00c2096c4eb153d02f6096805905920ee408b8115017a068c0a48049095e0d5c00484c30196210415986810a8a4102159c3b9029201bc26881c1117214340aa822d1ff9068e05e8117014e04b402c82c907720ad45ed81a305a608b435c82b3038258a482542d393ae2c043c58b06856b0164340812d00b20e449f8867f213d02f6096805905920ee405e82b50d023a0a15ac1a30f92396a05ec115022e04b402c82c90772052402484af03360d5c00484c3019601bc05e84d1038214340aa8e76817b1a0464c86751dc602f476f42b38f921ae432c81c10d8e3f020fac115022e052426180cb2a0a07d42c4823c817b0f446dd80bc8347068c0048511098620dc18382b4825b0ee4337812d022a0acc211842f0d1a1a1c1d182d2806300c427b8759080d0b4e35c96291ffe0d74396959f0aca453c26990ee856704b4337805907720acc2cc82d309421cb483342d3822a045c1ae835907460eec344868d0a9215cc1eb92531ffe58ec2d98d2505a6086c36542d38d723f047db82210ac90ace08a811704520e8c25086b90d121a342a483591ffe195cb1d85b307762d2c1eb92530aca1b2c6928fca84530d74396906a825b19bc02c83b9022e045409681cf0746128435c868d0a920d64b1d9723085e195c2d983bb07ae494c69282b31dc208a476942b383ba1592114c4590c4a08a472e4299843639e4143c4590c4904b61ae872d1cf9030e21486ec80b343140618059065a0b4c38640598772365c0a4832d022e1bbc0d68115186601641d1839e80b3130c02c86890ace0424a1d82870ec1030e196811701860a64096870d21890a66096832d05920ee4169829913fa06ae0d586dc825b0cb409683a30a2215243468115085e195c04c85b301bd04b619682b281870ee435c832d0096030c09682b386ba184a096c2c907720e8c344868d022a27f432682fb03f204b2061c0c501860cb416483b905660a641f942b387721ae419682c905663f5c0e08951053e0f541f9c2fb13f90ace28e87c9054a0aca1cfc35d0e5a41c2196c3b9086a10c4378842b0d720fcc045808d05920cb48d591991f1e019423b839f0cde161a1cfd1ab0aca35940e0839f0d1a180430686110746430c89a835d0166228c516432d8d720fcc2b28239065a070434683a306ba14bc8ac432d8cde0cb2378c10b0d721bc485b85650472088c37f81c113c21a0c7ff91268dff1a1c3468fff07460d7488a46f1a36a47348c68f370d061f822c3c32d0d720fca297d14b13163df21f9d1b5233a47344c58f90865b) (ReplayFast.packedGroup 6 0x1f1c08d939f0f41046e1ad80f9018326cc0fd816a814b5ce405d81eb086e0b24048838502de022c00380a511b602341dc844f038e0ef40e786d707ce0d641628cb3023611c42d981270bda1574173827701de030413e89e1060212440d940c1a85209ac06043e7ac0201120e3c0bb03d610dc1648385038e1b5c19cc5c70009071e1c280bb03d610dc07c835b059202440b7809105920ee429a926506722f1436b834710aa071c2289010870b024405d81eb086e0b241dc8515010a0254a099739059a0b8c1a58339068e244447f89c6868f115c2a1920b144d0ce654e891118ad0b8e1f38c20859b175c9328c2084c7098c15382a3149a2cdc59c8c210bae149a135c22f042e0a8c166911c84c70e141c683470f6107ae2198e3907d1034e4dc81c505c502ee05d80d3084a11c2069c0bb01a60ff410c862703d508661aa8231089211b20f5c0d3084e07ac6cf40d388e202ee0f5844f01a60ce433780bb084e10ac2f6853908a603bc251912501831894117853e817702ec10c80c1018f25f4150899e81770ce406983550176031c20d844107fa118c131826a88370ce406982c906821a1a19cc0d303d60ce420d82c90959106e0f580d306720d54220876307fa118c20d80bb04c612b69c988428837034c0f58339083612d219cc42b0a72128c94d421984320ace213842b0671086606983d503d6130421182c92726086424d84b5022a01ec256865505661242260c0d303d614e42518d9e88970d54260441b894614e2069c429084a0ce2060c0c101a610a419c40d3819a034c03a958c867338e429c40d3818207ac22082c90671030621381eb084a0d5406980c108460ff4231826306734e4c6cf426387ca57f420e86fd1b8507ae0f584d3084e0aac42141d78e1a075a0f5c4d309a207ac2e0841b083e50b423885b30236012c641844b03e607c401482d7123e049c09dc31502760d6a0f5c4d309a203b41aa84711c7216cc131855f070610ac164925b271207ac9c98339156217ac2d2433988e2098c19c41eb86aa134c26884d9046211c471c838305924e2492d842b04c607ac19cd69105ce045419c96f683d711c426c80cd03d60d741ea86670a0513661aa85a889a70d5430c84250bee1302268c4d109a613a406684d91c6e109c2d044e98b2a16e226cc53509a7134c03a967e89a7134422082ab1d59134621582c927263ab2266c231260e07c225ece9119cd12d64dc849b8efa24d434189de800f067c00386a50f21124e1fe86fc83cf1c340f34489859210fa237c817131e07040a48b4b017a1a0447c41b3836640ba1efc5251e09040ea208102875f1ae436b8491038246ea197c33716510c5e2e2960285db1ae44c79105045a3b9a13ac8f70d9212443988b7c83bf47dc07f402184ea0c5c1d78c4300422f241e98bed03be312420889c9077e2e6457d8785152d077e16482ec80430bb419782c5062e09d40108afb075e310c18b857316b2077c62843af87720bb2197c2c9189106460c88a90862f26b413a83170ace0d5c26185ad18162a5c5ac84ed00110c5e50d8c5129a20bb41dc8c4285db0e6413acc5104ea0e8c176831704ea16346248395188612f4664827917da16ac50d4275862e12046288c43069e332413a952117d90c5e1d18c0a85db31246058c5119da2a5a13acc4307be2a5a0f0c2ed04ea0ebc388930b03c2138c18b41e18b2e41ac4d981e107ca00ec285866f06ae109c2168883065d0bb613a83af0e22022c2cb82ed07ca00ec28585a7085a152c2a6841b084e4c2c835906720de0524341832f021612ec7a9944927b64142176c51f04ea0e64985871105da0014835852508de34c43308c5326ea0b72176c39904ea1c447f182ed20d610b483480690d7e41cc342923085db02cc92787f484eb1c4413a808b073212049858fe320d60bb4237925d20d201a435f90730d0a4f4c3fa446f8cde001469886610866511c8339071050e40ea176c711076609d4240906b1fc6022c222846f091241a4216831127260bb41958300891301a435f907324464a8c698446fa0d6497483480690d7e48c483943179fc60c5c274842d084e11ba23fc51f11ed09d6240827488df341400243af8a7215449a78539075a114c7f1846f0a320eba237c52518ad115e2a18854880f0d441564401894a10321f9c591110e25f20d7d261051e549c1b880db035d0fa621a8538819f0ecc21980cf09b10dd688882211d790d3635181bc85f31a149f840ad859210bc17c804d015a17e41fe834d0ed204521a6c16f0b0616fc06f970924f90be6026819d075a045404c80770ed22ca465985bd05f2049423280df099a524a056c16f056e51b417d83b90816032c07082f9015a0f4436e834d033e049423240ad8d1a079c12f80ac85f30dd417c423d8772045c17d83f307d208f21f9c0ed02de0adc17d807f11c216f497a801f07d2037c1308037062a5af4b58925a87d303340f842f9924e0be21eac3a30d190ebe0aa8a9c81cf039c497439f88f23dda1c8c47508fa3de21a3d6e311fd0cbe77e906f20d61f84833432d85924e4a192c5650d963f4c79f8fcb13163f0a136d4410a3e09b213bd35d029109b6134826c84e709a4a0a8dd8826f269c4be864f026e25144ac8c210aea235a136c49312f909ae08a807b0375099e36b861d0da61a741924027989a)) (q (ReplayFast.packedGroup 6 0x32c00381df0539001e00382070539035606980a501aa367c069868701aa032c1fe82c901a60ee42fd833d106a2cac00c84ab0d1a1c7c1e8846481ab048c06583fd0592034c1dc80a501da3704096813f0bf60cf441a80d5003201f4b08868d09560f443e08464827f034c343412d81a61a1c06980a50bf6041425e4123875a0d541c5870d07fa029406980bb1d72034c05283550d0e17ec0918ead06b615b49d2853c82473ffc3109541094d032e069812d07aa032c09f868706b6048a065c0a501a604b41ea802107fa0b2408b80cb019a1a1c2fd822a825b029406980bb1d72050c02b835b025a055e1d6815c825b050c02b835d05520b241f780d3077214540528157022e045405380cd1b8204b41c687b1073606941508b6082af050c02b835d01a602940ab94c31b81055e0ab8116825f0e343d889ff2e8604bc1af4157815a39a428b8fde82870b2406980a5298604546e0930f008a0d4c36b8265025b126c7ff89e0821b167482040d38382034a07fce95042e3aa2069c42f01a60434069805706ba03fc154835b06620b2421793370626162ca0982cd07720b8c15381c7122204b207fc177028603fc116904081ff26e49f880d3085e119c02b835d014a03fc33d829d075209240ab85a482874fc4069842f02ee0294227870d1daa3b8c751830b0c49034e16481890ea21b5c9f880d3059206243a886d702ee029408a940d0286071424841439072050a0e2c0a502362d2a0c4c04502b60ee40bb862b0a2a476c0a4893f1f5105de0bb85f7038210bc31b84b92546062423882c90c2e58eca1082cf019a04343a881c4838310bc0fd4189885e11c4a1080cd137105de2fb80ed1aca0b2421781fb08e212e49b5963b2842430c13080cd038a24ac086c0bb014a10ec233810d053a504c3798176821b015c1ad80a501760d7423883c1021a0adc8fa843b284205de5a5821b00aa046c363829882371a0402a4057847e015c05280bb02ee046c0e08209040e001c13b877909720ff40c4411b814a02ec08d8621040e001c13b811b1c6612e42178189831208b411b90410d8e438a13bc43b05964c3a0e0c3c11d5a1e7c3aa828b0bee185c1634177814a09dc083823f017608dc1ba81c102ed09de02b80a50176059c13b877919b2006400682b10bea0a74022843885630adcafb96d70756051a13bc107014a02ec21d930f04d6045c14e426b9b820334282423f86a2029405d8167089e3afc75e823f1d8e182423a867b091e301c3db929d0bb2104a11fcebd1d7e38cc08d8fff1caa11dc032898b1d8610bc25c8ec51d763a4c340803f0b75046e756944f0f3d015e07c80a50176059c08d823f00ae3af41ba823b045a452425c90e4847f029405d81671c66048c951842f008a5ce42f985f725e65bbcafb94ad0f3e584414295e28247029405d843b261e3ab41fe8dc1019a0cf202bc12302ee070402b8489073a31142ec8c068383089435f808700d63a9202bc4b909c2121c02b86be82ef3b1c11d822d044245b487684b9222d048e0918ec722b608ec11086cd22da503488b412388ea0e4475f8225047650348ab411b81f202944dc82a71326046c4cc80a50176059c4cd89b91c660b244d9858f02b21d9a08dc39d05ba089425c8486814b0d540e0811b2c4602949cd803b02ee129a08dc1c1075a02941aa8445047e0b24046843104c6007c438935704d6048c1ad811b09dd048e1aa8445059202341318123075a1974218843508e217b406681cb2c0e25da135c52b09e21c32131c6710b4508fe0e080a5045f15e41aa8445027e10d4218935706b6504c01184d928be170497d41ff868e27cc50741c183fe022c0528355038217b49d281088383114c0e081ff03d60084052811307aa2464066822b09d21a1c962929a84570b341dc82e30696296c1158a9d1222273c5cd422b86960b341a38911146907fe0e080a503d60f5433c41eb886607ea0e0c22b08a602ec0f581ff086e0fec052823f038223cc28f8e112aea153a0e0c0a508a607fc05d81eb086e0fec4dc823f045e05bc0e0826b0a32098c66e83511ef6458c8a3889722a9070605d843707fa0fec052946d0d6a147c1318bdb038233741a29166847f00245128c53188a2a7c5d2812f25161d4c3a3857e845f022c21b83fd171a09dcaba820d081e08bc11c80ef0c7e3704a16830d019a263411f812684ef098c21b426b88f6303a131c51f0e260ac46e041ff83fe08ae0f589e1014a041a0ffc9b908a610c40f580a503fe4e7c11585ed019a2784aba929b11765a44a2f852128da4f420ffc453086207ac05280bb045617b40ff8107036701144f0946d09220c040b781b283ff02942298431045603341dc81ff0a2a02142d9844304c508ae37283ea83f718cc31a844a839f3dac10b879d1ede11e488f416587fe010423840a5814a05940f583fd0bf61a1a0e3cc57182a115c5124165814a10c40b284c482d703b4b1495511b8105960528047017607ac1de816b00e6023cae0843107fa05942f5807103e208ac28780ef045e12da0b5c0a503d60d540488095039e084c6e084310116114c2ca816f08da17b4077822f02d6578494d416b93c20c047f6411b8bda11c2052c11b02ca02940ad83bd04920e94ad4958d242905961d181648237029405d81eb086e0b2423880410bda56342918073051a) (q (ReplayFast.packedGroup 6 0x3a0a016c0ed059200ac017813b005a045c05d808b011a10c433883d106de1c9c2388125008a0b84051402d859204ec016402f8342067c46d8c96805b0114b0f804b123e08740f885c3013602449b192a5213d00ae846808501a600ac0168115022e00bc029843b025a06740e180bd015a247c6e04053810a045403b811705924cdc029804b281e58ec437891f079a508a029c085022e045482b861103a201dc05380e300be5c7c5a5808902421cac39482fd0cd24a740b887c50832105c08c858f0e2e111c12280970f6a37b4241402f81263fa2016c0931fd2034c0318085087e10e4015908d005a00bc5a5971f0bea0d6c1d18e3326d60cdc26a82ad21461fcc895402f8bea014c22a8445007605ba016c063010a0bf418a831d022204bcb8f802d005e50bc77a8d1902a658a2088c31d062a018c2fa8b4b2c52014ca1783c91b82050c2ad812502a608742398110828716c4a458007081500ae0158398825f0484891868f225500ae0698093211a04bc0a18085022e04547f481c320ae04fc17e81570056012c5a58120827f006c1ad412f825e10bc0698093211a32f40a1814506b60bf40ad9013200604fc019812082b70d6c17e835d085e0c54896815b0442048602f812082b75c7c0198ddd02a7247ca104145859202140d58fe88287024c069812f266e3fd209fc221200504be16480d30126423402f8085087604bc7fa91b102de04b411d82fd06323cbc896802d024104be1d685670a56045408b833701e2057437080de825b02f416480ad0bfa08f2069c0931fd2021408a81170ed20fb2049c0d301250486397933881a70214069822d2082515409683b90592034c1169041010a05d4090412d81a608b48208151010a04ba069c151010a034c015971f005e04b4097c43f285e0f3a096c08505920ee4090cfa505ce07d2069c17d01a6427207fd29d0cd2184436040d382ea42347d2805f01121cac93a8045058a0bac17390410bca07942f885ef235e10bc8c040418226045402080bb086a10ac069801f04c604841d180fe8243045421a80bb0d0e1c32069c115086a1a1c08981150082037c46d842b077210d428a808b010a01144f083a9196604b425481250242129ca9c833101a603fe07f8044825b044c08a804101be248c21a88db033e02ec1e8836f0856158422685d30b961b4c1cb81b3022a049e38680ba82470b5c1738126823702ec1d1868506ba1cb4080410d87461a4a080c021020245141c8915a82031b341cf914c81ff06cca3686d681a70e343d880d3025d035636b929b13d9034e27a839a819f141c9b040cb828e033c0a240bb81760e62060c0210182311205dd0a9086a032c05d810b217a262c7b340bb886210d42a483eb0d1a097c61d80d308b602ec8c540d39e4e116479c40cb8856426a064c5930725030657a82a7180902ee2388c3b0e8a1f8422f91b6817300440208580816f0cfc5fb40a58cfe1a0484f40a1850a28fa009c6ab15062abc00989c709861262009d64b29a229bc54e84f3151a0f7452b83a900261e3c90f83628027534454e964b14de13cc54683dd14ae1acc1d48395069e55941e58a7914b6505412480b90f96004c0c740878c360f043c982bf051e0dc41bf92612a4e0e0c1ab83b306aa1ae478696cb07e501b600383170b9a171402b808701420aac1ff8dc12c5201b4332821104d601e4088850480db10fc164800705760ea437d85d30b9a171405287eb04ee1c642c2807d00f203e4141806d018102961ad8b95272e3be42ad869e814310ec1968192810f001c18b81e680af001c18b81d6800f015c00380a5017610fc06480a5000e02ec21f84390bea02843bc86370c0238cc2278b4b1d2e032c08d851f092e1edc94e8419016e021c0358eb2819703fc11687ce816f11d42094057814226e402b82a7133d02860038355088a029400380bb087e18cc21c85f50432118c206823107fe059c010805706aa00ec1cc86d30d0a190426696b906fe0de41b880b70eba028435e8b4b0ed2073a050c43f19b24cdcb919611022a028400440b78f3e550c05b4057800e0d5422286ab08a6029400380bb08720ffc02b8167087238ccb5c80cb087217d43bc936b11ca0014069942f06e5034e0028a13065622bc0c38205092219cc23a81911ce9032e21c85f50ef205bc3a8843d25e214442374057814a001c05d843e800f029405d80d30876001c06983d5014a034cb8c82c9000e032c1fe83b900ae0354080880b021a1b5c091800923b63704987812d074e0d6416c83bd0606082c31c4123ac225784282410d877651b4405835502922e4c1d384d702420f5c23183d10ac1040605280d30196001c02b971907fa048c9878101061a043419e81070e3e15040ad410d800e0ee4091810104861aec05280d3261e0434065813f02a6263c733413f9372440c11a82ec8203029416480cb000e144436b83b901a6015c06a8123261e0d641fe835513661ad409693312d6e04fca43960f274a040209fc33d2bc24774b7b4123800e02941dc80d30592032c02b971901aa048c1fe8dc12c5226cc35a82f50dae04fc16b812d077a1f048fa413f85921b5c4d99601025b041c184412382de01f418f831925ea4c3c6e09629074a54e206ac4ef1ffe141202bc0a501a6210a003c0d3014a210c05280d301aa5c6402b835d06b6) (ReplayFast.packedGroup 6 0x144017803b005a01bc048858d075a067408a811701ea0cbc59484cf0976012c0dd819519b218ac31986350dfa158425586972bca0cc432d81510079014601d802d0b1a01442c584a70b460ddc1b683c301ea2eec34585d30b860d6cb6c405180760144498957916520452028c151005e00ec016806f0122163447481570376003c04683370d16113408b81950ba6170c2e584bb009618acaa086b505ee0cc401ec03d00a207e402a867d1fad014661082cd0e0e1c5405a8c9f052a2e0201ec06f059a111428a80910b1a180c55f89db052e5d0c5d1402f807600b438682b4805b13c4a36878902e100ae08a802d005610e40b3843f07fe090437b402d80a200bc0b788f3012a00ac010806300ae2bea015c115007a10e40158173087210fc2fa802f00a20bec22a807702da049401e802b1bc2136c21f8063007a00bc01680530d56173cb1a405380421312028c03d01a500fe26382f70e5a069a01ec43f087217d4010936a805f10e42c6857d066e3782016c16f2b8604940de402b80a212bc1f285a706990076029802d211a165c00e81510b6e00ac21b809f02fe139c0f081791f4a0abc82081a915e900ae016909d211a0074034815100a600b4015817f09ce07840bc8e831f4a105403e8433285e1e9483e9041249a019c2f8803f07ee415c25896612149007604b8fe900a600b4015908d00c6026c76c9123011a01f430880c90222469c017919f044600743648af4805f026c016802b1db2023403e80c90ce204747e28053211a018c891806b0c22105c3d5876b0f4a49340178433027645fc01e80ad021603048208217012503068bf83db234a214c1fc40ad82263e2405695470e35026e01680630732014c015802f211a3a0c82b808d00fa0324088800509ca026c08980c115ea0f3478a8217015a410204dd08d013600b40158e83011a01f4088800509ca032403181290b2e014c0858af51e2a10cc0e985b520fa12cc1018c2882234e44064c597007606f437a957d0a11026e015809b022a045c3b48e60813700b42ca808d013604740a588db0ce2044c2a980f107ca12042d38554813701f401680631f72026c10b822320823f1c2fb83db26d63f2c36f8fcc8137014c846802d00c63ee40358611082e1eac3b5807d0b2e00743e2931f05fa09c47e49323037a335c7e640979fd241ac016909d005a0e6401581851d063e9403e812080a7014c7f4802d0136044483540538056026c0648097005a014c090811920d5048604681210b1a12340704121823a0234045958925ea0f942d3930928da1c3208cd09d030a3e92088c17f2139032ea308dc10871032605d8ee28157291c4ed80c915d1026e016809b01564a4205ac60b167d02ae016809b087e025c093802d013610fc9d38b8d086e025c2cb80ab1c5202cc18e85b6815702d426a86d728da02540f99429214602ac56340b5a4461354918409f805a427204dc097005a4234029809b013e10cc9f891a308fa3e2408581d3016a214c4e5409f80a602ec04b870c8137014c05d808d012e026c82085f71bb207c49b592a30e1a025c016821328da027c2cb82e9037a124428f88f72371026e0658053012e019c04d831d2af9026e28f908d019601ac30884190f561dac04b802d042e026c98f82fd0b2e4fc40de82ad2371019e846806b0c22147c20c87ab0ed610cc0888525111a404c10b80668223147c846852500d6184420c87a5249a10cc0888cf923050446035957d05fa085c04d40cb8196415a069c5970379032e04b80530176022c3cd8cd9017b0254386409b8c224c9a04bc02b1d0601f6046808b005a1aac846859700fa16f484e809720d60d6c0ab8013013616dc7f4815502f207fc7d282e705d6410485286df0dd2001484f831b0866032c82b8135042e2bf204dd06b213a165c18e8063037a001482b84e50dbe429458583db2a8d025e04680f9030a05fc0ab8fa51fd24f8c24080e080fb1aac114402d80563a0c016807d0136025c16486d7055a457c810835b04de13c40fe8a40812f01f404b809b85921b5c203800480fb02ec1e88435011a00b4164815d013601f47f4909f04720d3c099409b817602341e8815d086210d4016908d012e3fa483e909f00d2178c302809b0cde18c452387f902aa177204dc0bb00fa1c3204bd06b086a06a484f8f1520824e9c1ed92a480fb51b4022402d805a41ac016809b059202ec1e8865d00fa0ee405e810b093a025c07c816f0942477c17483ae812f0ee4069946d012d034e1dc8110817b00b404d82c901760f4432e8435011601f41dc80bd01a61cb42de8111869e2732069c3b928da0eeca2986b9064902f607c84ef02dd026e34885d480fb00b4015807d208213f421a825c80fb00b4015802f00fa427c11c906a80fb0b2421a822500fa230c66c809105f500b6164802b005e42340168435266e04ec04d80bd1695026e164813b086a00bc04d80bd822e02b60a9963a81370b2409d8435266e3aac035842f1d9e41043818117022a1da473080930eca4ce498f82fd1dbe0be409f40938be2493493a8cb107ed00b6846802d20820ee416480530176022c04684310ce20474049816f05fa0c64a14809b06ba41f482b909f058a00fc0c6933881370d4c28880978d96159435c8fca81270dbc1e8809102ae02a41ad942909ba0ba458a40538056)))) (q (q (ReplayFast.packedGroup 6 0x3a0a019c0570bbe000402a8037000e018408a81170096014c0198423025a4e347408e691cd639ec4218e1901fe1fe2030c0570bbe000402a8045086210ac030907b050e1f8422c903f1e02125c08587b9249a0fd41f881311f460bbc17390970dd60c12030c045011616f4215843100ae000402a83b9059201840858471040623b2030c6051316177c7aa828708b203bc24b87b90f7a49343ff83f507e218c409882391e7a0b9c18240578002015401b90a11d1242dc218842b2106424c3f0898b1e12042c7af4055814a0d9a01bc001010a012c211801d006e02941a14037810a00cc0008085022a045c04c800700a6028442182c913e100ce0008115022e026400380530142210c025809d025a01141dc82c900661a341e8836f006e006407b84fb273e12ac6e9837b2e2900de01082b728da001c05080e30b7a042417192f7148e0cc42c98227006d014e08b8001000e012c0968423066e045404c804507720b244f0868700a628fc03c828104f637a42de805528da0e1c0b5806d23ba037a02ac2c900a1014e00e8007108639ac01983011fce1afc7f8404b822a000402283b9059210ecb09834103764e4c92e89e1108600142488033a8da0e1a000c435085210bc00e80330002012c36390bf0d8a424a025c01d20f61b148424001803a3a247408e7f007a3a2c33986bf0bd211d42478001156500ce21a8115022e0264214801d085e001c050804b00663a247408e7f1cf617a434084970c4a1ee43db8e79249a19a41fa83f10262396c3b4942f1cd20bfc73e4033886a045408b8099000e02840258429003a10bc16480330d8e41ec829805f0d02088424b87b70cd203fc99c882b1fc900ce21a8117022a10bc2148032809710a400e8435022e04542178045059200f40258033a106417484980c3006608840358fab01121da439480ff1fdd012e00e845920f6414c02f8221006240f4025805320ce05ec0c08fe5095e3e82029cd4f285e054c7d0813b02ea3f9201ece8908b239fa01bcde5122228a2017c37707825b12016c67b0d0242fa011ce8f21161b1c86240119456018c94d40078022008c0ab84530122163436b802d078e001c0f48005053e0e3a003c01108a6008c0ab86d7000a001c00880910046055c016971308a601bc2288aab0aee00bc053883a805f0044011815708a6024408b822f0559001e008802d08a60244003802f019a074c343402f974e0a5c5b24007802200b42be84530046055c28a80910b1a13ec00383c701f22c2457e82ad12e500b600884530046055c36b852b012200b408383a3067100b6008802302ae114c03780910b1a00b4017857905d204ac13a88f71346317c05b80f2805f00b400884530046055c36b8091123a171c337802f022a03d410680f906b63b2cb6a9118805f02441178ae8805b0044229802302ae1b5c01685c701f20d6c8bb402d8022114c01181570dae15e41748264804702344c040118122008c1df8011020e1aac1d1802c8023004401182e9005e1aac58a402f80460efc017836f005b10440224011804600dc02a8011007a0b240168044807b014c011803d05d213bc048858d0d56277474b852518bd01560118053007a045c27780f1077e13c4017806f0122055c2d780df1936006c2b9836f08fe3a5a029c02309de03c4174805309e100de01184ef01e20ba4278803700a702ec04683a302ae16bc028c4910dae001201bc78909e2024401e8037168a3364987403d822e13bc0788789077e13c4037858d033a012ca2085af01be5474022891f243500de01b8221045a436a01bce9d042e3aca011c02f00460dbc05d8117006e055c062804b066e0454028876902a20b2428a806f0b1a011402995e506620c6402a803d097e015c0fc8fd880af02ec0ee89db0e0e27fc5824055a18a077445c40538046011401b802f0a9606742c6809106de02ec08b811501e201440e1876902ae012c062805324b20b940f1405386e2094cb5b86af2ba500de017802306de02ec08a811700a21da40e180f501e20b242a5806f012216341c08171008a0ea401b805504c2041c51d96b124d6014a02ac6890c7a06e2028c58b07860d6c028405383d2390c8644051805e008c1b780bb0592162c1e186d7022a038c04880f900a2552c00282210559014607c8e7c807b02ec1648423085212fa011c03d004601441ad83e280a3008c253858b007a042c07c835b03c241ac78e874b049a4592011c023007b23a40ab9521011a1c72011c3ad098a00bc2a3806f0122163401e815f061e01841ad80f90082021404695c5165211a408984c90396029c1bb96071c9a069c011842d0235010608a848b022d00f604886d7000a07a42e3829b055900be2228045008200bc008801f00de00f408b80df00de0eb40ce89230ac204940284041805e004400f806f007a045c06f83a9022a055c15c82b5007616341d6819d0aae15742268dbb03aa028c8ee85c30b96568c1df81c302464e2407c870d06c20074838802108ea3af4363913c807b00bc0088157003e111401d806f085610d4218801d007a113431d86d900821a1c4f0810b0922043c61d403d80de00f4028c01102ae0ae42c683ad033a162c278836d06fa0d6c2b096e9095254e201ec445007600440ab809126ae10d41d6819d09f203b406a402f807600bc0468262805f) (ReplayFast.packedGroup 6 0x251c45b896a808b10d49fb82d306750106000802b00de282c02283b9059201044d9815102b2012400083ad05b50116000899f000200ac037894700560eb42898044809700041d9849f1c410116000864314160112024c0010c86251c022c8551361010600083b90a2a00ac037803f92da0d4401b8001133d00ce00083b90a2a01bc4b6803302a20d4401ec99f006f00044a3800113fe26c2019c001075a07241e1821480570004019803700560e8c01e83a707ae0eec10a403d87460ee4000821500730f4c6f14037859200aa019c0010cf225b2015c001020a00841cc83a300561a14b5780330a2600e47ac8f611ebe1dc421684251ca21b1c7aa4033800200cc1cc83a32d5e146c1f289b31afe478c3c68001137623144cf403387320e8c505402b800200cc1cc83a30b2e041401096af0a36164c01b802b07ca120406880391eba06fc7a891e304461e34574834f118a4a844ec4039800203a41da402b80025abc08289b30056055474880011eba3d0411d82fb2c1100de00096af0a360d5c6ea838302520f944d9802b06a25a32019c00107320e8c4b840318002039a017c001005b0d6c07c82c28057291c58b8ced15d1009e000895a803b00041dc932f06ba053439683068027013441e4011800226c2004c355274a11b456a84cb0da25452003c3c124b64974160837f11650016210865e80075bbca56828a800300040018115022e0014742800700b601747f590590ed2018c0b94007800a000400480031d0a42b4363907f066e045c08a8099000e068c82185fd09aa004403b8ce302de05b41e0816a8023000c00088e5000a000400480031d0a42b4363907f0bfa50b410240058006000400288e5002205f41028fef002610fc7f3942f00be068c7ef4013800a000c008817d00123fbc3638fe50d0200044728117022a0264003807b084a04247f682710bbe08ec009939327123f8430092bd1a39004e02483e508a612042d380df029251047b940118006045c000800511ca012400481150132001c7448e690d02076473e801100f60424014811f00260f9422984810b4e037c0a482e71ee5004e03d800703764e2492e88b3060100460018001000a39a40ec8e7d00123a24340811711ca045404c85970732001c21f8e810b6e50bc03484e71cf21afc12c8a130d0a48c4050810706022d844848e52800b000c0048117022a00041cc8769008201dc47c80110306004c19b8005005610fc74084750bb63a2c0e693f08027000c0008041022e04543b488f90022060c00485950b2e00f42d98e7f0b6a12cc6174005800600040208117022a1da447c80110306001c0678005084a1b8c74340118006045408b8099000e338c000806300ee1da400485971cb63e74363822100ba3e8401883371f3600a42fe84d5005e05aa004c003022e0454000909d1d0605f40c18fe90ed23e92001c0010116000c0898009003a4274216909f002241ac0098fe902f23e942f0925d0902526c37490a480270074216909f000e033c2b5401182fe06147f4814b1f490026000839900220e8c505808b001200440dd803b0ac600041f285a70902001c00983990746000c08980a7004e149451188d71825009e0458009002206ec01d854d085a1a1c000839907460154213800320fe2d3483690ad050e2274141827d02c60d72008c001001210b402a808500222be41a8802d2726009c708402d87ca12042d38c410a4a065a008c0030116002421380010b2a16cc008842d00aa30ec23c88cb0622187c33181070ab209441de80952bc500467af8dbf1ea900260048011006600b423c8477212a424c34080010732041c05e8050805b00440168c4e80670044004800302260234000859709c616dc064814b0e8211dc03284150f4e1eec24a802d805a0152008c0090006044c000839900420e8c23c8477212a35546ab8685002200041cc90950d0a4244847800707460084001808b00663f9c9f18fa3030a0c141ae80630b7a00dc82a4033874605e40bf8fa3060a4d7c37490968013000c089800107323d7c7ab8cdf1eb63384340803300420e8c23a8f610d0a3d7400880391e82139c0bc800918d228a4374954e807300040018f5b0116001c0a893e31e7a06147a9835d00c616f47a88037844602aa008c437011a16542cb83e508a600ec24085b7037a14242d3944102961bd43678011007d00ce7ad8f57022602342cb8399006616dc064814b1ea6061479e40339eb6009c23a8f61246200149f086df26ea3d8a013c51f1889000e08580e3010a001c0138055000600cc1018427003a00e401b8b1504720114302804b08ea12543db929d08265674549404ba17e11747854045a12611747804037803a3ffc28080368073000c00080e30732001c01086870746004c7ff8593006e088c58b8c7715d100de77d845d20b900ce085802700060154000853718761a1c7ff8af31c224a6c11182390dd21dd4828400380aa000429b80e30732001c783909f216e117412d849718761ee401086870746004c39b8fff0b26000c82d8af31802087c113402da7e200b2013c42d0866042c046808b0002001c02c88750196505437391ee800300dc025800100aa01141dc805700663a1c0458431085616f4840909108b217a424b87b9249a0fd401c8f0702163d7423b846b0042009a025c01d0856)) (q (ReplayFast.packedGroup 6 0x5e005835b0d320d7200ac001075a14e428a800b016205442028007007d00360008003275610fa001c017001600741e2868500060064942922b01f20d6c0068979085a10a4229853b02e6013c00a401d8002000c006807b084a18d4005968325c609cc0f880588033000c006952112f1005e001800d0b3e25e2006c001000610b42128429000e002c1cc85950d0a16cc14689a701021a6c101926101b9000e010800d086a10bc001800f0d0a008c85440038002000c0068435000e0b24017842f077218d431986fd00165a0c95983b1028e28243e091f703e24bf402c400d8002001c00186350042002c1cc8685001a003caee9683256610e426a80d719120f04015400f8e721dc41b28f60801b0004003800307321a14010800b0a6e003439c87710b2202bc785400d80020e64342802100165774b41843904e6228400c40038c6a18cc37e80070042002c0ce800f001a1a14001835b06ba47dc00980cb002e0066000897d03321ac423a80191e6a096478b401984b6095c8844017800217b4adf84388007000c009c2c90065000e000800b001e03f4003857d0026000cb3f80168007001c007800b01fa15f40098003033a10e446c801784d2282c00a4013800217b4b2f80130871000e006868500160f141d686350c6648ac14580cb058e000c29c80158002001c06e83068007002c39680f910ca000a006c00b001a003c13f8285078a067400a835d043a0e64000843505790056000800b001e00341428399086a381c4b6400d873200041648515075a080400583c5033a18d431986fd000e0084058838b02a20d544d38a0b001a172401b91f512823084316899a801f148c005400d86ba1ae402240098002002c1e0939300120ec407582930e4900269c9800b0782281c97b86230ca5001e1ab8007007600b2003c00b06ae0034004800700764e4c92e93df0ea90026003800d001601fc20f8081083a0ca401683c104ce281a003c001001a00241ab800b06b60f040038081083a166c107400786b60d741d5800b001a0024037835700760f0400b8006801b0004004800b05be007400c800d005a00541ae83ab2b1e00d41d589a106ae0da4997800f01b207dc00f86fc806b000400a835d0756007400582df003200b41ab800d2b1e01bc97186771342549c06c86fd0c5e007e31a843a802f00041ab83b105f605b497a83190512007c0db824901b50056005801d13420b7c0168019001a0024037804d0092016c00a872d002e1f9417d816d03da014a00bc00100160064016806f0092016c00a89b300120d5c01a801680b701bc0cd83ab284e4bd42ff82f128910136005801d13420b7c01680b32676194c37e804d07561c64a31404d8002007400582df1342194c36980b3005a006400680090336005439681ef0d12013497b827d1a52016c98881ad10f5016e000830680a70004b768306809b0004037835700160ec40b692f524da1b54190404987c2281a01ac16d25ea0c8200cc00b078200b200bc06f00ae3fd2006c01d0732000400582df005a081c0048035003a26841ab819b07720034503826706ba166c1d58cd0801b0004004801d001a07dc00582df005a081c00c801700de066c1d888450f8e1b5431a818f281e0af201ac00100160b7c4d9800900de017401a835b01f2092a01ac00106ae081c2cd828a803b000416f89b3001201bc005805300b600ac21c843f07821a1402e80491bc200d410380832cc659cc00e404980020134201826c806b0004005806f00120b7c02d802b0782014c21f868500ba10e46f0805f035e00d495980130091017e00584ff028204e412780151912007202ec00107620bec11992f5035d016e00082df001201bc1ab800b077200b402e805b05f6208c02f8015076d017e00083570b36066c1d5858305e63d3c97a96fb1a1a239c3e3405d8002002400583570b36066c010835d0756160c09e85a5036a248c6ab8d5b0db611dc670405b8002002c01683c100120d5c2cd819b00b61cb41d594172b325de47a7405b80de00044d98fe300af0554013402d800226cc037802c80a7000416f89b3001201bc1ab819b0016588c42280530772166c2c080b903624c440d6892308120e240fe85a51fc5014e000806f2bba0b7c005802b0782014c342828f1b1a0dc4ac74053800201bc16f802b2bba00241ab800b171a01cc04780170daa1a9ca02402b800200aa024d32f06b90026000806f0016015c00495dd00b60b240f582b302ca10dc03983fd1b350026000800b03b6015c1f2835703360b2400495fd2a5a10fc220841d09260ff434380490bf6174423284df06d20d6c07c825512f9002602b806f0b3e0b241f2800b03b60d5c0cd86330c6a1a1437e80530092158402e843907fe0022024c55708010026000805707ca01bc0cd85d108ca142c90780090091017600082c907ca002c16a828d250a238c043405b8002015cb11805b084e01d4454847080b7000416486fb07ca12942e8806f0a16059456a931880af000400581db00de01564d980510002031a029d6912a2e07c2028c00112922594676896a80930d6c07c8100805f000401789b2808b000419940418002251a015c35b01f2091a005c001005601bc1d680410af615e426e83a307b20efc1d9959301520e6400d84110016052435c804505a225f44d3898f127e) (q (ReplayFast.packedGroup 5 0x1aa4325882d0e4214944c88d4512d90026000899f0002000c4dc8007078e269c004870d0c8e4312003c0050a720ee400089bb0002001c4be91db00820004a6889b0800f001c0018001054a26e2004c0011375001e000899f08a600044dd8001136600244d88007128e14448ed812908c225f2004c0050809001e1d08278800b000400280031371001600083e51366001400383d113760854a36851f132242741a486830d02062a003c001000a001c1dd80092c9a25f2004c001054625b2003c001075a256c1f2832313650016000800507ca26cc4cf8ced1375001600083ad12b5000e000800b000615a41d180050072002c00183a3077a006a002c10d0007000c003800f000a0024164845309021be431487f480130004002800f0026000c00589b3001a0044004843f08760ee400a820704120064a0b80b32ef2493c00e880b23ee0b2c00b401d8f820b2c17b4019800200440058015040e00140018013001e002421f83b908760f0400689b3000e0bec070816d05e255440b58017a61e014200ac0050006004c0078011001210fc1dc800d056e002c1e0800725ee0c9c17d80e10166493cb5e4011802600ba006c005001e004c001800d087e110400492852c521922006c00f000e0ee401840058002003c00980032c465774002884500220024006872d0669004600080132c46001442289b3001e03e40fe8fe2801b000400583c1282e351cacc93830d2a0392002c0012c46003c003800307ca0b2402595c5261601c4002800c801f000400980210016004422989b3002a588caee8845001e005c02b8fe8801f003c146401780020084009801108a60054aee9623108a26cc1888027002e11dc0aa8f40802f05547f3401580020054005835b07820d74001801704922a146b0823b12d9005e00080150026004422989b306b6000c0288949108608ec0aa83191fd9005600080130022114c4d9835d06b6002c6408c7f23ee031c028400fa726003a008c0010026005c008848100a9004600b8007002600540008485002203740578ef702aa26cc16483de802f00041ae835b0016323c49191f6802b00041ae800b06b60f0415b80070026005401d854d0a9647d40b4816105920cc400189a7026e005caee968301c223e200bc00101ba16544078029002e010c3b6401791f2011c10140158002001c00989b305f603844d38027128e0a4400840138002001c00583ad016210140a88a0b00260d6ca9089b30a3e00f2009c001002a001c005852d0a460eb42028a0b002e03744d380b1125e0dac45a80130205005e000800b01f60f140ce80070492005c4978e57075200949f686b525cd) (ReplayFast.packedGroup 1 0x142028001001226ec0038003017e51b40a789468007000400189bb000e269c4dc86471362)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35261 : (runProg 6 (evenMask 217) (s35261,get4 s35261 0) p35261).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [12] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6287 := (m.poolC false [10, 58] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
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
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h8 h12 h16 h24 h60 h63 h64 h76 h80 h84 h88 h100 h103 h104 h118 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35261 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3800,Z7323,(R u1 Z3 1)⟩,⟨Z959,(R (R Z5137 u63 63) u127 127),Z959,Z959⟩,⟨(R u100 Z1752 100),(R (R Z5724 u63 63) u127 127),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2575,(R Z6584 u118 118),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z130 65),(R Z4280 u84 84),(R (R Z7447 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z1191,(R Z5266 u126 126),Z1191,Z1191⟩,⟨Z1999,(R (R Z5972 u16 16) u80 80),Z1999,Z1999⟩,⟨(R u24 Z2856 24),(R (R Z6784 u16 16) u80 80),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4636 u103 103),Z7550,(R Z348 u103 103)⟩,⟨Z1369,(R Z5399 u84 84),Z1369,Z1369⟩,⟨Z2225,Z6160,Z2225,Z2225⟩,⟨(R Z3180 u64 64),(R (R Z6937 u16 16) u80 80),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z4818 u8 8) u103 103),(R Z7745 u104 104),(R u12 Z579 12)⟩,⟨(R u93 Z1494 93),Z5535,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2362 109),Z6362,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3570,Z7125,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3864,(R Z7375 u104 104),(R u65 Z29 65)⟩,⟨(R u24 Z995 24),(R Z5176 u126 126),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1817 u103 103),(R (R (R Z5752 u63 63) u126 126) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2614 113),(R (R Z6628 u64 64) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4340 u103 103),(R (R (R (R Z7463 u16 16) u80 80) u104 104) u118 118),(R u65 Z233 65)⟩,⟨(R u24 Z1212 24),(R Z5301 u126 126),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u109 Z2115 109),(R Z6010 u118 118),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2946,Z6804,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z441 65),(R Z4702 u126 126),Z7603,(R u65 Z441 65)⟩,⟨Z1402,(R (R Z5430 u63 63) u127 127),Z1402,Z1402⟩,⟨(R u60 Z2254 60),(R Z6214 u118 118),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3333,Z6989,Z3333,Z3333⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4869 u8 8),(R (R Z7798 u104 104) u118 118),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1510 29),(R Z5570 u126 126),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2457 u16 16),Z6410,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3641,(R (R Z7192 u16 16) u80 80),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3998 u8 8),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u65 Z62 65)⟩,⟨Z1042,(R Z5202 u84 84),Z1042,Z1042⟩,⟨(R (R u100 Z1870 100) u104 104),(R Z5819 u103 103),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R Z2731 u118 118),(R Z6680 u118 118),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z283,(R Z4462 u126 126),(R (R (R Z7480 u16 16) u80 80) u118 118),Z283⟩,⟨(R u93 Z1299 93),(R Z5328 u84 84),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2161,Z6058,Z2161,Z2161⟩,⟨(R u60 Z3002 60),Z6832,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z504,(R Z4757 u8 8),(R Z7692 u118 118),Z504⟩,⟨(R u12 Z1425 12),(R (R Z5463 u63 63) u127 127),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2306 45),Z6287,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3433,(R (R Z7053 u16 16) u80 80),Z3433,Z3433⟩⟩,⟨⟨Z750,(R Z5065 u103 103),Z7821,Z750⟩,⟨(R u93 Z1590 93),Z5620,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2506 113),Z6498,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3703,Z7254,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4164,(R (R Z7420 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z1127,Z5231,Z1127,Z1127⟩,⟨Z1948,(R (R (R Z5852 u63 63) u126 126) u127 127),Z1948,Z1948⟩,⟨Z2820,(R Z6756 u104 104),Z2820,Z2820⟩⟩,⟨⟨Z299,(R (R Z4552 u63 63) u127 127),(R Z7500 u64 64),Z299⟩,⟨Z1344,(R Z5367 u84 84),Z1344,Z1344⟩,⟨Z2188,(R (R Z6112 u16 16) u80 80),Z2188,Z2188⟩,⟨(R u60 Z3056 60),(R Z6860 u104 104),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z554,(R (R Z4786 u8 8) u84 84),(R (R Z7711 u64 64) u104 104),Z554⟩,⟨(R u29 Z1469 29),Z5495,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2328 109),(R (R Z6326 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3496,(R (R Z7078 u16 16) u80 80),Z3496,Z3496⟩⟩,⟨⟨Z904,Z5091,Z904,Z904⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5658,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2524 49),Z6544,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3758,(R (R Z7294 u16 16) u80 80),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3816,Z7344,(R u1 Z11 1)⟩,⟨Z980,Z5142,Z980,Z980⟩,⟨Z1758,(R (R Z5730 u103 103) u126 126),Z1758,Z1758⟩,⟨(R u49 Z2587 49),Z6596,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4306 u84 84) u126 126),(R (R Z7451 u16 16) u80 80),(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1195 u88 88),Z5281,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2033,Z5980,Z2033,Z2033⟩,⟨(R (R (R Z2890 u88 88) u104 104) u118 118),(R (R (R Z6788 u16 16) u80 80) u118 118),(R (R (R Z2890 u88 88) u104 104) u118 118),(R (R (R Z2890 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R Z352 u103 103),Z4651,(R Z7557 u118 118),(R Z352 u103 103)⟩,⟨Z1384,(R (R Z5406 u84 84) u126 126),Z1384,Z1384⟩,⟨Z2236,(R (R Z6175 u16 16) u80 80),Z2236,Z2236⟩,⟨Z3310,(R (R (R Z6941 u16 16) u80 80) u118 118),Z3310,Z3310⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R (R Z4825 u8 8) u63 63) u127 127),Z7752,(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1498 93),(R (R Z5541 u63 63) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2383 45),Z6378,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3589,(R Z7145 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,Z7380,(R u65 Z34 65)⟩,⟨Z999,(R (R Z5182 u63 63) u127 127),Z999,Z999⟩,⟨(R u100 Z1852 100),Z5796,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2626,Z6640,Z2626,Z2626⟩⟩,⟨⟨Z255,(R (R Z4367 u63 63) u127 127),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z255⟩,⟨(R u24 (R Z1222 u8 8) 24),(R (R Z5306 u63 63) u127 127),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u109 Z2128 109),Z6020,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z2958 60),Z6809,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z459,(R Z4714 u126 126),(R Z7608 u104 104),Z459⟩,⟨Z1409,Z5439,Z1409,Z1409⟩,⟨Z2269,Z6222,Z2269,Z2269⟩,⟨Z3351,(R Z7004 u118 118),Z3351,Z3351⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4879 u8 8) u103 103),(R (R Z7802 u64 64) u104 104),(R Z695 u16 16)⟩,⟨(R u93 Z1531 93),(R Z5579 u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6424,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3649,(R (R Z7196 u16 16) u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4027 u8 8),(R (R Z7407 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R u93 Z1070 93),Z5208,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1905 109),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2749,Z6696,Z2749,Z2749⟩⟩,⟨⟨Z287,(R (R Z4509 u63 63) u127 127),(R (R (R Z7485 u16 16) u64 64) u80 80),Z287⟩,⟨Z1321,(R Z5340 u84 84),Z1321,Z1321⟩,⟨Z2171,(R Z6072 u104 104),Z2171,Z2171⟩,⟨(R u60 Z3009 60),Z6836,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4768 u8 8) u84 84),Z7699,(R Z508 u76 76)⟩,⟨(R u60 (R u12 Z1429 12) 60),Z5476,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u109 Z2315 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3454,Z7061,Z3454,Z3454⟩⟩,⟨⟨(R Z773 u80 80),(R Z5075 u84 84),Z7830,(R Z773 u80 80)⟩,⟨(R u24 Z1611 24),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u113 Z2510 113),Z6510,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3710,(R Z7268 u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4184 u126 126),(R (R Z7435 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R (R Z1144 u88 88) u118 118),Z5240,(R (R Z1144 u88 88) u118 118),(R (R Z1144 u88 88) u118 118)⟩,⟨(R Z1972 u104 104),(R (R (R Z5862 u63 63) u126 126) u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R Z6764 u16 16) u80 80),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z320,Z4599,Z7516,Z320⟩,⟨Z1348,(R (R (R Z5372 u63 63) u84 84) u127 127),Z1348,Z1348⟩,⟨Z2199,Z6128,Z2199,Z2199⟩,⟨(R u60 Z3066 60),(R Z6873 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z558,(R (R Z4795 u8 8) u84 84),Z7716,Z558⟩,⟨(R u29 Z1477 29),(R Z5501 u126 126),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2332 45),(R (R Z6334 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3505,Z7084,Z3505,Z3505⟩⟩,⟨⟨Z926,(R (R Z5101 u63 63) u127 127),Z926,Z926⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5681 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2528 49),(R Z6552 u118 118),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3762,(R (R (R Z7299 u16 16) u80 80) u104 104),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,Z7351,(R u65 Z21 65)⟩,⟨(R Z985 u84 84),Z5158,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1783,(R Z5736 u126 126),Z1783,Z1783⟩,⟨(R u49 Z2591 49),(R Z6608 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z194,Z4314,(R (R Z7455 u16 16) u80 80),Z194⟩,⟨(R Z1199 u88 88),(R Z5286 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z2052 u8 8) u36 36),Z5992,(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨(R u49 Z2895 49),Z6793,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4668 u126 126),Z7579,(R (R Z402 u88 88) u104 104)⟩,⟨Z1390,(R (R (R Z5411 u63 63) u84 84) u127 127),Z1390,Z1390⟩,⟨Z2240,Z6184,Z2240,Z2240⟩,⟨(R (R Z3316 u124 124) u126 126),Z6948,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R (R Z4837 u8 8) u63 63) u127 127),(R Z7769 u104 104),(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1502 29),(R (R Z5558 u63 63) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2395 45),Z6386,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3616,(R Z7164 u118 118),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3878,(R Z7388 u118 118),(R u1 Z38 1)⟩,⟨Z1003,(R (R Z5189 u63 63) u127 127),Z1003,Z1003⟩,⟨(R u100 Z1859 100),(R (R Z5806 u63 63) u127 127),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2651 u36 36),(R Z6656 u118 118),(R Z2651 u36 36),(R Z2651 u36 36)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4417 u63 63) u127 127),(R (R Z7471 u16 16) u80 80),(R Z270 u8 8)⟩,⟨(R u24 (R Z1227 u8 8) 24),(R Z5313 u84 84),(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨Z2150,Z6030,Z2150,Z2150⟩,⟨Z2982,(R Z6813 u118 118),Z2982,Z2982⟩⟩,⟨⟨(R u12 Z474 12),(R (R (R Z4730 u63 63) u126 126) u127 127),Z7615,(R u12 Z474 12)⟩,⟨Z1413,(R Z5452 u126 126),Z1413,Z1413⟩,⟨(R (R Z2291 u76 76) u124 124),Z6244,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3359,(R Z7017 u118 118),Z3359,Z3359⟩⟩,⟨⟨(R Z719 u80 80),(R (R (R Z4888 u8 8) u63 63) u127 127),(R (R Z7807 u64 64) u104 104),(R Z719 u80 80)⟩,⟨(R u29 Z1554 29),Z5587,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6432 u118 118),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3680,(R (R Z7200 u16 16) u80 80),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4047 u8 8) u63 63) u127 127),(R (R Z7412 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R u93 Z1083 93),(R Z5214 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1925,(R (R (R (R Z5837 u63 63) u103 103) u126 126) u127 127),Z1925,Z1925⟩,⟨Z2755,(R (R Z6733 u16 16) u80 80),Z2755,Z2755⟩⟩,⟨⟨Z291,Z4519,Z7490,Z291⟩,⟨Z1329,(R (R Z5350 u84 84) u126 126),Z1329,Z1329⟩,⟨Z2178,Z6080,Z2178,Z2178⟩,⟨Z3045,(R Z6843 u118 118),Z3045,Z3045⟩⟩,⟨⟨Z512,(R Z4773 u8 8),Z7703,Z512⟩,⟨(R u60 (R u12 Z1433 12) 60),(R Z5481 u103 103),(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u109 Z2319 109),(R (R Z6312 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3460,(R (R Z7069 u16 16) u80 80),Z3460,Z3460⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5081 u84 84),(R Z7843 u118 118),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5642 u63 63) u127 127),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2514 113),Z6518,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3719,Z7275,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4194,(R (R (R Z7439 u16 16) u80 80) u118 118),(R u65 Z116 65)⟩,⟨Z1148,Z5247,Z1148,Z1148⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R (R Z5871 u63 63) u126 126) u127 127),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z2841,(R Z6771 u104 104),Z2841,Z2841⟩⟩,⟨⟨Z328,Z4608,Z7520,Z328⟩,⟨Z1354,(R (R Z5388 u84 84) u126 126),Z1354,Z1354⟩,⟨Z2209,(R Z6140 u104 104),Z2209,Z2209⟩,⟨(R (R u60 Z3074 60) u64 64),Z6879,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4802 u8 8),Z7721,(R Z562 u76 76)⟩,⟨(R u93 Z1486 93),(R (R (R Z5508 u63 63) u126 126) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2336 45),(R (R Z6340 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3531,(R Z7099 u104 104),Z3531,Z3531⟩⟩,⟨⟨(R Z932 u84 84),(R Z5113 u126 126),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1733 u36 36),(R (R Z5692 u63 63) u127 127),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2532 49),Z6564,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3767,(R (R Z7303 u16 16) u80 80),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3859,Z7364,(R u65 Z25 65)⟩,⟨Z991,(R Z5168 u103 103),Z991,Z991⟩,⟨(R Z1789 u36 36),(R Z5745 u126 126),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2604 113),(R Z6614 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4325,(R (R Z7459 u16 16) u80 80),(R u65 Z221 65)⟩,⟨(R u24 Z1205 24),Z5292,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2083,(R Z6000 u104 104),Z2083,Z2083⟩,⟨(R u113 Z2928 113),Z6800,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z406,Z4676,Z7586,Z406⟩,⟨Z1394,Z5420,Z1394,Z1394⟩,⟨(R u12 Z2246 12),(R Z6202 u104 104),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3320,Z6982,Z3320,Z3320⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4851 u8 8) u103 103),(R Z7782 u118 118),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1506 29),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2421 109),Z6394,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3632,Z7181,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3946,(R (R Z7398 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R u24 Z1007 24),(R Z5195 u84 84),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z5812 u126 126),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u49 Z2682 49),Z6668,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z276,Z4436,(R (R Z7476 u16 16) u80 80),Z276⟩,⟨(R u93 Z1286 93),(R Z5322 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2157,Z6046,Z2157,Z2157⟩,⟨(R (R Z2995 u124 124) u126 126),(R Z6817 u64 64),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z492,(R (R Z4752 u8 8) u84 84),Z7628,Z492⟩,⟨(R u60 Z1420 60),Z5458,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2302 45),(R Z6276 u118 118),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3375,(R (R Z7030 u64 64) u118 118),Z3375,Z3375⟩⟩,⟨⟨Z724,(R (R (R Z4900 u8 8) u63 63) u127 127),(R Z7813 u104 104),Z724⟩,⟨(R u29 Z1567 29),Z5603,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6444,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3690,(R Z7219 u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4146,(R (R Z7416 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R u24 Z1108 24),Z5224,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1936,(R Z5845 u126 126),Z1936,Z1936⟩,⟨Z2806,Z6748,Z2806,Z2806⟩⟩,⟨⟨Z295,(R Z4546 u126 126),(R Z7496 u118 118),Z295⟩,⟨Z1336,(R Z5358 u84 84),Z1336,Z1336⟩,⟨Z2184,Z6090,Z2184,Z2184⟩,⟨(R Z3049 u124 124),(R Z6856 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4782 u8 8) u126 126),(R (R Z7707 u104 104) u118 118),(R u12 Z522 12)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z5487 u63 63) u103 103) u127 127),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2323 109),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3489,(R (R (R Z7074 u16 16) u80 80) u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5086 u84 84) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5648 u126 126),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2519 113),Z6534,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3737,(R (R Z7286 u64 64) u118 118),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4251 u63 63) u127 127),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u65 Z126 65)⟩,⟨(R u24 Z1158 24),(R (R Z5257 u63 63) u127 127),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1987,Z5962,Z1987,Z1987⟩,⟨(R u24 Z2847 24),(R (R Z6779 u16 16) u80 80),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z334,(R Z4624 u103 103),Z7535,Z334⟩,⟨Z1358,(R (R Z5393 u84 84) u103 103),Z1358,Z1358⟩,⟨Z2219,(R Z6150 u118 118),Z2219,Z2219⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6932 u16 16) u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4809 u8 8),Z7730,(R u12 Z569 12)⟩,⟨(R u93 Z1490 93),Z5527,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2356 109),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3551,(R Z7120 u104 104),Z3551,Z3551⟩⟩,⟨⟨Z941,Z5122,Z941,Z941⟩,⟨Z1737,(R (R (R Z5707 u63 63) u126 126) u127 127),Z1737,Z1737⟩,⟨(R u113 Z2556 113),(R Z6572 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3793,Z7313,Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3810,(R Z7324 u104 104),(R u1 Z4 1)⟩,⟨Z960,Z5139,Z960,Z960⟩,⟨(R u100 Z1753 100),(R Z5725 u103 103),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2576 49),Z6586,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z139,(R (R Z4284 u84 84) u103 103),(R (R (R Z7448 u16 16) u80 80) u118 118),Z139⟩,⟨Z1192,(R (R Z5267 u63 63) u127 127),Z1192,Z1192⟩,⟨Z2001,Z5974,Z2001,Z2001⟩,⟨(R u24 Z2859 24),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4644 u103 103) u126 126),Z7553,(R Z349 u103 103)⟩,⟨Z1380,(R (R Z5401 u84 84) u126 126),Z1380,Z1380⟩,⟨Z2230,Z6164,Z2230,Z2230⟩,⟨(R Z3181 u64 64),(R (R (R Z6938 u16 16) u80 80) u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u12 Z580 12),(R Z4819 u8 8),(R Z7746 u104 104),(R u12 Z580 12)⟩,⟨(R u93 Z1495 93),Z5537,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2364 109),Z6366,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3572,(R Z7127 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,(R (R Z7376 u64 64) u104 104),(R u65 Z30 65)⟩,⟨(R u24 Z996 24),(R (R Z5177 u63 63) u127 127),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u100 Z1846 100),(R Z5792 u103 103),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2615 113),Z6632,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4356,(R (R (R Z7464 u16 16) u80 80) u104 104),(R u65 Z239 65)⟩,⟨(R u24 Z1214 24),(R (R Z5302 u63 63) u127 127),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u109 Z2116 109),(R Z6012 u118 118),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z2947 60),(R Z6805 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4704 u126 126),(R Z7605 u104 104),(R u65 Z446 65)⟩,⟨Z1406,Z5434,Z1406,Z1406⟩,⟨(R u12 Z2255 12),(R Z6216 u118 118),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3337,Z6994,Z3337,Z3337⟩⟩,⟨⟨Z671,(R Z4872 u8 8),(R Z7799 u104 104),Z671⟩,⟨(R u93 Z1527 93),(R (R Z5571 u63 63) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6412,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3642,(R (R Z7193 u16 16) u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4016 u8 8),(R (R Z7404 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R u29 Z1044 29),(R Z5203 u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1871,(R (R (R Z5822 u63 63) u103 103) u127 127),Z1871,Z1871⟩,⟨Z2742,(R Z6682 u118 118),Z2742,Z2742⟩⟩,⟨⟨Z284,(R (R Z4466 u63 63) u127 127),(R (R (R Z7481 u16 16) u80 80) u118 118),Z284⟩,⟨Z1304,(R Z5335 u84 84),Z1304,Z1304⟩,⟨Z2162,Z6062,Z2162,Z2162⟩,⟨(R u60 Z3003 60),Z6833,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z505,(R Z4761 u8 8),Z7694,Z505⟩,⟨(R u60 Z1426 60),(R Z5473 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2312 45),(R Z6292 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3434,Z7055,Z3434,Z3434⟩⟩,⟨⟨Z767,Z5067,(R Z7824 u118 118),Z767⟩,⟨(R u93 Z1591 93),Z5621,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2507 113),Z6500,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3704,Z7262,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4167,(R (R Z7421 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z1138,(R Z5233 u126 126),Z1138,Z1138⟩,⟨Z1957,(R (R Z5856 u63 63) u127 127),Z1957,Z1957⟩,⟨(R (R Z2834 u103 103) u127 127),Z6757,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z300,(R Z4592 u103 103),Z7512,Z300⟩,⟨Z1345,(R Z5368 u84 84),Z1345,Z1345⟩,⟨Z2189,Z6114,Z2189,Z2189⟩,⟨(R u60 Z3060 60),(R (R Z6862 u64 64) u104 104),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z555,(R (R Z4787 u8 8) u84 84),Z7712,Z555⟩,⟨(R u29 Z1471 29),(R Z5497 u126 126),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2329,(R (R Z6328 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3498,(R (R Z7079 u16 16) u80 80),Z3498,Z3498⟩⟩,⟨⟨Z906,Z5093,Z906,Z906⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5662 u63 63) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2525 49),Z6546,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3759,(R (R Z7296 u16 16) u80 80),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3817,(R Z7345 u104 104),(R u1 Z18 1)⟩,⟨Z981,Z5144,Z981,Z981⟩,⟨Z1763,(R (R (R Z5731 u63 63) u103 103) u127 127),Z1763,Z1763⟩,⟨(R u49 Z2588 49),(R Z6600 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u100 Z174 100),(R (R Z4308 u84 84) u126 126),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u100 Z174 100)⟩,⟨(R Z1196 u88 88),(R Z5283 u126 126),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2038,Z5986,Z2038,Z2038⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z6789 u16 16) u80 80),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z380,Z4652,(R Z7558 u118 118),Z380⟩,⟨Z1385,(R (R (R Z5407 u63 63) u84 84) u127 127),Z1385,Z1385⟩,⟨Z2237,(R (R Z6176 u16 16) u80 80),Z2237,Z2237⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R Z6942 u16 16) u80 80),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4827 u8 8),(R Z7758 u64 64),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1499 93),(R Z5551 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2384 45),Z6380,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3613,Z7156,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z35,Z3875,Z7381,Z35⟩,⟨(R u24 Z1000 24),Z5183,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u100 Z1853 100),Z5798,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2628,Z6644,Z2628,Z2628⟩⟩,⟨⟨Z256,(R (R Z4368 u63 63) u127 127),(R (R Z7468 u16 16) u80 80),Z256⟩,⟨(R u24 (R Z1224 u8 8) 24),(R Z5308 u126 126),(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨Z2133,Z6022,Z2133,Z2133⟩,⟨(R u60 Z2959 60),(R Z6810 u104 104),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u12 Z460 12),(R Z4716 u126 126),(R Z7610 u104 104),(R u12 Z460 12)⟩,⟨Z1410,(R Z5441 u126 126),Z1410,Z1410⟩,⟨(R u100 Z2270 100),(R (R Z6234 u16 16) u80 80),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3352,(R Z7009 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z696,(R (R (R Z4881 u8 8) u103 103) u126 126),(R (R Z7803 u104 104) u118 118),Z696⟩,⟨(R u93 Z1532 93),(R (R Z5580 u63 63) u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2467,Z6426,Z2467,Z2467⟩,⟨Z3651,(R (R (R Z7197 u16 16) u80 80) u118 118),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4042 u8 8) u126 126),(R (R Z7408 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R u93 Z1076 93),Z5209,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1906 109),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2750,Z6704,Z2750,Z2750⟩⟩,⟨⟨Z288,(R (R Z4510 u63 63) u127 127),(R (R Z7486 u16 16) u80 80),Z288⟩,⟨Z1322,(R Z5341 u84 84),Z1322,Z1322⟩,⟨Z2175,Z6074,Z2175,Z2175⟩,⟨Z3015,Z6837,Z3015,Z3015⟩⟩,⟨⟨(R Z509 u76 76),(R Z4769 u8 8),(R Z7700 u118 118),(R Z509 u76 76)⟩,⟨(R u12 Z1430 12),Z5477,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 Z2316 109),(R (R Z6300 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3455,Z7064,Z3455,Z3455⟩⟩,⟨⟨(R Z774 u80 80),(R Z5076 u84 84),(R Z7833 u118 118),(R Z774 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5633,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2511 113),Z6512,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3715,(R Z7269 u104 104),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4186 u63 63) u127 127),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u1 Z104 1)⟩,⟨(R (R Z1145 u88 88) u118 118),Z5241,(R (R Z1145 u88 88) u118 118),(R (R Z1145 u88 88) u118 118)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5864 u126 126),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R (R Z2838 u103 103) u127 127),Z6766,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R Z321 u8 8),Z4600,(R Z7517 u118 118),(R Z321 u8 8)⟩,⟨Z1349,(R Z5383 u84 84),Z1349,Z1349⟩,⟨Z2203,Z6132,Z2203,Z2203⟩,⟨(R u60 Z3067 60),(R Z6874 u118 118),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z559 u76 76),(R (R (R Z4797 u8 8) u84 84) u126 126),(R Z7718 u118 118),(R Z559 u76 76)⟩,⟨(R u29 Z1483 29),(R (R Z5502 u63 63) u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2333 45),(R (R Z6335 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3506,Z7086,Z3506,Z3506⟩⟩,⟨⟨Z927,Z5103,Z927,Z927⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5683 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2529 49),Z6554,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3763,(R (R Z7300 u16 16) u80 80),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3824,(R Z7354 u104 104),(R u65 Z22 65)⟩,⟨(R Z986 u84 84),(R Z5163 u126 126),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1786 u36 36),(R (R Z5737 u63 63) u127 127),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2600,(R (R Z6609 u104 104) u118 118),Z2600,Z2600⟩⟩,⟨⟨(R u1 Z195 1),Z4316,(R (R (R Z7456 u16 16) u80 80) u118 118),(R u1 Z195 1)⟩,⟨Z1200,(R Z5288 u103 103),Z1200,Z1200⟩,⟨(R (R Z2053 u8 8) u36 36),Z5994,(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨(R u49 Z2901 49),Z6795,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4670 u63 63) u127 127),Z7582,(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1391,(R (R Z5413 u84 84) u126 126),Z1391,Z1391⟩,⟨Z2241,Z6194,Z2241,Z2241⟩,⟨Z3317,Z6950,Z3317,Z3317⟩⟩,⟨⟨Z618,(R Z4838 u8 8),Z7776,Z618⟩,⟨(R u29 Z1503 29),(R Z5559 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2397 45),Z6388,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3618,(R (R Z7173 u16 16) u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3879,Z7392,(R u1 Z39 1)⟩,⟨Z1004,(R (R (R Z5192 u63 63) u126 126) u127 127),Z1004,Z1004⟩,⟨(R u100 Z1860 100),Z5807,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u100 Z2660 100),Z6658,(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨(R Z271 u8 8),(R (R Z4418 u63 63) u127 127),(R (R Z7472 u16 16) u80 80),(R Z271 u8 8)⟩,⟨(R u29 Z1255 29),(R Z5314 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2151,Z6034,Z2151,Z2151⟩,⟨Z2992,Z6814,Z2992,Z2992⟩⟩,⟨⟨(R u12 Z475 12),(R (R (R Z4731 u63 63) u126 126) u127 127),Z7616,(R u12 Z475 12)⟩,⟨(R u12 Z1416 12),(R (R Z5453 u63 63) u127 127),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2297 45),Z6254,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3370,Z7020,Z3370,Z3370⟩⟩,⟨⟨(R Z720 u80 80),(R (R (R Z4893 u8 8) u63 63) u127 127),(R (R Z7808 u104 104) u118 118),(R Z720 u80 80)⟩,⟨(R u29 Z1555 29),Z5593,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2484 u80 80),Z6436,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3682,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4048 u8 8) u63 63) u127 127),(R (R Z7413 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z1091,Z5218,Z1091,Z1091⟩,⟨Z1928,Z5839,Z1928,Z1928⟩,⟨Z2757,Z6735,Z2757,Z2757⟩⟩,⟨⟨Z292,(R Z4521 u103 103),Z7492,Z292⟩,⟨Z1330,(R (R (R Z5351 u63 63) u84 84) u127 127),Z1330,Z1330⟩,⟨Z2179,(R Z6082 u118 118),Z2179,Z2179⟩,⟨(R (R Z3046 u124 124) u127 127),Z6845,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u12 Z518 12),(R Z4775 u8 8),(R Z7704 u64 64),(R u12 Z518 12)⟩,⟨Z1440,(R Z5482 u103 103),Z1440,Z1440⟩,⟨(R u109 Z2320 109),(R (R Z6313 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3462,(R (R Z7071 u16 16) u80 80),Z3462,Z3462⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5082 u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1654 u88 88),Z5643,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2515 113),Z6520,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3722,Z7280,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4224 u103 103),(R (R Z7440 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R u24 Z1149 24),Z5249,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1982,Z5875,Z1982,Z1982⟩,⟨Z2843,Z6772,Z2843,Z2843⟩⟩,⟨⟨Z329,(R (R Z4618 u63 63) u127 127),Z7525,Z329⟩,⟨Z1355,(R (R (R Z5389 u63 63) u84 84) u127 127),Z1355,Z1355⟩,⟨Z2211,Z6144,Z2211,Z2211⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z6880 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4804 u8 8),(R Z7723 u118 118),(R Z563 u76 76)⟩,⟨(R u93 Z1487 93),Z5516,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2337 45),(R (R Z6342 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3545,Z7101,Z3545,Z3545⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z5114 u63 63) u127 127),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1734 u36 36),(R (R Z5697 u63 63) u127 127),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2550 113),(R Z6566 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3771,(R (R Z7305 u16 16) u80 80),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3860,Z7366,(R u65 Z26 65)⟩,⟨Z992,(R (R (R Z5171 u63 63) u103 103) u127 127),Z992,Z992⟩,⟨(R u100 Z1799 100),(R (R Z5746 u63 63) u127 127),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2605 113),(R Z6616 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4333,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z226 65)⟩,⟨(R u24 Z1206 24),(R Z5296 u126 126),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u45 Z2084 45),Z6004,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2933 113),(R Z6801 u118 118),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4689 u63 63) u127 127),(R Z7587 u64 64),(R u1 Z408 1)⟩,⟨Z1395,(R Z5423 u103 103),Z1395,Z1395⟩,⟨(R u60 Z2248 60),(R Z6204 u104 104),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3323,(R Z6984 u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4852 u8 8),Z7785,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1507 29),Z5566,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2433 u103 103) u127 127),(R Z6398 u64 64),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3633,(R (R Z7188 u16 16) u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3980 u8 8),(R (R Z7400 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R u24 Z1008 24),(R Z5196 u84 84),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z5813 u63 63) u127 127),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u113 Z2719 113),(R Z6674 u118 118),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z277,Z4442,(R (R Z7477 u16 16) u80 80),Z277⟩,⟨(R u93 Z1287 93),(R Z5323 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2158,Z6048,Z2158,Z2158⟩,⟨(R Z2996 u124 124),Z6829,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z495,(R Z4753 u8 8),(R Z7631 u64 64),Z495⟩,⟨(R u12 Z1421 12),Z5459,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u45 Z2303 45),Z6278,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3378,(R Z7035 u64 64),Z3378,Z3378⟩⟩,⟨⟨(R Z746 u16 16),(R (R (R (R Z4903 u8 8) u63 63) u126 126) u127 127),(R Z7815 u104 104),(R Z746 u16 16)⟩,⟨(R u93 Z1580 93),(R Z5606 u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2490 49),(R Z6448 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3691,Z7241,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4156,(R (R Z7417 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R u24 Z1111 24),Z5226,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1937,(R (R Z5846 u63 63) u127 127),Z1937,Z1937⟩,⟨(R Z2808 u63 63),(R (R Z6749 u16 16) u80 80),(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨Z296,(R (R Z4549 u63 63) u127 127),Z7497,Z296⟩,⟨Z1337,(R (R (R Z5362 u63 63) u84 84) u127 127),Z1337,Z1337⟩,⟨Z2185,Z6092,Z2185,Z2185⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z6857 u104 104),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z531,(R (R (R Z4783 u8 8) u63 63) u127 127),(R Z7708 u104 104),Z531⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z5489,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2324 109),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3491,(R (R Z7075 u16 16) u80 80),Z3491,Z3491⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5087 u63 63) u84 84) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5649 u63 63) u127 127),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2521 113),Z6536,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3738,(R Z7291 u64 64),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4252 u63 63) u127 127),(R (R Z7444 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z1186,Z5261,Z1186,Z1186⟩,⟨Z1993,Z5966,Z1993,Z1993⟩,⟨(R u24 Z2850 24),(R (R Z6780 u16 16) u80 80),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z340,(R Z4627 u103 103),Z7537,Z340⟩,⟨Z1359,(R (R (R (R Z5396 u63 63) u84 84) u103 103) u127 127),Z1359,Z1359⟩,⟨Z2222,(R Z6152 u118 118),Z2222,Z2222⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6933 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4811 u8 8) u126 126),(R Z7731 u64 64),(R u12 Z573 12)⟩,⟨(R u93 Z1491 93),Z5528,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2357 109),Z6350,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3560,Z7121,Z3560,Z3560⟩⟩,⟨⟨Z942,(R (R Z5126 u63 63) u127 127),Z942,Z942⟩,⟨(R u100 Z1749 100),(R Z5717 u103 103),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2557 113),Z6576,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3794,(R Z7315 u118 118),Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3811,Z7328,(R u1 Z6 1)⟩,⟨Z962,(R Z5140 u103 103),Z962,Z962⟩,⟨(R u100 Z1754 100),(R Z5726 u103 103),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u49 Z2578 49),Z6588,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z141,(R Z4288 u84 84),(R (R Z7449 u16 16) u80 80),Z141⟩,⟨Z1193,(R Z5277 u103 103),Z1193,Z1193⟩,⟨Z2003,Z5976,Z2003,Z2003⟩,⟨Z2871,(R (R Z6786 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨(R Z350 u103 103),(R (R (R Z4647 u63 63) u103 103) u127 127),Z7554,(R Z350 u103 103)⟩,⟨Z1381,(R (R (R Z5402 u63 63) u84 84) u127 127),Z1381,Z1381⟩,⟨Z2233,(R Z6168 u64 64),Z2233,Z2233⟩,⟨(R Z3182 u64 64),(R (R Z6939 u16 16) u80 80),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u12 Z581 12),(R Z4822 u8 8),(R (R Z7747 u64 64) u104 104),(R u12 Z581 12)⟩,⟨(R u93 Z1496 93),Z5538,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2381 u126 126),Z6368,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3578,Z7138,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,Z7377,(R u65 Z31 65)⟩,⟨Z997,Z5179,Z997,Z997⟩,⟨(R u100 Z1847 100),(R (R Z5794 u103 103) u126 126),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2616 113),(R Z6634 u118 118),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z244,(R Z4362 u126 126),(R (R (R Z7465 u16 16) u80 80) u104 104),Z244⟩,⟨(R u24 Z1216 24),Z5303,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u109 Z2121 109),Z6014,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2952,Z6807,Z2952,Z2952⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4707 u63 63) u127 127),(R Z7606 u104 104),(R u65 Z447 65)⟩,⟨Z1407,Z5436,Z1407,Z1407⟩,⟨(R u60 (R u12 Z2258 12) 60),Z6218,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨Z3339,Z6999,Z3339,Z3339⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4874 u8 8) u126 126),(R Z7800 u104 104),(R Z693 u16 16)⟩,⟨(R u93 Z1528 93),Z5573,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6416,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3644,(R (R (R Z7194 u16 16) u80 80) u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4020 u8 8) u103 103),(R (R Z7405 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R u29 Z1056 29),(R (R Z5206 u84 84) u126 126),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u45 Z1873 45),(R Z5824 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2743,(R (R Z6688 u64 64) u118 118),Z2743,Z2743⟩⟩,⟨⟨Z285,(R (R Z4467 u63 63) u127 127),(R (R (R (R Z7482 u16 16) u64 64) u80 80) u118 118),Z285⟩,⟨Z1307,(R Z5336 u84 84),Z1307,Z1307⟩,⟨Z2166,Z6064,Z2166,Z2166⟩,⟨(R u60 Z3007 60),(R Z6834 u118 118),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4766 u8 8) u126 126),(R Z7697 u104 104),(R Z506 u76 76)⟩,⟨(R u12 Z1427 12),Z5474,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2313 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3451,Z7057,Z3451,Z3451⟩⟩,⟨⟨(R Z771 u80 80),(R Z5071 u126 126),Z7828,(R Z771 u80 80)⟩,⟨(R u93 Z1593 93),(R Z5623 u126 126),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2508 113),(R Z6504 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3707,(R Z7265 u104 104),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4176,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u1 Z101 1)⟩,⟨(R Z1142 u88 88),(R (R Z5234 u63 63) u127 127),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1968,(R Z5858 u126 126),Z1968,Z1968⟩,⟨(R Z2835 u127 127),(R Z6759 u118 118),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z314,Z4595,Z7513,Z314⟩,⟨Z1346,(R Z5369 u84 84),Z1346,Z1346⟩,⟨Z2197,Z6120,Z2197,Z2197⟩,⟨(R u60 Z3061 60),(R Z6869 u118 118),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z556,(R (R Z4788 u8 8) u84 84),(R Z7713 u118 118),Z556⟩,⟨(R u29 Z1473 29),(R (R Z5498 u63 63) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2330 45),(R (R (R Z6330 u16 16) u80 80) u118 118),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3500,(R (R Z7080 u16 16) u80 80),Z3500,Z3500⟩⟩,⟨⟨Z907,Z5098,Z907,Z907⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5674,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2526 49),Z6548,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3760,(R (R Z7297 u16 16) u80 80),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3818,Z7346,(R u65 Z19 65)⟩,⟨(R Z983 u84 84),(R Z5146 u126 126),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1765,Z5733,Z1765,Z1765⟩,⟨(R u49 Z2589 49),(R Z6604 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u100 Z180 100),(R (R (R Z4310 u63 63) u84 84) u127 127),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u100 Z180 100)⟩,⟨(R Z1197 u88 88),(R (R Z5284 u63 63) u127 127),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2044,Z5988,Z2044,Z2044⟩,⟨(R (R (R Z2892 u88 88) u104 104) u118 118),(R (R Z6791 u16 16) u80 80),(R (R (R Z2892 u88 88) u104 104) u118 118),(R (R (R Z2892 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4656,Z7562,(R (R Z400 u80 80) u88 88)⟩,⟨Z1388,(R Z5408 u84 84),Z1388,Z1388⟩,⟨Z2238,Z6178,Z2238,Z2238⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R Z6944 u16 16) u80 80),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R u12 Z589 12),(R Z4831 u8 8),(R Z7760 u118 118),(R u12 Z589 12)⟩,⟨Z1500,Z5555,Z1500,Z1500⟩,⟨(R u45 Z2386 45),(R Z6382 u118 118),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3614,(R Z7157 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3876,Z7385,(R u1 Z36 1)⟩,⟨(R u24 Z1001 24),(R (R Z5186 u63 63) u127 127),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u100 Z1854 100),(R Z5800 u126 126),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u60 Z2637 60),Z6648,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z265,Z4370,(R (R (R Z7469 u16 16) u80 80) u118 118),Z265⟩,⟨(R u24 (R Z1225 u8 8) 24),(R (R Z5309 u63 63) u127 127),(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨Z2136,Z6024,Z2136,Z2136⟩,⟨(R u60 Z2962 60),Z6811,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4719 u63 63) u127 127),(R (R Z7611 u64 64) u104 104),(R u12 Z471 12)⟩,⟨Z1411,(R (R Z5442 u63 63) u127 127),Z1411,Z1411⟩,⟨(R u100 Z2273 100),(R (R Z6236 u16 16) u80 80),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3353,(R (R Z7011 u104 104) u118 118),Z3353,Z3353⟩⟩,⟨⟨Z714,(R (R (R (R Z4882 u8 8) u63 63) u103 103) u127 127),(R Z7804 u104 104),Z714⟩,⟨(R u93 Z1534 93),(R (R Z5583 u63 63) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2473,Z6428,Z2473,Z2473⟩,⟨Z3675,(R (R Z7198 u16 16) u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4044 u8 8) u126 126),(R (R Z7409 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R u93 Z1077 93),Z5211,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1920 u103 103),(R (R Z5833 u103 103) u126 126),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2751,Z6720,Z2751,Z2751⟩⟩,⟨⟨Z289,(R (R Z4511 u63 63) u127 127),(R (R (R Z7487 u16 16) u64 64) u80 80),Z289⟩,⟨Z1327,(R Z5345 u84 84),Z1327,Z1327⟩,⟨Z2176,Z6076,Z2176,Z2176⟩,⟨Z3019,(R Z6838 u64 64),Z3019,Z3019⟩⟩,⟨⟨Z510,(R Z4770 u8 8),Z7701,Z510⟩,⟨(R u60 Z1431 60),(R Z5479 u126 126),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2317 109),(R (R Z6309 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3456,Z7066,Z3456,Z3456⟩⟩,⟨⟨Z776,(R Z5077 u84 84),(R Z7834 u118 118),Z776⟩,⟨Z1639,(R Z5636 u126 126),Z1639,Z1639⟩,⟨(R u113 Z2512 113),(R Z6514 u118 118),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3716,(R Z7270 u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z113,(R (R Z4187 u63 63) u127 127),(R (R Z7437 u16 16) u80 80),Z113⟩,⟨(R Z1146 u118 118),(R Z5245 u126 126),(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R Z5865 u63 63) u127 127),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6768,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z323 u8 8),Z4602,Z7518,(R Z323 u8 8)⟩,⟨Z1352,(R Z5385 u84 84),Z1352,Z1352⟩,⟨Z2204,Z6136,Z2204,Z2204⟩,⟨(R u60 Z3068 60),(R Z6875 u118 118),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z560 u76 76),(R (R (R (R Z4798 u8 8) u63 63) u84 84) u127 127),Z7719,(R Z560 u76 76)⟩,⟨(R u93 Z1484 93),(R Z5504 u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2334 45),(R (R Z6336 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3512,Z7091,Z3512,Z3512⟩⟩,⟨⟨(R Z930 u84 84),Z5104,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2530 49),Z6556,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3764,(R (R Z7301 u16 16) u80 80),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,Z7360,(R u65 Z23 65)⟩,⟨Z988,(R (R Z5164 u63 63) u127 127),Z988,Z988⟩,⟨(R Z1787 u36 36),Z5739,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2602 113),(R (R Z6610 u104 104) u118 118),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4318,(R (R Z7457 u16 16) u80 80),(R u1 Z201 1)⟩,⟨(R u24 Z1202 24),(R (R Z5290 u103 103) u126 126),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R (R Z2055 u8 8) u36 36),Z5996,(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨(R u113 Z2921 113),Z6797,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4671 u63 63) u127 127),(R Z7583 u118 118),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1392,(R (R (R Z5414 u63 63) u84 84) u127 127),Z1392,Z1392⟩,⟨Z2242,Z6198,Z2242,Z2242⟩,⟨Z3318,Z6952,Z3318,Z3318⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4841 u8 8) u103 103),Z7780,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1504 29),(R Z5562 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2409 109),Z6390,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3619,Z7177,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,Z7393,(R u1 Z40 1)⟩,⟨Z1005,(R Z5193 u84 84),Z1005,Z1005⟩,⟨(R u100 Z1864 100),(R Z5809 u126 126),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u100 Z2666 100),Z6660,(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨(R Z273 u8 8),(R (R Z4419 u63 63) u127 127),(R (R (R Z7473 u16 16) u64 64) u80 80),(R Z273 u8 8)⟩,⟨Z1278,(R Z5316 u84 84),Z1278,Z1278⟩,⟨Z2152,Z6038,Z2152,Z2152⟩,⟨(R (R Z2993 u124 124) u126 126),Z6815,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z478,(R (R (R Z4732 u63 63) u126 126) u127 127),(R Z7618 u118 118),Z478⟩,⟨(R u60 Z1417 60),Z5455,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2298 45),Z6260,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3372,(R Z7027 u118 118),Z3372,Z3372⟩⟩,⟨⟨(R Z721 u80 80),(R (R (R Z4897 u8 8) u63 63) u127 127),(R (R Z7809 u104 104) u118 118),(R Z721 u80 80)⟩,⟨(R u29 Z1556 29),(R (R Z5597 u63 63) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6438,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3688,(R Z7210 u118 118),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z87,(R Z4126 u84 84),(R (R Z7414 u16 16) u80 80),Z87⟩,⟨Z1095,(R Z5220 u126 126),Z1095,Z1095⟩,⟨Z1930,(R Z5841 u126 126),Z1930,Z1930⟩,⟨Z2787,Z6737,Z2787,Z2787⟩⟩,⟨⟨Z293,Z4527,Z7494,Z293⟩,⟨Z1333,(R Z5352 u84 84),Z1333,Z1333⟩,⟨Z2182,(R Z6084 u118 118),Z2182,Z2182⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6847 u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4776 u8 8) u103 103),(R Z7705 u104 104),(R u12 Z519 12)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5484 u103 103),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2321 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3463,(R (R Z7072 u16 16) u80 80),Z3463,Z3463⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5083 u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1655 u80 80),(R Z5645 u126 126),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2516 113),Z6528,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3733,(R Z7282 u64 64),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4246 u126 126),(R (R Z7441 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R u24 Z1154 24),(R Z5250 u103 103),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1983,Z5954,Z1983,Z1983⟩,⟨(R u24 Z2844 24),(R Z6774 u118 118),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z331,(R (R Z4619 u63 63) u127 127),Z7532,Z331⟩,⟨Z1356,(R (R Z5391 u84 84) u103 103),Z1356,Z1356⟩,⟨Z2212,Z6148,Z2212,Z2212⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z6909 u104 104),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4805 u8 8) u103 103),(R Z7724 u118 118),(R u12 Z567 12)⟩,⟨(R u93 Z1488 93),(R (R Z5520 u63 63) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2338 45),(R (R Z6344 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3546,Z7103,Z3546,Z3546⟩⟩,⟨⟨Z934,Z5116,Z934,Z934⟩,⟨(R Z1735 u36 36),(R (R Z5701 u63 63) u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2551 113),(R Z6568 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3773,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3861,Z7368,(R u65 Z27 65)⟩,⟨Z993,Z5173,Z993,Z993⟩,⟨(R u100 Z1800 100),(R Z5748 u126 126),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2612 113),(R Z6620 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4334,(R (R (R Z7461 u16 16) u80 80) u104 104),(R u65 Z227 65)⟩,⟨(R u24 Z1208 24),(R (R Z5297 u63 63) u127 127),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2107,Z6006,Z2107,Z2107⟩,⟨(R u113 Z2934 113),Z6802,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4691 u63 63) u127 127),Z7591,(R u65 Z434 65)⟩,⟨Z1396,Z5426,Z1396,Z1396⟩,⟨(R u12 Z2249 12),Z6206,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3325,Z6985,Z3325,Z3325⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4855 u8 8),(R Z7788 u118 118),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1508 29),Z5567,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2435,Z6406,Z2435,Z2435⟩,⟨Z3635,(R (R Z7189 u16 16) u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3991 u8 8),(R (R Z7401 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z1009,(R Z5197 u84 84),Z1009,Z1009⟩,⟨(R u100 Z1868 100),(R (R (R Z5816 u63 63) u126 126) u127 127),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u113 Z2720 113),(R Z6676 u118 118),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z281,Z4443,(R (R (R Z7478 u16 16) u64 64) u80 80),Z281⟩,⟨(R u93 Z1292 93),(R (R Z5325 u84 84) u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2159,Z6050,Z2159,Z2159⟩,⟨(R (R Z2998 u124 124) u126 126),Z6830,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z502,(R Z4754 u8 8),Z7688,Z502⟩,⟨(R u60 Z1422 60),Z5460,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2304 45),Z6280,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3382,(R (R Z7038 u16 16) u80 80),Z3382,Z3382⟩⟩,⟨⟨(R Z747 u16 16),Z5061,(R (R Z7816 u64 64) u104 104),(R Z747 u16 16)⟩,⟨(R u93 Z1581 93),(R (R Z5607 u63 63) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2495 49),Z6494,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3694,Z7242,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4160 u103 103),(R (R (R Z7418 u16 16) u80 80) u118 118),(R u1 Z91 1)⟩,⟨Z1114,(R Z5227 u103 103),Z1114,Z1114⟩,⟨Z1940,(R Z5848 u126 126),Z1940,Z1940⟩,⟨Z2810,Z6750,Z2810,Z2810⟩⟩,⟨⟨Z297,(R (R Z4550 u63 63) u127 127),Z7498,Z297⟩,⟨Z1341,(R Z5364 u84 84),Z1341,Z1341⟩,⟨Z2186,Z6096,Z2186,Z2186⟩,⟨(R u60 Z3054 60),(R (R Z6858 u104 104) u118 118),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z550,(R (R Z4784 u8 8) u84 84),(R Z7709 u104 104),Z550⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R Z5492 u126 126),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2325 109),(R (R Z6321 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3493,(R (R Z7076 u16 16) u80 80),Z3493,Z3493⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5088,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1659,(R (R (R Z5652 u63 63) u126 126) u127 127),Z1659,Z1659⟩,⟨Z2522,(R Z6538 u104 104),Z2522,Z2522⟩,⟨Z3739,(R Z7292 u64 64),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4254 u84 84),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u65 Z128 65)⟩,⟨Z1187,Z5262,Z1187,Z1187⟩,⟨Z1996,Z5968,Z1996,Z1996⟩,⟨Z2852,(R (R Z6782 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z343,(R Z4628 u103 103),Z7546,Z343⟩,⟨Z1360,(R Z5397 u84 84),Z1360,Z1360⟩,⟨Z2223,Z6156,Z2223,Z2223⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6935 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u12 Z574 12),(R (R (R Z4812 u8 8) u63 63) u127 127),(R Z7732 u64 64),(R u12 Z574 12)⟩,⟨(R u93 Z1492 93),(R (R Z5531 u63 63) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2359 109),Z6352,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3564,(R Z7123 u118 118),Z3564,Z3564⟩⟩,⟨⟨Z943,Z5131,Z943,Z943⟩,⟨(R u100 Z1750 100),Z5721,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2558 113),Z6580,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3795,Z7317,Z3795,Z3795⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3813,Z7330,(R u1 Z8 1)⟩,⟨Z979,Z5141,Z979,Z979⟩,⟨Z1756,(R Z5728 u103 103),Z1756,Z1756⟩,⟨(R u49 Z2579 49),Z6592,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u12 Z149 12),(R Z4296 u84 84),(R (R Z7450 u16 16) u80 80),(R u12 Z149 12)⟩,⟨Z1194,Z5279,Z1194,Z1194⟩,⟨Z2032,Z5978,Z2032,Z2032⟩,⟨(R (R (R Z2889 u88 88) u104 104) u118 118),(R (R Z6787 u16 16) u80 80),(R (R (R Z2889 u88 88) u104 104) u118 118),(R (R (R Z2889 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R Z351 u103 103),(R (R (R Z4648 u63 63) u103 103) u127 127),(R Z7556 u64 64),(R Z351 u103 103)⟩,⟨Z1383,(R Z5404 u84 84),Z1383,Z1383⟩,⟨Z2235,(R (R Z6174 u16 16) u80 80),Z2235,Z2235⟩,⟨Z3183,(R (R Z6940 u16 16) u80 80),Z3183,Z3183⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z4824 u8 8) u126 126),(R Z7749 u118 118),(R u12 Z585 12)⟩,⟨(R u93 Z1497 93),(R Z5540 u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2382,Z6374,Z2382,Z2382⟩,⟨Z3579,Z7143,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3873,Z7379,(R u65 Z32 65)⟩,⟨Z998,(R Z5181 u126 126),Z998,Z998⟩,⟨(R u100 Z1848 100),(R (R (R Z5795 u63 63) u103 103) u127 127),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2617 113),(R Z6636 u118 118),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z247,(R (R Z4366 u63 63) u127 127),(R (R (R Z7466 u16 16) u80 80) u104 104),Z247⟩,⟨(R u24 Z1219 24),(R Z5305 u126 126),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u109 Z2122 109),Z6016,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2957 60),Z6808,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z455,(R (R Z4708 u63 63) u127 127),(R (R Z7607 u104 104) u118 118),Z455⟩,⟨Z1408,Z5438,Z1408,Z1408⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6220,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨Z3349,(R Z7000 u64 64),Z3349,Z3349⟩⟩,⟨⟨(R Z694 u16 16),(R (R (R Z4875 u8 8) u63 63) u127 127),(R Z7801 u104 104),(R Z694 u16 16)⟩,⟨(R u93 Z1529 93),(R (R Z5576 u63 63) u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6420 u104 104),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3645,(R (R Z7195 u16 16) u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4023 u8 8),(R (R (R Z7406 u16 16) u80 80) u118 118),(R u65 Z65 65)⟩,⟨Z1065,(R (R (R Z5207 u63 63) u84 84) u127 127),Z1065,Z1065⟩,⟨(R u45 Z1886 45),(R (R Z5826 u103 103) u126 126),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2748,Z6692,Z2748,Z2748⟩⟩,⟨⟨Z286,(R (R Z4468 u63 63) u127 127),(R (R Z7484 u16 16) u80 80),Z286⟩,⟨Z1311,(R (R (R Z5339 u63 63) u84 84) u127 127),Z1311,Z1311⟩,⟨Z2170,(R Z6070 u104 104),Z2170,Z2170⟩,⟨(R u60 Z3008 60),Z6835,(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨(R Z507 u76 76),(R (R (R Z4767 u8 8) u63 63) u127 127),Z7698,(R Z507 u76 76)⟩,⟨(R u60 Z1428 60),Z5475,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2314 109),(R (R Z6296 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3452,Z7059,Z3452,Z3452⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z5072 u63 63) u127 127),(R Z7829 u64 64),(R Z772 u80 80)⟩,⟨Z1606,(R (R Z5624 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u113 Z2509 113),Z6508,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3708,(R Z7266 u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4182 u126 126),(R (R Z7434 u16 16) u80 80),(R u1 Z102 1)⟩,⟨(R (R Z1143 u88 88) u118 118),(R Z5239 u103 103),(R (R Z1143 u88 88) u118 118),(R (R Z1143 u88 88) u118 118)⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z5859 u63 63) u127 127),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R Z2836 u103 103),Z6761,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z319,Z4596,Z7515,Z319⟩,⟨Z1347,(R (R Z5371 u84 84) u126 126),Z1347,Z1347⟩,⟨Z2198,Z6126,Z2198,Z2198⟩,⟨(R u60 Z3062 60),Z6871,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z557,(R (R Z4790 u8 8) u84 84),Z7715,Z557⟩,⟨(R u29 Z1476 29),Z5499,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2331 45),(R (R (R Z6332 u16 16) u80 80) u118 118),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3501,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3501,Z3501⟩⟩,⟨⟨Z908,(R Z5100 u126 126),Z908,Z908⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5679 u63 63) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2527 49),(R Z6550 u118 118),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3761,(R (R Z7298 u16 16) u80 80),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3821,Z7347,(R u65 Z20 65)⟩,⟨(R Z984 u84 84),(R (R Z5147 u63 63) u127 127),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1782,Z5734,Z1782,Z1782⟩,⟨(R u49 Z2590 49),(R Z6606 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4312 u63 63) u84 84) u127 127),(R (R Z7454 u16 16) u80 80),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1198 u88 88),(R Z5285 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2051 u36 36),Z5990,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2893,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4666 u126 126),(R Z7565 u64 64),(R (R Z401 u80 80) u104 104)⟩,⟨Z1389,(R (R Z5410 u84 84) u126 126),Z1389,Z1389⟩,⟨Z2239,Z6182,Z2239,Z2239⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R Z4836 u8 8) u126 126),(R (R Z7762 u64 64) u118 118),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1501 29),(R Z5557 u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2393 45),(R Z6384 u118 118),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3615,(R Z7158 u118 118),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3877,Z7386,(R u1 Z37 1)⟩,⟨(R u24 Z1002 24),(R Z5188 u126 126),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u100 Z1858 100),(R (R Z5801 u63 63) u127 127),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u60 Z2646 60),(R Z6654 u118 118),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z267,(R Z4414 u126 126),(R (R Z7470 u16 16) u80 80),Z267⟩,⟨(R u24 (R Z1226 u8 8) 24),(R (R (R Z5312 u63 63) u126 126) u127 127),(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨Z2145,(R Z6028 u64 64),Z2145,Z2145⟩,⟨Z2965,Z6812,Z2965,Z2965⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z4720 u63 63) u127 127),Z7612,(R u12 Z472 12)⟩,⟨Z1412,(R Z5446 u103 103),Z1412,Z1412⟩,⟨(R u100 Z2279 100),Z6238,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3357,(R (R Z7015 u64 64) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4887 u8 8) u126 126),(R Z7805 u104 104),(R Z718 u80 80)⟩,⟨Z1553,(R (R (R Z5586 u63 63) u126 126) u127 127),Z1553,Z1553⟩,⟨(R Z2482 u104 104),(R Z6430 u118 118),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3677,(R (R Z7199 u16 16) u80 80),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4046 u8 8) u63 63) u127 127),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z69 65)⟩,⟨(R u93 Z1082 93),Z5213,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1924,(R (R (R Z5834 u63 63) u103 103) u127 127),Z1924,Z1924⟩,⟨Z2754,(R Z6723 u104 104),Z2754,Z2754⟩⟩,⟨⟨Z290,(R (R Z4512 u63 63) u127 127),(R (R (R Z7488 u16 16) u64 64) u80 80),Z290⟩,⟨Z1328,(R Z5347 u84 84),Z1328,Z1328⟩,⟨Z2177,Z6078,Z2177,Z2177⟩,⟨Z3041,(R Z6840 u104 104),Z3041,Z3041⟩⟩,⟨⟨(R Z511 u76 76),(R Z4772 u8 8),Z7702,(R Z511 u76 76)⟩,⟨(R u60 (R u12 Z1432 12) 60),(R (R Z5480 u63 63) u127 127),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u109 Z2318 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3458,(R (R Z7068 u16 16) u80 80),Z3458,Z3458⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5079 u84 84),Z7840,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1645,(R (R Z5637 u63 63) u127 127),Z1645,Z1645⟩,⟨(R u113 Z2513 113),(R Z6516 u118 118),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3718,(R (R Z7271 u64 64) u104 104),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4188 u63 63) u127 127),(R (R Z7438 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R (R Z1147 u88 88) u118 118),(R (R Z5246 u63 63) u127 127),(R (R Z1147 u88 88) u118 118),(R (R Z1147 u88 88) u118 118)⟩,⟨(R Z1975 u118 118),(R (R (R Z5868 u63 63) u126 126) u127 127),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2840,Z6770,Z2840,Z2840⟩⟩,⟨⟨(R Z325 u8 8),Z4604,Z7519,(R Z325 u8 8)⟩,⟨Z1353,(R Z5386 u84 84),Z1353,Z1353⟩,⟨Z2205,(R Z6138 u104 104),Z2205,Z2205⟩,⟨(R u60 Z3072 60),(R (R Z6877 u64 64) u118 118),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4799 u8 8),Z7720,(R Z561 u76 76)⟩,⟨(R u93 Z1485 93),(R (R Z5505 u63 63) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2335 45),(R (R Z6338 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3524,Z7098,Z3524,Z3524⟩⟩,⟨⟨(R Z931 u84 84),(R Z5107 u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1712,(R Z5691 u126 126),Z1712,Z1712⟩,⟨(R u49 Z2531 49),Z6560,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3765,(R (R (R Z7302 u16 16) u80 80) u118 118),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3854,Z7363,(R u65 Z24 65)⟩,⟨(R u24 Z990 24),(R Z5166 u103 103),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1788 u36 36),(R (R Z5742 u63 63) u127 127),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2603 113),(R (R Z6612 u104 104) u118 118),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z218,Z4322,(R (R Z7458 u16 16) u80 80),Z218⟩,⟨(R u24 Z1203 24),(R (R (R Z5291 u63 63) u103 103) u127 127),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R (R Z2056 u8 8) u36 36),(R Z5998 u104 104),(R (R Z2056 u8 8) u36 36),(R (R Z2056 u8 8) u36 36)⟩,⟨(R u113 Z2927 113),Z6799,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z4672 u63 63) u127 127),Z7584,(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1393,(R (R (R (R Z5417 u63 63) u84 84) u126 126) u127 127),Z1393,Z1393⟩,⟨(R u60 Z2245 60),Z6200,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3319,Z6955,Z3319,Z3319⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4848 u8 8) u63 63) u127 127),(R Z7781 u64 64),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1505 29),(R (R Z5564 u103 103) u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2412 109),Z6392,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3620,(R Z7180 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3938,(R Z7397 u64 64),(R u1 Z41 1)⟩,⟨(R u24 Z1006 24),(R Z5194 u84 84),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R (R u100 Z1865 100) u104 104),(R (R Z5810 u63 63) u127 127),(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R (R Z2676 u84 84) u124 124),Z6664,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z275,(R (R Z4420 u63 63) u127 127),(R (R (R Z7474 u16 16) u80 80) u118 118),Z275⟩,⟨(R u93 Z1281 93),(R Z5318 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2156,(R (R Z6042 u16 16) u80 80),Z2156,Z2156⟩,⟨(R (R Z2994 u124 124) u126 126),Z6816,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z491,(R Z4751 u8 8),(R Z7622 u64 64),Z491⟩,⟨(R u12 Z1419 12),Z5457,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2299 45),(R Z6274 u118 118),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3373,(R Z7028 u118 118),Z3373,Z3373⟩⟩,⟨⟨Z722,(R (R Z4899 u8 8) u126 126),(R (R (R Z7811 u64 64) u104 104) u118 118),Z722⟩,⟨(R u29 Z1565 29),Z5601,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6440,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3689,Z7217,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z88,Z4130,(R (R (R Z7415 u16 16) u80 80) u104 104),Z88⟩,⟨(R u24 Z1107 24),(R (R Z5221 u63 63) u127 127),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1934,(R (R Z5842 u63 63) u127 127),Z1934,Z1934⟩,⟨Z2797,Z6742,Z2797,Z2797⟩⟩,⟨⟨Z294,Z4531,Z7495,Z294⟩,⟨Z1335,(R Z5357 u84 84),Z1335,Z1335⟩,⟨Z2183,Z6086,Z2183,Z2183⟩,⟨(R (R Z3048 u124 124) u127 127),Z6849,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u12 Z521 12),(R Z4777 u8 8),(R Z7706 u104 104),(R u12 Z521 12)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5486 u103 103) u126 126),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2322 109),(R (R Z6316 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3488,(R (R Z7073 u16 16) u80 80),Z3488,Z3488⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5084 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5646 u63 63) u127 127),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2518 113),(R Z6532 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3735,(R Z7284 u118 118),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4250 u63 63) u127 127),(R (R Z7442 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R u24 Z1155 24),Z5254,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1984,Z5960,Z1984,Z1984⟩,⟨Z2846,Z6776,Z2846,Z2846⟩⟩,⟨⟨Z332,(R (R Z4620 u63 63) u127 127),(R Z7534 u118 118),Z332⟩,⟨Z1357,(R (R Z5392 u84 84) u103 103),Z1357,Z1357⟩,⟨Z2214,(R Z6149 u118 118),Z2214,Z2214⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z6917 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4806 u8 8),Z7728,(R u12 Z568 12)⟩,⟨(R u93 Z1489 93),Z5526,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2339 45),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3547,Z7119,Z3547,Z3547⟩⟩,⟨⟨Z936,Z5118,Z936,Z936⟩,⟨(R Z1736 u36 36),(R (R Z5704 u63 63) u127 127),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2552 113),(R Z6570 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3784,Z7311,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3863,(R Z7370 u104 104),(R u65 Z28 65)⟩,⟨(R u24 Z994 24),Z5174,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u100 Z1801 100),(R (R Z5749 u63 63) u127 127),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u113 Z2613 113),(R Z6624 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4336,(R (R (R Z7462 u16 16) u80 80) u104 104),(R u65 Z232 65)⟩,⟨(R u24 Z1210 24),Z5299,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u109 Z2110 109),Z6008,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2942,Z6803,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4692 u63 63) u127 127),Z7601,(R u65 Z440 65)⟩,⟨Z1400,Z5427,Z1400,Z1400⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6210,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z3328,(R Z6987 u118 118),Z3328,Z3328⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4858 u8 8) u63 63) u127 127),(R Z7797 u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1509 29),Z5568,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2456 u64 64),Z6408,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3639,(R (R Z7191 u16 16) u80 80),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3992 u8 8),(R (R Z7402 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z1013,(R Z5199 u84 84),Z1013,Z1013⟩,⟨(R (R u100 Z1869 100) u104 104),(R Z5817 u103 103),(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R u113 Z2726 113),(R Z6678 u118 118),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z282,Z4454,(R (R (R Z7479 u16 16) u80 80) u118 118),Z282⟩,⟨(R u93 Z1293 93),(R (R (R Z5326 u63 63) u84 84) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2160,Z6052,Z2160,Z2160⟩,⟨Z2999,(R Z6831 u104 104),Z2999,Z2999⟩⟩,⟨⟨Z503,(R Z4755 u8 8),(R Z7689 u104 104),Z503⟩,⟨(R u60 (R u12 Z1423 12) 60),(R Z5462 u126 126),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u45 Z2305 45),Z6284,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3385,Z7050,Z3385,Z3385⟩⟩,⟨⟨(R Z748 u16 16),Z5062,Z7820,(R Z748 u16 16)⟩,⟨(R u93 Z1582 93),Z5618,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2505 49),Z6496,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3699,Z7245,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4163,(R (R Z7419 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z1120,Z5228,Z1120,Z1120⟩,⟨Z1943,(R (R Z5849 u63 63) u127 127),Z1943,Z1943⟩,⟨Z2817,Z6753,Z2817,Z2817⟩⟩,⟨⟨Z298,(R (R Z4551 u63 63) u127 127),Z7499,Z298⟩,⟨Z1343,(R Z5366 u84 84),Z1343,Z1343⟩,⟨Z2187,(R (R Z6110 u16 16) u80 80),Z2187,Z2187⟩,⟨(R u60 Z3055 60),(R Z6859 u104 104),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z551,(R (R Z4785 u8 8) u84 84),(R Z7710 u104 104),Z551⟩,⟨(R u29 Z1468 29),(R (R Z5493 u63 63) u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2326 109),(R (R Z6324 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3495,(R (R (R Z7077 u16 16) u80 80) u118 118),Z3495,Z3495⟩⟩,⟨⟨Z894,Z5090,Z894,Z894⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5657,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2523 49),(R Z6540 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3756,(R (R Z7293 u16 16) u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4262 u84 84),(R (R Z7446 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z1190,Z5264,Z1190,Z1190⟩,⟨Z1998,(R (R Z5970 u16 16) u80 80),Z1998,Z1998⟩,⟨(R u24 Z2853 24),(R (R Z6783 u16 16) u80 80),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z347,(R Z4633 u103 103),(R Z7547 u118 118),Z347⟩,⟨Z1368,(R Z5398 u84 84),Z1368,Z1368⟩,⟨Z2224,Z6158,Z2224,Z2224⟩,⟨(R Z3179 u64 64),(R (R Z6936 u16 16) u80 80),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u12 Z575 12),(R Z4815 u8 8),(R Z7741 u104 104),(R u12 Z575 12)⟩,⟨(R u93 Z1493 93),Z5533,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2360 109),Z6358,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3566,Z7124,Z3566,Z3566⟩⟩,⟨⟨Z958,(R Z5136 u126 126),Z958,Z958⟩,⟨(R u100 Z1751 100),(R Z5723 u126 126),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2574 u118 118),(R Z6582 u118 118),(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3799,Z7318,Z3799,Z3799⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35261 ok35261)
