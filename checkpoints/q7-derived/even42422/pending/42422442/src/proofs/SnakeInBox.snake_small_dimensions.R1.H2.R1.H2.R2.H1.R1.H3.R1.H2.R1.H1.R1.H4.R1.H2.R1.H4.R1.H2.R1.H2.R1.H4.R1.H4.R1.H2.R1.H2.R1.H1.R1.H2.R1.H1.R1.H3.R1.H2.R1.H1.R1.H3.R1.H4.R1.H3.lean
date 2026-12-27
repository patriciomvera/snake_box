import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s38369 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309863) (lf 108863999754296) (lf 57349)) (node (lf 10846892702916925472774) (lf 6420178585559972954128) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 98531217785703672605851654) (lf 9298167915131978907694) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1585320401323098192) (lf 140750642962500) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 1122313) (lf 3457393) (lf 7969885242734605287460) (lf 1122313)) (node (lf 130303739125901) (lf 9298077826646756917264) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886822541) (lf 1135030259721961550) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911047) (lf 6124958618387998687240) (lf 16040911047) (lf 16040911047))) (node (node (lf 96217938911367) (lf 1135014319085289502) (lf 7674737355146901635140) (lf 96217938911367)) (node (lf 134702591025301) (lf 954849988058923038) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327403610133) (lf 738675560569667598) (lf 64327403610133) (lf 64327403610133)) (node (lf 893009) (lf 7969930263337716285448) (lf 893009) (lf 893009))) (node (node (lf 10671546515) (lf 963869282075697204) (lf 9003056057440805912656) (lf 10671546515)) (node (lf 532541) (lf 810742496161595436) (lf 532541) (lf 532541)) (node (lf 123709622509781) (lf 747687708499165220) (lf 123709622509781) (lf 123709622509781)) (node (lf 9335178535360133824700) (lf 7969741115451901263886) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1335435) (lf 3178821) (lf 135253084520516) (lf 1335435)) (node (lf 22542605918217) (lf 756683907470262288) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333745223) (lf 8265060178308352278580) (lf 57730333745223) (lf 57730333745223)) (node (lf 106994141370981130044981282) (lf 140750777180230) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1006739467) (lf 3383707) (lf 7674728331454972461094) (lf 1006739467)) (node (lf 131403384938639) (lf 756691604051656734) (lf 131403384938639) (lf 131403384938639)) (node (lf 52232104501263) (lf 891797947497889800) (lf 52232104501263) (lf 52232104501263)) (node (lf 1925227) (lf 107761266884616) (lf 1925227) (lf 1925227))) (node (node (lf 5435957261) (lf 1008898681950724136) (lf 8707836088069808390212) (lf 5435957261)) (node (lf 16577405095) (lf 8264916056523206393896) (lf 16577405095) (lf 16577405095)) (node (lf 134704470204565) (lf 882790749048438804) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664576213) (lf 1153049057083326472) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 118759605059732) (lf 954870336271843392) (lf 9003074076237361938520) (lf 118759605059732)) (node (lf 4362592287) (lf 1135001672419442732) (lf 4362592287) (lf 4362592287)) (node (lf 1827027) (lf 1130512369261789222) (lf 1827027) (lf 1827027)) (node (lf 3227907) (lf 17181081620) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10000343173) (lf 3359055) (lf 17181573200) (lf 10000343173)) (node (lf 7046766601) (lf 7084333429808762830864) (lf 7046766601) (lf 7046766601)) (node (lf 5302214667) (lf 1135012667535720512) (lf 5302214667) (lf 5302214667)) (node (lf 1876069) (lf 1130533263338471512) (lf 1876069) (lf 1876069))) (node (node (lf 5167751181) (lf 89619861930000) (lf 1153052357631524902) (lf 5167751181)) (node (lf 385041) (lf 7084333437505344225310) (lf 385041) (lf 385041)) (node (lf 53331750412305) (lf 140747891343368) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104127639757) (lf 8781388844198808289288) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14161191059) (lf 918841537910636588) (lf 8560226107782356140102) (lf 14161191059)) (node (lf 12953526453) (lf 7527136365566029725736) (lf 12953526453) (lf 12953526453)) (node (lf 103367511432038939215151174) (lf 1130494776001740822) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781975) (lf 134149814779916) (lf 16577781975) (lf 16577781975))) (node (node (lf 855771350710796430) (lf 117653516124227) (lf 1153055660864077932) (lf 855771350710796430)) (node (lf 1153027620231151800) (lf 7084360467899201519662) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8389369941) (lf 140754334040102) (lf 8389369941) (lf 8389369941)) (node (lf 3178765) (lf 7674593214670058078230) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617368583) (lf 3473755) (lf 17181818990) (lf 2617368583)) (node (lf 1044936279962468488) (lf 864770298124697616) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100344827885064449117683724) (lf 112155421147208) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16443547845) (lf 1099009161364930670) (lf 16443547845) (lf 16443547845))) (node (node (lf 25840603766799) (lf 878297595452440606) (lf 8781587028970692018232) (lf 25840603766799)) (node (lf 1466515) (lf 7527136360068471586846) (lf 1466515) (lf 1466515)) (node (lf 123159329734800) (lf 936833944040112140) (lf 123159329734800) (lf 123159329734800)) (node (lf 7449731119) (lf 7674728314962298044424) (lf 7449731119) (lf 7449731119))) (node (node (lf 117110136283269) (lf 918841538044854318) (lf 1153049061244076102) (lf 117110136283269)) (node (lf 1548443) (lf 1134999473396236328) (lf 1548443) (lf 1548443)) (node (lf 9076798002144061571270) (lf 16845946950) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1693417238545760312) (lf 108861181181966) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 88255274414894044227608610) (lf 123151745400899) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 42336097181701) (lf 95662746697774) (lf 42336097181701) (lf 42336097181701)) (node (lf 6510338079) (lf 140754334187576) (lf 6510338079) (lf 6510338079)) (node (lf 3522845) (lf 129753378816036) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 548883) (lf 3195187) (lf 129754720993336) (lf 548883)) (node (lf 11745435815) (lf 7526983229984559317008) (lf 11745435815) (lf 11745435815)) (node (lf 126458200121538) (lf 7822284277342989189172) (lf 126458200121538) (lf 126458200121538)) (node (lf 123709890961617) (lf 972886381565771846) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 79791760605864921497911300) (lf 3449251) (lf 9002902910864219226148) (lf 79791760605864921497911300)) (node (lf 846771849111306380) (lf 1134986279256702992) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8707854109071898132620) (lf 698136016694919176) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15503777959) (lf 6124985639985762959368) (lf 15503777959) (lf 15503777959))) (node (node (lf 783713206245908618) (lf 783718697226534947) (lf 8781541999571487998020) (lf 783713206245908618)) (node (lf 9002857885867424759972) (lf 8265096195010743402526) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974708232082422267924) (lf 891797947900542990) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7986896979) (lf 9002947931467330224136) (lf 7986896979) (lf 7986896979))) (node (node (lf 10134659209) (lf 1008913530995081268) (lf 9003074071839315427408) (lf 10134659209)) (node (lf 8389107765) (lf 9297969755648862617644) (lf 8389107765) (lf 8389107765)) (node (lf 123159866687700) (lf 1130512369127571492) (lf 123159866687700) (lf 123159866687700)) (node (lf 1720439936224313406) (lf 8707800029585975410702) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 1089541) (lf 3293509) (lf 127556637229126) (lf 1089541)) (node (lf 7046766631) (lf 9297915697060171284496) (lf 7046766631) (lf 7046766631)) (node (lf 57729796874309) (lf 1008905279020580916) (lf 57729796874309) (lf 57729796874309)) (node (lf 1876163) (lf 1044949473161969744) (lf 1876163) (lf 1876163))) (node (node (lf 11476787339) (lf 3506559) (lf 7969885243834116915238) (lf 11476787339)) (node (lf 1071961176664260750) (lf 9297915704756752678942) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 100949364581849158054887438) (lf 972862740790706184) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 15906726091) (lf 127552476479496) (lf 15906726091) (lf 15906726091))) (node (node (lf 114908697059465) (lf 783720896249823267) (lf 8707908145663846449220) (lf 114908697059465)) (node (lf 16577257623) (lf 7527055300772736909352) (lf 16577257623) (lf 16577257623)) (node (lf 9002984002601856041108) (lf 936833944576983060) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664330421) (lf 9003083039456151584776) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1302683) (lf 1008913531800387648) (lf 1153052360986968152) (lf 1302683)) (node (lf 516127) (lf 8265060173910305767468) (lf 516127) (lf 516127)) (node (lf 1728715) (lf 1130522264866586662) (lf 1728715) (lf 1728715)) (node (lf 3350935) (lf 8707754996888236507156) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3342675) (lf 134154915053656) (lf 11074117765)) (node (lf 128104447402149) (lf 7822203192758487072784) (lf 128104447402149) (lf 128104447402149)) (node (lf 1053954476615417994) (lf 8265060184905422045248) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7315693637) (lf 1062977065811017832) (lf 7315693637) (lf 7315693637))) (node (node (lf 112711552835723) (lf 79170072240144) (lf 7969876246530466807864) (lf 112711552835723)) (node (lf 4362444817) (lf 7895990176750040891422) (lf 4362444817) (lf 4362444817)) (node (lf 6510223437) (lf 1130484879725854732) (lf 6510223437) (lf 6510223437)) (node (lf 139104127590573) (lf 7305658325498614562824) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1220629) (lf 1008900885470511148) (lf 9076734941847163109446) (lf 1220629)) (node (lf 1581241) (lf 8265006128515753967656) (lf 1581241) (lf 1581241)) (node (lf 119311441748167) (lf 936833944711200790) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986913337) (lf 7674737324360576057356) (lf 7986913337) (lf 7986913337))) (node (node (lf 8191210140077751713934) (lf 138546787188803) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140750441906360) (lf 7822230230848925761582) (lf 140750441906360) (lf 140750441906360)) (node (lf 1024093) (lf 1130512370469748792) (lf 1024093) (lf 1024093)) (node (lf 3244303) (lf 9002947939163911618582) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4765048839) (lf 3375457) (lf 6789149506826970382372) (lf 4765048839)) (node (lf 11611234443) (lf 7896071233846752313360) (lf 11611234443) (lf 11611234443)) (node (lf 114912724082829) (lf 123151745400904) (lf 114912724082829) (lf 114912724082829)) (node (lf 7047274567) (lf 140753461534830) (lf 7047274567) (lf 7047274567))) (node (node (lf 43432789794827) (lf 86866250981406) (lf 8707836081472738623544) (lf 43432789794827)) (node (lf 31339638464533) (lf 8265006123018195828766) (lf 31339638464533) (lf 31339638464533)) (node (lf 102158438002440724053245970) (lf 1062934733606715404) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 131407344877742) (lf 8781532959386884407304) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1252017190627065862) (lf 963877534318641198) (lf 9003083073541012045894) (lf 1252017190627065862)) (node (lf 1564827) (lf 6641611587432091074604) (lf 1564827) (lf 1564827)) (node (lf 9076798002144061472918) (lf 16846094424) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072701) (lf 129751902421006) (lf 2072701) (lf 2072701))) (node (node (lf 99517413531813) (lf 963886881576763476) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681115943859833552900) (lf 1135002771931070510) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 778319) (lf 1130517868833275972) (lf 778319) (lf 778319)) (node (lf 3490079) (lf 17181212708) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 17181376568) (lf 1204357)) (node (lf 127004935774343) (lf 8264852992934283558928) (lf 127004935774343) (lf 127004935774343)) (node (lf 1035945575395639430) (lf 918833285130944564) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9445746397716005191888) (lf 1062958374113345606) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 9731907719) (lf 3375485) (lf 8707908128071660404772) (lf 9731907719)) (node (lf 8707709974640019669132) (lf 9298122862643030704144) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232238784583) (lf 16845438984) (lf 52232238784583) (lf 52232238784583)) (node (lf 7047028777) (lf 8781316786604770230280) (lf 7047028777) (lf 7047028777))) (node (node (lf 9346855575561) (lf 810740296400142376) (lf 7969930296323065118788) (lf 9346855575561)) (node (lf 9002857885867424645268) (lf 6420241649148895789096) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470319301) (lf 1044920335231418382) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880275) (lf 8707836055084459556872) (lf 16577880275) (lf 16577880275))) (node (node (lf 14563860617) (lf 105564055601216) (lf 1153052360450097232) (lf 14563860617)) (node (lf 12953559221) (lf 7822284272944942678060) (lf 12953559221) (lf 12953559221)) (node (lf 778315) (lf 1098968479434702884) (lf 778315) (lf 778315)) (node (lf 141304157438144) (lf 9076870019049658892302) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 4630585349) (lf 3227975) (lf 135253218738246) (lf 4630585349)) (node (lf 3825541157) (lf 774698305577123856) (lf 3825541157) (lf 3825541157)) (node (lf 57729259970569) (lf 8265105214304626065460) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892547) (lf 1071971070926241872) (lf 1892547) (lf 1892547))) (node (node (lf 1155085) (lf 711647910458277904) (lf 7969930279830390702118) (lf 1155085)) (node (lf 4362461229) (lf 774706002158518302) (lf 4362461229) (lf 4362461229)) (node (lf 1712209) (lf 1062934733338279944) (lf 1712209) (lf 1712209)) (node (lf 9224444023324234301610) (lf 135249057988616) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114358941237388) (lf 810742501865848876) (lf 1153049061109858372) (lf 114358941237388)) (node (lf 1107986675349635222) (lf 8264925063722461151272) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 48934106587207) (lf 1130531059751780372) (lf 48934106587207) (lf 48934106587207)) (node (lf 1135041812513849524) (lf 6051171644292049518604) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 156136825323532) (lf 112163272884296) (lf 8781713156148537688168) (lf 156136825323532)) (node (lf 1564847) (lf 1008900880974069804) (lf 1564847) (lf 1564847)) (node (lf 1663131) (lf 1130533259983028262) (lf 1663131) (lf 1663131)) (node (lf 3514795) (lf 90170020102166) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221798021) (lf 3359063) (lf 130857453863016) (lf 13221798021)) (node (lf 101716168319113) (lf 7084360451406527102992) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928820162629) (lf 1008911876090347584) (lf 59928820162629) (lf 59928820162629)) (node (lf 6778560549) (lf 1099005862830047336) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552835717) (lf 1008885487810928656) (lf 7969885253729721565240) (lf 112711552835717)) (node (lf 532521) (lf 810734799177547806) (lf 532521) (lf 532521)) (node (lf 53331750363153) (lf 747682759690207244) (lf 53331750363153) (lf 53331750363153)) (node (lf 1135037413930598572) (lf 8707610875103090622472) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 5704425477) (lf 810743601377476654) (lf 8781623065464292442182) (lf 5704425477)) (node (lf 12416622761) (lf 954855485617012776) (lf 12416622761) (lf 12416622761)) (node (lf 122610110881943) (lf 1130537656955863062) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852597337) (lf 1153049057351761932) (lf 7852597337) (lf 7852597337))) (node (node (lf 417827) (lf 963882476215304259) (lf 417827) (lf 417827)) (node (lf 614467) (lf 864786790799114286) (lf 614467) (lf 614467)) (node (lf 14832804045) (lf 1044936279022436408) (lf 14832804045) (lf 14832804045)) (node (lf 3162391) (lf 8707908120375079010326) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13355786375) (lf 3490145) (lf 1153012775078117412) (lf 13355786375)) (node (lf 8633859947400709554314) (lf 79170072281104) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121510062301381) (lf 1135024762163740744) (lf 121510062301381) (lf 121510062301381)) (node (lf 7986798663) (lf 140753998405750) (lf 7986798663) (lf 7986798663))) (node (node (lf 81604190059559036492267526) (lf 107212987547678) (lf 8781695115361749106744) (lf 81604190059559036492267526)) (node (lf 64324987297813) (lf 954849988058873886) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309215443) (lf 1098963530625744908) (lf 16309215443) (lf 16309215443)) (node (lf 7449976937) (lf 7674737322161552801800) (lf 7449976937) (lf 7449976937))) (node (node (lf 1237139) (lf 1135002774548742190) (lf 1153056757825585222) (lf 1237139)) (node (lf 2056371) (lf 783720898397323308) (lf 2056371) (lf 2056371)) (node (lf 5973401685) (lf 15973179502) (lf 5973401685) (lf 5973401685)) (node (lf 14020088509751603462204) (lf 17181032462) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 99517413499013) (lf 1135023662652096579) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026937276964839618) (lf 963865983540903982) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15101321375) (lf 1130531062973005892) (lf 15101321375) (lf 15101321375)) (node (lf 3227941) (lf 114360350015526) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204359) (lf 3408193) (lf 127556503011396) (lf 1204359)) (node (lf 8486285992611741450374) (lf 6641584550441164013584) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 40136939708425) (lf 1135006070465953844) (lf 40136939708425) (lf 40136939708425)) (node (lf 1153045214564909264) (lf 1098987171132375110) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 92918464454789) (lf 3473789) (lf 1153051257985663012) (lf 92918464454789)) (node (lf 7449468967) (lf 6641584558137745408030) (lf 7449468967) (lf 7449468967)) (node (lf 61028197556295) (lf 828747552714588168) (lf 61028197556295) (lf 61028197556295)) (node (lf 128108541542568) (lf 8707538817509052563464) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 44531361898505) (lf 92369916067880) (lf 9002947964452679057476) (lf 44531361898505)) (node (lf 12819308711) (lf 7527046293573482151976) (lf 12819308711) (lf 12819308711)) (node (lf 134704738771141) (lf 1098963530759962638) (lf 134704738771141) (lf 134704738771141)) (node (lf 8389566549) (lf 8707908112678497615880) (lf 8389566549) (lf 8389566549))) (node (node (lf 14564139157) (lf 918841539252813888) (lf 9003056061838852423768) (lf 14564139157)) (node (lf 16980091061) (lf 918828887084433452) (lf 16980091061) (lf 16980091061)) (node (lf 1810643) (lf 828753601303609382) (lf 1810643) (lf 1810643)) (node (lf 3162371) (lf 107762072190996) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483200005) (lf 3375437) (lf 129756331606096) (lf 2483200005)) (node (lf 57728185999397) (lf 7895981161854204739600) (lf 57728185999397) (lf 57728185999397)) (node (lf 57730333745161) (lf 105558351347776) (lf 57730333745161) (lf 57730333745161)) (node (lf 1925283) (lf 1107999867945271376) (lf 1925283) (lf 1925283))) (node (node (lf 3020038157) (lf 878296495001272336) (lf 8560262118987189125158) (lf 3020038157)) (node (lf 3154452497) (lf 7895981169550786134046) (lf 3154452497) (lf 3154452497)) (node (lf 53331750412361) (lf 1098963530357309448) (lf 53331750412361) (lf 53331750412361)) (node (lf 8389501005) (lf 7305649318299359805448) (lf 8389501005) (lf 8389501005))) (node (node (lf 1543675923) (lf 94562832187427) (lf 1153052359644790852) (lf 1543675923)) (node (lf 35737953542185) (lf 7822230227550390878248) (lf 35737953542185) (lf 35737953542185)) (node (lf 65426915254295) (lf 1130537656821645332) (lf 65426915254295) (lf 65426915254295)) (node (lf 2023543) (lf 114358605185036) (lf 2023543) (lf 2023543))) (node (node (lf 1302559) (lf 13086867528) (lf 9076897090125446414440) (lf 1302559)) (node (lf 1441187619047702584) (lf 9298113870836938735660) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510321741) (lf 1130537658029604902) (lf 6510321741) (lf 6510321741)) (node (lf 3211529) (lf 127553416003606) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1543577607) (lf 3211609) (lf 134156257230956) (lf 1543577607)) (node (lf 828755251310133384) (lf 7822230214356251344912) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 51132458639373) (lf 9298113881832055013440) (lf 51132458639373) (lf 51132458639373)) (node (lf 15638241445) (lf 140754334580840) (lf 15638241445) (lf 15638241445))) (node (node (lf 918828891648401546) (lf 1134986279256612880) (lf 1153030368606601272) (lf 918828891648401546)) (node (lf 1466419) (lf 7896017198347805163550) (lf 1466419) (lf 1466419)) (node (lf 15034097868) (lf 882790748511567884) (lf 15034097868) (lf 15034097868)) (node (lf 1135037413527748780) (lf 7305739390291907379208) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 14295408787) (lf 878307492130979886) (lf 8707908146763358076998) (lf 14295408787)) (node (lf 1414164371881738282) (lf 7822338313941447966760) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 135804116164807) (lf 12349300792) (lf 135804116164807) (lf 135804116164807)) (node (lf 1693418338862825560) (lf 90169483231246) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 1466531) (lf 1135019269370642508) (lf 1466531) (lf 1466531)) (node (lf 1663171) (lf 7896071250339426730030) (lf 1663171) (lf 1663171)) (node (lf 1826911) (lf 1130534360702631992) (lf 1826911) (lf 1826911)) (node (lf 3375389) (lf 108862657576996) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208417415) (lf 3342691) (lf 7969876235535350530084) (lf 11208417415)) (node (lf 7315234853) (lf 1134986279256653840) (lf 7315234853) (lf 7315234853)) (node (lf 121510062301325) (lf 1135019264605536332) (lf 121510062301325) (lf 121510062301325)) (node (lf 16577798375) (lf 8707493781512778776584) (lf 16577798375) (lf 16577798375))) (node (node (lf 87420906365063) (lf 963877533244899358) (lf 1153051259327840312) (lf 87420906365063)) (node (lf 134702591025331) (lf 918821190637289502) (lf 134702591025331) (lf 134702591025331)) (node (lf 46734814781461) (lf 140747891376140) (lf 46734814781461) (lf 46734814781461)) (node (lf 909417) (lf 8781541966586139164680) (lf 909417) (lf 909417))) (node (node (lf 14429708439) (lf 98961281540148) (lf 9002983999846767853648) (lf 14429708439)) (node (lf 9224227824150015983770) (lf 9297942734051098345516) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510288981) (lf 16510050422) (lf 6510288981) (lf 6510288981)) (node (lf 9445872513900345131228) (lf 7969732108252646506510) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8412490009117514285188) (lf 1135030259721961539) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412670172895966150788) (lf 8265096203806836424750) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 12986944728738600517712) (lf 1098986071620747332) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162407) (lf 130853024677926) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 90119) (lf 3326247) (lf 114361557975096) (lf 90119)) (node (lf 88859811084653856798556166) (lf 6641539514444890226704) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821732469624815622) (lf 864790089333997620) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123710025179345) (lf 140754334285892) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 40134926016521) (lf 3482023) (lf 8560181053094384680996) (lf 40134926016521)) (node (lf 103915460010125) (lf 954842291477528592) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898132676) (lf 9298167936022699835476) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040911015) (lf 8707502788712033533960) (lf 16040911015) (lf 16040911015))) (node (node (lf 6420178585566483398790) (lf 774711497837576227) (lf 7969885260326791331908) (lf 6420178585566483398790)) (node (lf 134702859460757) (lf 963857187447881758) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327135043605) (lf 747682759824424974) (lf 64327135043605) (lf 64327135043605)) (node (lf 860241) (lf 8560226073697495678984) (lf 860241) (lf 860241))) (node (node (lf 118208171532435) (lf 963877534721294388) (lf 9076843033735778336848) (lf 118208171532435)) (node (lf 8389140541) (lf 7822230229749414133804) (lf 8389140541) (lf 8389140541)) (node (lf 14564384981) (lf 828752501791981604) (lf 14564384981) (lf 14564384981)) (node (lf 210014640652382) (lf 7674728318260832927758) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 1597579) (lf 3195205) (lf 17181474884) (lf 1597579)) (node (lf 57727112241189) (lf 7822176171160722800656) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933166964745) (lf 9298077846437966217268) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892581) (lf 140754334302278) (lf 1892581) (lf 1892581))) (node (node (lf 9597722763) (lf 3408255) (lf 8707745999584586399782) (lf 9597722763)) (node (lf 855780147877691534) (lf 7822176178857304195102) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 61028197523471) (lf 1130512367248523272) (lf 61028197523471) (lf 61028197523471)) (node (lf 7449976939) (lf 108860778528776) (lf 7449976939) (lf 7449976939))) (node (node (lf 5435957257) (lf 1008913530189774888) (lf 8781623064364780814404) (lf 5435957257)) (node (lf 16577405079) (lf 9297933724652820332584) (lf 16577405079) (lf 16577405079)) (node (lf 9003002018649834406084) (lf 1130511268542185492) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664576181) (lf 8781713103371979554824) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 972878684649324680) (lf 963877535526600768) (lf 1153051261475323992) (lf 972878684649324680)) (node (lf 532543) (lf 918828887218683948) (lf 532543) (lf 532543)) (node (lf 1827019) (lf 936839992360697894) (lf 1827019) (lf 1827019)) (node (lf 3260675) (lf 8707601874500905631764) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074084997) (lf 3408207) (lf 127557845188696) (lf 11074084997)) (node (lf 57728185999369) (lf 783705504831881232) (lf 57728185999369) (lf 57728185999369)) (node (lf 15772262603) (lf 918839882334961728) (lf 15772262603) (lf 15772262603)) (node (lf 7852597349) (lf 1130534362850115672) (lf 7852597349) (lf 7852597349))) (node (node (lf 81000834017446539126980612) (lf 107212047974416) (lf 1153055656166457382) (lf 81000834017446539126980612)) (node (lf 4362444841) (lf 783713201413275678) (lf 4362444841) (lf 4362444841)) (node (lf 5436465169) (lf 140754333794312) (lf 5436465169) (lf 5436465169)) (node (lf 139104127639725) (lf 9002749773083725561864) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12013723795) (lf 94563235029036) (lf 8707800060372300988486) (lf 12013723795)) (node (lf 12416622761) (lf 864783492666884136) (lf 12416622761) (lf 12416622761)) (node (lf 103367511432038939215151126) (lf 882790749182656534) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 135805928259798) (lf 135249326424076) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 999886538786652302) (lf 117660831105096) (lf 1153056760509939822) (lf 999886538786652302)) (node (lf 1153027620231151800) (lf 810743595270570030) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 761941) (lf 882806692436803640) (lf 761941) (lf 761941)) (node (lf 3195149) (lf 7305739397988488773654) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4764852231) (lf 3490139) (lf 135256305746036) (lf 4764852231)) (node (lf 1044936279962452104) (lf 7527136352371890192400) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 100344827939109294114947084) (lf 1008918473160097864) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16443547813) (lf 1130537662861443182) (lf 16443547813) (lf 16443547813))) (node (node (lf 43432789811215) (lf 878300893987373086) (lf 9002947957855609290808) (lf 43432789811215)) (node (lf 1990835) (lf 864777995108745246) (lf 1990835) (lf 1990835)) (node (lf 1728595) (lf 972862741059141644) (lf 1728595) (lf 1728595)) (node (lf 7449731119) (lf 7969876220142187741192) (lf 7449731119) (lf 7449731119))) (node (node (lf 954862087049461892) (lf 95668451000366) (lf 8781713137456840015942) (lf 954862087049461892)) (node (lf 2056381) (lf 8265096200508301541416) (lf 2056381) (lf 2056381)) (node (lf 8191327264458147414166) (lf 13959913552) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2072827) (lf 114358739402766) (lf 2072827) (lf 2072827))) (node (node (lf 88255274378863047984037892) (lf 123158389325902) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926090784102505085681668) (lf 954858784151896110) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6376054863) (lf 891820488761327684) (lf 6376054863) (lf 6376054863)) (node (lf 3359007) (lf 130852890460196) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424565) (lf 130854232637496) (lf 77978150488493595035746308)) (node (lf 96218610196615) (lf 711647911196475408) (lf 96218610196615) (lf 96218610196615)) (node (lf 117661100425350) (lf 7896071253637961613364) (lf 117661100425350) (lf 117661100425350)) (node (lf 141302345474265) (lf 1130522267014070342) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 9740205152082650513412) (lf 3539321) (lf 8560262117887677497380) (lf 9740205152082650513412)) (node (lf 1062952877763674276) (lf 8265096187314162008080) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8707854107422429315212) (lf 1130481580922486792) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1908841) (lf 7305577260705321746440) (lf 1908841) (lf 1908841))) (node (node (lf 783713206245908614) (lf 783718705078321192) (lf 9002902928456405270596) (lf 783713206245908614)) (node (lf 9002857885867424759956) (lf 9298113863140357341214) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400518164) (lf 1130512367651176462) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577896691) (lf 9076734907762302648328) (lf 16577896691) (lf 16577896691))) (node (node (lf 12416376981) (lf 1135006073083625524) (lf 1153051260938453072) (lf 12416376981)) (node (lf 499757) (lf 864785691287486508) (lf 499757) (lf 499757)) (node (lf 778333) (lf 1044925283906158628) (lf 778333) (lf 778333)) (node (lf 141304224555201) (lf 8781623034677966864398) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 872488965) (lf 3342661) (lf 129755660517446) (lf 872488965)) (node (lf 31338833174537) (lf 6420241635954756255760) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120437257) (lf 1135006070466002996) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876131) (lf 1130531063778312272) (lf 1876131) (lf 1876131))) (node (node (lf 13624270987) (lf 3539327) (lf 8560181054193896308774) (lf 13624270987)) (node (lf 1071961176664227982) (lf 6420241643651337650206) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100949364644900102929465358) (lf 1130522262853320712) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726059) (lf 129751499767816) (lf 15906726059) (lf 15906726059))) (node (node (lf 114908697043081) (lf 783720904101576748) (lf 8781695121958818873412) (lf 114908697043081)) (node (lf 855785096216887446) (lf 783718699374067752) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 9003002017000365523092) (lf 1130517865612050452) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 134705544077493) (lf 1153052355618258952) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1269907) (lf 1135012667535654947) (lf 9076897081329353392216) (lf 1269907)) (node (lf 1581247) (lf 9298077842039919706156) (lf 1581247) (lf 1581247)) (node (lf 2056403) (lf 1044926383417786406) (lf 2056403) (lf 2056403)) (node (lf 3416479) (lf 8707800032884510294036) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221601413) (lf 3391829) (lf 135254426697816) (lf 13221601413)) (node (lf 101716168335497) (lf 7895990169053459496976) (lf 101716168335497) (lf 101716168335497)) (node (lf 1679437) (lf 9298077853035035983936) (lf 1679437) (lf 1679437)) (node (lf 7315693605) (lf 1130533264412213352) (lf 7315693605) (lf 7315693605))) (node (node (lf 95117487743109) (lf 107212048023568) (lf 8707746009480191049784) (lf 95117487743109)) (node (lf 532525) (lf 8264925058224903012382) (lf 532525) (lf 532525)) (node (lf 53331750395921) (lf 698140415009931276) (lf 53331750395921) (lf 53331750395921)) (node (lf 130307497500845) (lf 7674593206973476683784) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3556941843) (lf 1008913530458210348) (lf 1153035867104346182) (lf 3556941843)) (node (lf 1515689) (lf 9298023796645367906344) (lf 1515689) (lf 1515689)) (node (lf 119311441748119) (lf 1130517865746268182) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986815065) (lf 8707800028486463782924) (lf 7986815065) (lf 7986815065))) (node (node (lf 303139) (lf 138551552344136) (lf 303139) (lf 303139)) (node (lf 1597507) (lf 7896017207143898185774) (lf 1597507) (lf 1597507)) (node (lf 15101305045) (lf 936849887965347896) (lf 15101305045) (lf 15101305045)) (node (lf 3260687) (lf 1153035863883120662) (lf 3260687) (lf 3260687)))) (node (node (node (lf 9597689991) (lf 3408225) (lf 7969741127546529169444) (lf 9597689991)) (node (lf 15772000427) (lf 8265006115321614434320) (lf 15772000427) (lf 15772000427)) (node (lf 130305886871749) (lf 138546787237960) (lf 130305886871749) (lf 130305886871749)) (node (lf 7047274535) (lf 140754334629998) (lf 7047274535) (lf 7047274535))) (node (node (lf 25840603750407) (lf 107212987498526) (lf 9002983986652628320312) (lf 25840603750407)) (node (lf 64325255864357) (lf 9298023791147809767454) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430150867) (lf 1130533258238197772) (lf 14430150867) (lf 14430150867)) (node (lf 16040935598) (lf 9002893888271801679880) (lf 16040935598) (lf 16040935598))) (node (node (lf 1252047976952643590) (lf 1008901980485435427) (lf 9076870049835984470086) (lf 1252047976952643590)) (node (lf 2056383) (lf 7084333445201925619756) (lf 2056383) (lf 2056383)) (node (lf 9076798001593970114710) (lf 15570526312) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1711436585663037500) (lf 130851414065166) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 95119098552453) (lf 1008922871206674499) (lf 95119098552453) (lf 95119098552453)) (node (lf 125908377247941) (lf 7822338317239982850094) (lf 125908377247941) (lf 125908377247941)) (node (lf 6375989279) (lf 972885282054144068) (lf 6375989279) (lf 6375989279)) (node (lf 3522847) (lf 101166210285606) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 108864805060676) (lf 1335429)) (node (lf 11745419399) (lf 9297870661063897497616) (lf 11745419399) (lf 11745419399)) (node (lf 44535120453701) (lf 98961281581108) (lf 44535120453701) (lf 44535120453701)) (node (lf 1013431976714764496) (lf 1130533262130511942) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 92918464454791) (lf 3391869) (lf 8781695104366632828964) (lf 92918464454791)) (node (lf 1062952877763625100) (lf 9298167898639304491024) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 61028331806791) (lf 738675560167014408) (lf 61028331806791) (lf 61028331806791)) (node (lf 7047028777) (lf 6124994647185017716744) (lf 7047028777) (lf 7047028777))) (node (node (lf 1140973581) (lf 878300894658461736) (lf 8560226106682844512324) (lf 1140973581)) (node (lf 12416606375) (lf 6641602578033813061672) (lf 12416606375) (lf 12416606375)) (node (lf 117112149942421) (lf 1130531059349127182) (lf 117112149942421) (lf 117112149942421)) (node (lf 9224480056519836713138) (lf 8781623031379431981064) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14564139159) (lf 105557948653632) (lf 1153055658985029712) (lf 14564139159)) (node (lf 12953559213) (lf 7896071249239915102252) (lf 12953559213) (lf 12953559213)) (node (lf 680011) (lf 1107975678689460260) (lf 680011) (lf 680011)) (node (lf 141304157438144) (lf 1153052356020912142) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 1409392645) (lf 3293511) (lf 17181491270) (lf 1409392645)) (node (lf 2751766537) (lf 7527046280379342618640) (lf 2751766537) (lf 2751766537)) (node (lf 57730333810761) (lf 9298122882434240004148) (lf 57730333810761) (lf 57730333810761)) (node (lf 1892515) (lf 1130534362313244752) (lf 1892515) (lf 1892515))) (node (node (lf 1140957195) (lf 756694357259911184) (lf 8707800042780114944038) (lf 1140957195)) (node (lf 3154485265) (lf 7527046288075924013086) (lf 3154485265) (lf 3154485265)) (node (lf 44535523156041) (lf 1130533257969762312) (lf 44535523156041) (lf 44535523156041)) (node (lf 1941613) (lf 17180983304) (lf 1941613) (lf 1941613))) (node (node (lf 114358941237384) (lf 878300894926897196) (lf 8781713136357328388164) (lf 114358941237384)) (node (lf 1107989974287171734) (lf 9297942731852075089960) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 48934106587159) (lf 1130533258775068692) (lf 48934106587159) (lf 48934106587159)) (node (lf 1103514964915290292) (lf 7969633027961332547596) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 156136825651220) (lf 5235081251) (lf 9003074085033454960744) (lf 156136825651220)) (node (lf 1564831) (lf 1135001672419491884) (lf 1564831) (lf 1564831)) (node (lf 9224371956932425629850) (lf 1071947981182058534) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3547567) (lf 108861718052886) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7231862348606289805445) (lf 3408215) (lf 134155988795496) (lf 7231862348606289805445)) (node (lf 128105521160357) (lf 810727102596153360) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535388872717) (lf 1135012667535769664) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906709733) (lf 1130537662458789992) (lf 15906709733) (lf 15906709733))) (node (node (lf 774698310208405636) (lf 1008885487811190800) (lf 8707755016679445807160) (lf 774698310208405636)) (node (lf 335889) (lf 7527082316872943042590) (lf 335889) (lf 335889)) (node (lf 5436416017) (lf 1130494775330652172) (lf 5436416017) (lf 5436416017)) (node (lf 1067481769849749676) (lf 8781397851398063046664) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5704687637) (lf 878300895061114926) (lf 9002983994349209714758) (lf 5704687637)) (node (lf 12953526441) (lf 963862685005971496) (lf 12953526441) (lf 12953526441)) (node (lf 135804250415303) (lf 11007123492) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852597305) (lf 1153051256375050252) (lf 7852597305) (lf 7852597305))) (node (node (lf 1351843) (lf 1008918477656555596) (lf 1351843) (lf 1351843)) (node (lf 680003) (lf 7527136368864564609070) (lf 680003) (lf 680003)) (node (lf 16980353237) (lf 1130531062167699512) (lf 16980353237) (lf 16980353237)) (node (lf 3211543) (lf 91270471270436) (lf 3211543) (lf 3211543)))) (node (node (node (lf 10134610055) (lf 3514795) (lf 8560118002699601379364) (lf 10134610055)) (node (lf 1417261) (lf 954842291477479440) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 1135030259721961544) (lf 130306155323589) (lf 130306155323589)) (node (lf 7986798631) (lf 140754334695542) (lf 7986798631) (lf 7986798631))) (node (node (lf 81605370723237347941498886) (lf 954849988058832926) (lf 9003056044246666379320) (lf 81605370723237347941498886)) (node (lf 93091568025198314593337380) (lf 963857187447832606) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134419) (lf 1130537656284774412) (lf 14430134419) (lf 14430134419)) (node (lf 7449976913) (lf 7969885227341442498568) (lf 7449976913) (lf 7449976913))) (node (node (lf 14429642899) (lf 98960878886964) (lf 8560262142076933308496) (lf 14429642899)) (node (lf 1400987) (lf 7822203208151649861676) (lf 1400987) (lf 1400987)) (node (lf 53332287348809) (lf 16846274670) (lf 53332287348809) (lf 53332287348809)) (node (lf 141304224719085) (lf 6125057700878335901710) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 125906229502117) (lf 1008923970718318659) (lf 125906229502117) (lf 125906229502117)) (node (lf 954875284410613892) (lf 1008901980485697582) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 14967038111) (lf 1062957274601717828) (lf 14967038111) (lf 14967038111)) (node (lf 3260709) (lf 118758396592166) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335431) (lf 3506497) (lf 129755526299716) (lf 1335431)) (node (lf 1384489) (lf 7084306408210998558736) (lf 1384489) (lf 1384489)) (node (lf 48933703852103) (lf 918833285265195060) (lf 48933703852103) (lf 48933703852103)) (node (lf 1153045214430691536) (lf 1130537660177088582) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 11342520453) (lf 3506557) (lf 1153052357497307172) (lf 11342520453)) (node (lf 7449468943) (lf 7084306415907579953182) (lf 7449468943) (lf 7449468943)) (node (lf 43435743043599) (lf 1130504670667014152) (lf 43435743043599) (lf 43435743043599)) (node (lf 128108541542568) (lf 90169080578056) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 5435957263) (lf 107213658587176) (lf 9076734940747651481668) (lf 5435957263)) (node (lf 12819308695) (lf 774711500119310376) (lf 12819308695) (lf 12819308695)) (node (lf 119311307415701) (lf 1107970730014720014) (lf 119311307415701) (lf 119311307415701)) (node (lf 8389566517) (lf 8781695088973470040072) (lf 8389566517) (lf 8389566517))) (node (node (lf 14564139145) (lf 105558351282211) (lf 9076843038133824847960) (lf 14564139145)) (node (lf 16980091053) (lf 94563235069996) (lf 16980091053) (lf 16980091053)) (node (lf 1810635) (lf 882796796832153638) (lf 1810635) (lf 1810635)) (node (lf 3187075) (lf 127553281785876) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630683653) (lf 3391821) (lf 130855843250256) (lf 4630683653)) (node (lf 57727112224777) (lf 8264916043329066860560) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485877768) (lf 954868679756546112) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990851) (lf 1130538760359821392) (lf 1990851) (lf 1990851))) (node (node (lf 5167521805) (lf 864780748316999696) (lf 8781623047872106397734) (lf 5167521805)) (node (lf 385065) (lf 8264916051025648255006) (lf 385065) (lf 385065)) (node (lf 5436465225) (lf 1130537656016338952) (lf 5436465225) (lf 5436465225)) (node (lf 8389500973) (lf 7969732104954111623176) (lf 8389500973) (lf 8389500973))) (node (node (lf 3422740499) (lf 94568939323436) (lf 9076897070334237114436) (lf 3422740499)) (node (lf 4362543157) (lf 7896017203845363302440) (lf 4362543157) (lf 4362543157)) (node (lf 65426781003847) (lf 140754333892628) (lf 65426781003847) (lf 65426781003847)) (node (lf 974963) (lf 118756651761676) (lf 974963) (lf 974963))) (node (node (lf 1288081174635470870) (lf 116553870278723) (lf 1153055660595642472) (lf 1288081174635470870)) (node (lf 141300197744825) (lf 8265105209906579554348) (lf 141300197744825) (lf 141300197744825)) (node (lf 8389402717) (lf 1107976778201088038) (lf 8389402717) (lf 8389402717)) (node (lf 3227913) (lf 135249997512726) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2617319431) (lf 3359067) (lf 135255768875116) (lf 2617319431)) (node (lf 1044936279962468516) (lf 7896017190651223769104) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 59928551661581) (lf 8265105220901695832128) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443613413) (lf 1071986464089030764) (lf 16443613413) (lf 16443613413))) (node (node (lf 918828891447050372) (lf 756694358199435294) (lf 7969930289725995352120) (lf 918828891447050372)) (node (lf 11289920812058490978322) (lf 8264952079822667284510) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 14027423888) (lf 1130511268005314572) (lf 14027423888) (lf 14027423888)) (node (lf 1957999) (lf 8560117987306438590472) (lf 1957999) (lf 1957999))) (node (node (lf 12147925125) (lf 95668450951214) (lf 8781695123058330501190) (lf 12147925125)) (node (lf 1564861) (lf 8265060171711282511912) (lf 1564861) (lf 1564861)) (node (lf 118211661586583) (lf 13154607172) (lf 118211661586583) (lf 118211661586583)) (node (lf 1693418338862825528) (lf 91268994875406) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1351717) (lf 116553870327875) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 8265006131814288850990) (lf 1728707) (lf 1728707)) (node (lf 6510338135) (lf 1098979474550980664) (lf 6510338135) (lf 6510338135)) (node (lf 3391773) (lf 114360215797796) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355901063) (lf 3285391) (lf 8560172045895129923620) (lf 13355901063)) (node (lf 7315234829) (lf 918813494055895056) (lf 7315234829) (lf 7315234829)) (node (lf 130306155323533) (lf 9298167931624653324364) (lf 130306155323533) (lf 130306155323533)) (node (lf 15638257863) (lf 5460875831733246869512) (lf 15638257863) (lf 15638257863))) (node (node (lf 96216999387271) (lf 1008893184392585246) (lf 9003083065844430651448) (lf 96216999387271)) (node (lf 134702322573477) (lf 7822338308443889827870) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327135158293) (lf 698140415144149006) (lf 64327135158293) (lf 64327135158293)) (node (lf 909393) (lf 9002902895471056437256) (lf 909393) (lf 909393))) (node (node (lf 1237127) (lf 107214463942708) (lf 9076770976141740277840) (lf 1237127)) (node (lf 1548349) (lf 7084360466799689891884) (lf 1548349) (lf 1548349)) (node (lf 5973385289) (lf 16846340214) (lf 5973385289) (lf 5973385289)) (node (lf 9445872513900345131196) (lf 8560027918612425900046) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8412526037914533249156) (lf 1135030264486920288) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630279) (lf 9298113871936450363438) (lf 1630279) (lf 1630279)) (node (lf 1585320401457348696) (lf 1130537660042870852) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3211559) (lf 135251071254566) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 548871) (lf 3244331) (lf 118759604551736) (lf 548871)) (node (lf 10847144904496058220550) (lf 7084261372214724771856) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 98531217821735768159698950) (lf 7527136372163099492404) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 141302345490649) (lf 936857584546742342) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 9740061023700435124228) (lf 3252619) (lf 8707755005684329529380) (lf 9740061023700435124228)) (node (lf 130304812884133) (lf 963849490866487312) (lf 130304812884133) (lf 130304812884133)) (node (lf 8117504253868195217548) (lf 9298167937122211463254) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577781959) (lf 9002650693891923230728) (lf 16577781959) (lf 16577781959))) (node (node (lf 711647915559436422) (lf 774711505823563816) (lf 8560181070686570725444) (lf 711647915559436422)) (node (lf 134702322458773) (lf 1008893184392675358) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632900) (lf 828747553117241358) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1657385143260479568) (lf 8707800026287440527368) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 10671546503) (lf 1008905279020367907) (lf 1153049061915164752) (lf 10671546503)) (node (lf 4094074925) (lf 7896017206044386557996) (lf 4094074925) (lf 4094074925)) (node (lf 15101272279) (lf 882795697320525860) (lf 15101272279) (lf 15101272279)) (node (lf 210014640521278) (lf 7969876223440722624526) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 1597587) (lf 3227973) (lf 114362497499206) (lf 1597587)) (node (lf 3825541159) (lf 7895963147455695224848) (lf 3825541159) (lf 3825541159)) (node (lf 57729259986953) (lf 954862082686828596) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925349) (lf 972891879123910736) (lf 1925349) (lf 1925349))) (node (node (lf 11476770955) (lf 3441023) (lf 8781532975879558823974) (lf 11476770955)) (node (lf 1071961176664260774) (lf 7895963155152276619294) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100949364644900102929465414) (lf 936833943771676680) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449960491) (lf 114358336749576) (lf 7449960491) (lf 7449960491))) (node (node (lf 79724190736521) (lf 1134999476013858856) (lf 9002983993249698086980) (lf 79724190736521)) (node (lf 16577355943) (lf 7084333443002902364200) (lf 16577355943) (lf 16577355943)) (node (lf 8117540287063797563540) (lf 891797948303196180) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104664461525) (lf 9003074032256896827400) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 118759605059720) (lf 1008911880586788928) (lf 9003083083436616695896) (lf 118759605059720)) (node (lf 4228243487) (lf 7822338316140471222316) (lf 4228243487) (lf 4228243487)) (node (lf 2056415) (lf 1130517866820010022) (lf 2056415) (lf 2056415)) (node (lf 3293443) (lf 7674728321559367811092) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221568645) (lf 3457359) (lf 129756868477016) (lf 13221568645)) (node (lf 101716168335525) (lf 7527055287578597376016) (lf 101716168335525) (lf 101716168335525)) (node (lf 13758980235) (lf 7822338327135587500096) (lf 13758980235) (lf 13758980235)) (node (lf 7047258181) (lf 1130537661385048152) (lf 7047258181) (lf 7047258181))) (node (node (lf 95117487743115) (lf 918813493921341456) (lf 7305793459875714990136) (lf 95117487743115)) (node (lf 3020234769) (lf 783713201815928862) (lf 3020234769) (lf 3020234769)) (node (lf 53331750395977) (lf 698136016963354636) (lf 53331750395977) (lf 53331750395977)) (node (lf 130307900154029) (lf 1153011673687425032) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14161207443) (lf 107213927071788) (lf 8781587036667273412678) (lf 14161207443)) (node (lf 1515701) (lf 7822284270745919422504) (lf 1515701) (lf 1515701)) (node (lf 103367511432038939215052822) (lf 1130511268676403222) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986913385) (lf 17181016076) (lf 7986913385) (lf 7986913385))) (node (node (lf 999903581552459926) (lf 123151745351747) (lf 1153056760912593012) (lf 999903581552459926)) (node (lf 140750441922748) (lf 7527082325669036064814) (lf 140750441922748) (lf 140750441922748)) (node (lf 8389369933) (lf 1130511270958104632) (lf 8389369933) (lf 8389369933)) (node (lf 3244301) (lf 7674728322658879438870) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617434119) (lf 3539291) (lf 17181868148) (lf 2617434119)) (node (lf 90068884478223274941366282) (lf 864770298527350800) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939109294114897932) (lf 1135019264605519944) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15369543845) (lf 1108016360619688046) (lf 15369543845) (lf 15369543845))) (node (node (lf 43433863553039) (lf 864777994370547742) (lf 9076734934150581715000) (lf 43433863553039)) (node (lf 1482805) (lf 7822284265248361283614) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 1044920335097200652) (lf 5839167571) (lf 5839167571)) (node (lf 16040935654) (lf 8560172030501967134728) (lf 16040935654) (lf 16040935654))) (node (node (lf 1237015) (lf 95662746656814) (lf 9003074066341757288518) (lf 1237015)) (node (lf 1564851) (lf 9298113868637915480104) (lf 1564851) (lf 1564851)) (node (lf 9076798002144061571222) (lf 16846028880) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056435) (lf 118756785979406) (lf 2056435) (lf 2056435))) (node (node (lf 88255274414891845003001860) (lf 138546787237955) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681079912863791333380) (lf 963865983540854830) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 778327) (lf 1130512371275055172) (lf 778327) (lf 778327)) (node (lf 3408159) (lf 134151425392676) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1106053) (lf 3522869) (lf 134152767569976) (lf 1106053)) (node (lf 11342766215) (lf 7822131135164449013776) (lf 11342766215) (lf 11342766215)) (node (lf 126457193447558) (lf 8265006135112823734324) (lf 126457193447558) (lf 126457193447558)) (node (lf 141302345474257) (lf 1044943975603830854) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 9740205152083120300038) (lf 3187075) (lf 8707836070477622345764) (lf 9740205152083120300038)) (node (lf 1062944631225090188) (lf 9298113855443775946768) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854109071898083468) (lf 698139315229851656) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 860233) (lf 7674512142180183867400) (lf 860233) (lf 860233))) (node (node (lf 783713206178758790) (lf 810740295393411107) (lf 9076689904751377694788) (lf 783713206178758790)) (node (lf 9002839869819446395028) (lf 9298122870339612098590) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311307530437) (lf 936833944174329870) (lf 119311307530437) (lf 119311307530437)) (node (lf 16443662547) (lf 1153035862943596552) (lf 16443662547) (lf 16443662547))) (node (node (lf 14563860629) (lf 1135014320561684532) (lf 9003083079038570184784) (lf 14563860629)) (node (lf 8389107757) (lf 7527136367765052981292) (lf 8389107757) (lf 8389107757)) (node (lf 761939) (lf 1062939682415673380) (lf 761939) (lf 761939)) (node (lf 17249042656) (lf 1153040261392826382) (lf 17249042656) (lf 17249042656)))) (node (node (node (lf 1409359877) (lf 3162439) (lf 130855172161606) (lf 1409359877)) (node (lf 57728185999399) (lf 6641602564839673528336) (lf 57728185999399) (lf 57728185999399)) (node (lf 57730333745221) (lf 8265096207105371308084) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925351) (lf 1062963871671484496) (lf 1925351) (lf 1925351))) (node (node (lf 13624500363) (lf 107214061027363) (lf 8707755006783841157158) (lf 13624500363)) (node (lf 8781505959233624260750) (lf 6641602572536254922782) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644900102929432590) (lf 1044920334828765192) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943819) (lf 130851011411976) (lf 16040943819) (lf 16040943819))) (node (node (lf 79724123619464) (lf 878297596391964716) (lf 9003056050843736145988) (lf 79724123619464)) (node (lf 1107989974287270054) (lf 7822203205952626606120) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 9003002018649834291348) (lf 1130522263658627092) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1135041812513980628) (lf 1153056753664835592) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1269899) (lf 112155286896675) (lf 1153055659521900632) (lf 1269899)) (node (lf 12953575599) (lf 954857684640317484) (lf 12953575599) (lf 12953575599)) (node (lf 1728667) (lf 1130531060959739942) (lf 1728667) (lf 1728667)) (node (lf 3449251) (lf 1153035863748902932) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074183301) (lf 3424597) (lf 17181638744) (lf 11074183301)) (node (lf 128105521160359) (lf 8264925050528321617936) (lf 128105521160359) (lf 128105521160359)) (node (lf 42336231399437) (lf 954868679756595264) (lf 42336231399437) (lf 42336231399437)) (node (lf 7852564549) (lf 1071984265065775208) (lf 7852564549) (lf 7852564549))) (node (node (lf 112709673787525) (lf 954842291477438480) (lf 1153029269094957112) (lf 112709673787525)) (node (lf 368657) (lf 9297942726354516951070) (lf 368657) (lf 368657)) (node (lf 5436448785) (lf 10403020812) (lf 5436448785) (lf 5436448785)) (node (lf 139104127393965) (lf 7969741112153366380552) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5704425491) (lf 1135001675037114412) (lf 8560262136579375169606) (lf 5704425491)) (node (lf 106115288703145) (lf 918826688061177896) (lf 106115288703145) (lf 106115288703145)) (node (lf 122610110881991) (lf 1044920335768289302) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986815033) (lf 9076734909961325903884) (lf 7986815033) (lf 7986815033))) (node (node (lf 319523) (lf 112155421147203) (lf 319523) (lf 319523)) (node (lf 565315) (lf 8264952088618760306734) (lf 565315) (lf 565315)) (node (lf 15101305037) (lf 1130517868027969592) (lf 15101305037) (lf 15101305037)) (node (lf 3178773) (lf 8707836062781040951318) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10134560903) (lf 3440993) (lf 8560036937906308562980) (lf 10134560903)) (node (lf 11745452171) (lf 9298023783451228373008) (lf 11745452171) (lf 11745452171)) (node (lf 112713566560397) (lf 963886874261880904) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927751) (lf 1130538762775740532) (lf 7449927751) (lf 7449927751))) (node (node (lf 43432789794823) (lf 918821190502998046) (lf 9076770962947600744504) (lf 43432789794823)) (node (lf 64325255864341) (lf 918821190503039006) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309199059) (lf 1071941932861472780) (lf 16309199059) (lf 16309199059)) (node (lf 16040902830) (lf 9076680864566774104072) (lf 16040902830) (lf 16040902830))) (node (node (lf 1252047977422446598) (lf 1008901980485607470) (lf 1153052359779008582) (lf 1252047977422446598)) (node (lf 1466539) (lf 783720897994670124) (lf 1466539) (lf 1466539)) (node (lf 1777753) (lf 16846225512) (lf 1777753) (lf 1777753)) (node (lf 1711436585662906428) (lf 134149948997646) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 125905692598437) (lf 1008922877850550356) (lf 125905692598437) (lf 125905692598437)) (node (lf 117111747289221) (lf 8265060175009817395246) (lf 117111747289221) (lf 117111747289221)) (node (lf 778271) (lf 1130522266879852612) (lf 778271) (lf 778271)) (node (lf 3178789) (lf 107763280150566) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 114362363281476) (lf 1597573)) (node (lf 15503581351) (lf 6346436645261274316816) (lf 15503581351) (lf 15503581351)) (node (lf 48933166964805) (lf 954862082686779444) (lf 48933166964805) (lf 48933166964805)) (node (lf 1153045214564942040) (lf 1071965573368102982) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 11342520455) (lf 3416479) (lf 9003056033251550101540) (lf 11342520455)) (node (lf 1433647) (lf 6346436652957855711262) (lf 1433647) (lf 1433647)) (node (lf 44535523106831) (lf 747682759421771784) (lf 44535523106831) (lf 44535523106831)) (node (lf 15638249700) (lf 7305586267904576503816) (lf 15638249700) (lf 15638249700))) (node (node (lf 44531361898509) (lf 864783498371137576) (lf 8707800059272789360708) (lf 44531361898509)) (node (lf 12416606359) (lf 7084324435803647606824) (lf 12416606359) (lf 12416606359)) (node (lf 134704470319253) (lf 1071941932995690510) (lf 134704470319253) (lf 134704470319253)) (node (lf 2007157) (lf 9002983960264349253640) (lf 2007157) (lf 2007157))) (node (node (lf 12416360585) (lf 107215269199936) (lf 8707908156658962727000) (lf 12416360585)) (node (lf 16980123837) (lf 8265006130714777223212) (lf 16980123837) (lf 16980123837)) (node (lf 1558297154291384394) (lf 140748495478820) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 17248813248) (lf 8707538824106122330132) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 2483134469) (lf 3342663) (lf 118761215164496) (lf 2483134469)) (node (lf 7046766629) (lf 774698305979777040) (lf 7046766629) (lf 7046766629)) (node (lf 48933703852041) (lf 9298167918430513791028) (lf 48933703852041) (lf 48933703852041)) (node (lf 1990891) (lf 1098992668690514000) (lf 1990891) (lf 1990891))) (node (node (lf 3020005387) (lf 774698303698001936) (lf 8781587019075087368230) (lf 3020005387)) (node (lf 385069) (lf 774706002561171486) (lf 385069) (lf 385069)) (node (lf 53331750412365) (lf 1071941932593037320) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389501035) (lf 6125057697579801018376) (lf 8389501035) (lf 8389501035))) (node (node (lf 114358941221000) (lf 864785690750451747) (lf 9003074065242245660740) (lf 114358941221000)) (node (lf 1107989973884518550) (lf 7084360464600666636328) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 65426915254343) (lf 1071941933398343700) (lf 65426915254343) (lf 65426915254343)) (node (lf 9298262528114529304756) (lf 90169349013516) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 156136825651212) (lf 10939383880) (lf 1153051262549065832) (lf 156136825651212)) (node (lf 12819226783) (lf 7896161321232462676012) (lf 12819226783) (lf 12819226783)) (node (lf 1810525) (lf 1130534359494672422) (lf 1810525) (lf 1810525)) (node (lf 3383707) (lf 114359276273686) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1105927) (lf 3424599) (lf 135255500439656) (lf 1105927)) (node (lf 128104447385737) (lf 7527082309176361648144) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928820162573) (lf 7896161332227578953792) (lf 59928820162573) (lf 59928820162573)) (node (lf 16443580645) (lf 1108013062084804712) (lf 16443580645) (lf 16443580645))) (node (node (lf 918813498284261508) (lf 1008913528579162128) (lf 8781541992974418231352) (lf 918813498284261508)) (node (lf 532497) (lf 810734799580200990) (lf 532497) (lf 532497)) (node (lf 6510223377) (lf 828747552983023628) (lf 6510223377) (lf 6510223377)) (node (lf 1135037413930401964) (lf 9002758780282980319240) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10182981059645083369476) (lf 864786796906020910) (lf 9076770970644182138950) (lf 10182981059645083369476)) (node (lf 516157) (lf 1008898681950765096) (lf 516157) (lf 516157)) (node (lf 119311441649815) (lf 11141341222) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852466233) (lf 81373390077966) (lf 7852466233) (lf 7852466233))) (node (node (lf 1368227) (lf 1008918479804039244) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 864786791201767470) (lf 1614019) (lf 1614019)) (node (lf 16980353229) (lf 1130533261190987832) (lf 16980353229) (lf 16980353229)) (node (lf 3227927) (lf 101166076067876) (lf 3227927) (lf 3227927)))) (node (node (node (lf 11208351879) (lf 3539297) (lf 8707691955289546227748) (lf 11208351879)) (node (lf 3020251149) (lf 963849490866438160) (lf 3020251149) (lf 3020251149)) (node (lf 114912724033677) (lf 963882476215320652) (lf 114912724033677) (lf 114912724033677)) (node (lf 6912794663) (lf 76974940848136) (lf 6912794663) (lf 6912794663))) (node (node (lf 87420906365067) (lf 954870333990141982) (lf 9076843020541638803512) (lf 87420906365067)) (node (lf 93091568025198314593222676) (lf 1008893184392626206) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8929188018558074372242) (lf 1107970729880502284) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 909421) (lf 8560181037701221892104) (lf 909421) (lf 909421))) (node (node (lf 10671546503) (lf 107214463893556) (lf 8707836094666878156880) (lf 10671546503)) (node (lf 2056363) (lf 7895990184446622285868) (lf 2056363) (lf 2056363)) (node (lf 6510288983) (lf 16375832692) (lf 6510288983) (lf 6510288983)) (node (lf 141304224719037) (lf 7231862345302922264590) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 6641602578041397330052) (lf 1008923977362178134) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026932878448541828) (lf 1135002771931119662) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1843297) (lf 1130533261996294212) (lf 1843297) (lf 1843297)) (node (lf 3309861) (lf 127554489745446) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597575) (lf 3522881) (lf 130855037943876) (lf 1597575)) (node (lf 2751782949) (lf 756683907067609104) (lf 2751782949) (lf 2751782949)) (node (lf 57729796874311) (lf 7822338320538517733428) (lf 57729796874311) (lf 57729796874311)) (node (lf 843877) (lf 1107994370387132486) (lf 843877) (lf 843877))) (node (node (lf 11342585993) (lf 3539325) (lf 1153055656032239652) (lf 11342585993)) (node (lf 61026049810447) (lf 756691603649003550) (lf 61026049810447) (lf 61026049810447)) (node (lf 61028197556239) (lf 882790748243132424) (lf 61028197556239) (lf 61028197556239)) (node (lf 15638249640) (lf 91268592222216) (lf 15638249640) (lf 15638249640))) (node (node (lf 1140957193) (lf 918826688060915747) (lf 1153035866970128452) (lf 1140957193)) (node (lf 16577454265) (lf 7822194198753371848744) (lf 16577454265) (lf 16577454265)) (node (lf 134705007206597) (lf 747682760227078164) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852433461) (lf 9003056017858387312648) (lf 7852433461) (lf 7852433461))) (node (node (lf 101165137297544) (lf 105558351306816) (lf 1153049062452035672) (lf 101165137297544)) (node (lf 1564735) (lf 954857684640268332) (lf 1564735) (lf 1564735)) (node (lf 2056413) (lf 1130511269750145062) (lf 2056413) (lf 2056413)) (node (lf 3195139) (lf 134150351650836) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630814725) (lf 3457357) (lf 134154378182736) (lf 4630814725)) (node (lf 3825541129) (lf 9297933711458680799248) (lf 3825541129) (lf 3825541129)) (node (lf 1663051) (lf 963875879145504832) (lf 1663051) (lf 1663051)) (node (lf 1990819) (lf 1044953871208480856) (lf 1990819) (lf 1990819))) (node (node (lf 3020005381) (lf 864770297789153296) (lf 8707908129171172032550) (lf 3020005381)) (node (lf 4362461201) (lf 9297933719155262193694) (lf 4362461201) (lf 4362461201)) (node (lf 44535523123217) (lf 1107970729612066824) (lf 44535523123217) (lf 44535523123217)) (node (lf 7315497005) (lf 8560027915313891016712) (lf 7315497005) (lf 7315497005))) (node (node (lf 10134659219) (lf 107213927022636) (lf 1153056757691367492) (lf 10134659219)) (node (lf 3825639465) (lf 8264952085320225423400) (lf 3825639465) (lf 3825639465)) (node (lf 65426781003799) (lf 738675561106538518) (lf 65426781003799) (lf 65426781003799)) (node (lf 974935) (lf 127552744914956) (lf 974935) (lf 974935))) (node (node (lf 1288081174635470862) (lf 116561319460936) (lf 1153056760107286632) (lf 1288081174635470862)) (node (lf 141300197728441) (lf 9298122878036193493036) (lf 141300197728441) (lf 141300197728441)) (node (lf 794717) (lf 1130538757541249062) (lf 794717) (lf 794717)) (node (lf 3293449) (lf 17181098006) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764803079) (lf 3391835) (lf 17181802604) (lf 4764803079)) (node (lf 1044928033423917192) (lf 8264952072126085890064) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344827939109294114947140) (lf 9298122889031309770816) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906676933) (lf 1130534364192292972) (lf 15906676933) (lf 15906676933))) (node (node (lf 918828891648401540) (lf 878296495940796446) (lf 8560226100085774745656) (lf 918828891648401540)) (node (lf 1482931) (lf 9297969747952281223198) (lf 1482931) (lf 1482931)) (node (lf 123159329734800) (lf 891797947766325260) (lf 123159329734800) (lf 123159329734800)) (node (lf 909391) (lf 8707691939896383438856) (lf 909391) (lf 909391))) (node (node (lf 14295408773) (lf 107214061240366) (lf 9003056051943247773766) (lf 14295408773)) (node (lf 1548467) (lf 9298077839840896450600) (lf 1548467) (lf 1548467)) (node (lf 135804653068487) (lf 16845930564) (lf 135804653068487) (lf 135804653068487)) (node (lf 1693418338862694456) (lf 101164599672846) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 29140078370853) (lf 117653516173379) (lf 29140078370853) (lf 29140078370853)) (node (lf 1613893) (lf 9298023799943902789678) (lf 1613893) (lf 1613893)) (node (lf 6510338127) (lf 1130537659237564472) (lf 6510338127) (lf 6510338127)) (node (lf 3473693) (lf 118758262374436) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13356032135) (lf 3375473) (lf 9002893903664964468772) (lf 13356032135)) (node (lf 59926403915789) (lf 7822338300747308433424) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960629957) (lf 963886874261880910) (lf 130306960629957) (lf 130306960629957)) (node (lf 15638257831) (lf 78074452492296) (lf 15638257831) (lf 15638257831))) (node (node (lf 96217938927759) (lf 1008913529518686238) (lf 9076897063737167347768) (lf 96217938927759)) (node (lf 101716973625493) (lf 8265060166213724373022) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327403610181) (lf 10403037198) (lf 64327403610181) (lf 64327403610181)) (node (lf 7315726417) (lf 9076689871766028861448) (lf 7315726417) (lf 7315726417))) (node (node (lf 14429642887) (lf 954862087988478004) (lf 8707908152260916215888) (lf 14429642887)) (node (lf 4362575925) (lf 810742495758942252) (lf 4362575925) (lf 4362575925)) (node (lf 6510288969) (lf 2097307) (lf 6510288969) (lf 6510288969)) (node (lf 9445872513900345000124) (lf 8781388847497343172622) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8412526040113556504708) (lf 6198817656675055681552) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 47834058006599) (lf 8265105211006091182126) (lf 47834058006599) (lf 47834058006599)) (node (lf 1585320401457348688) (lf 1107993270875504708) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3227943) (lf 17181229094) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 548875) (lf 3244337) (lf 127555697705016) (lf 548875)) (node (lf 10847144907794593103878) (lf 711647910793822224) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127008023044231) (lf 864790089736650804) (lf 127008023044231) (lf 127008023044231)) (node (lf 141302345490641) (lf 1130517868967493702) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 9740205138888510980100) (lf 3424633) (lf 8781541981979301953572) (lf 9740205138888510980100)) (node (lf 130303739076749) (lf 1008885487811280912) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707800064226900869260) (lf 698134917183275016) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577781927) (lf 6051198663690790535176) (lf 16577781927) (lf 16577781927))) (node (node (lf 783705509597364358) (lf 878296496611885096) (lf 8707755023276515573828) (lf 783705509597364358)) (node (lf 6936804533563976614036) (lf 1134993975838097438) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400632852) (lf 882790748645785614) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986913395) (lf 8781587002582412951560) (lf 7986913395) (lf 7986913395))) (node (node (lf 118208171532423) (lf 1008905279020490804) (lf 8781713142954398154832) (lf 118208171532423)) (node (lf 499765) (lf 8264952087519248678956) (lf 499765) (lf 499765)) (node (lf 15101272277) (lf 891802896575283236) (lf 15101272277) (lf 15101272277)) (node (lf 210014103650366) (lf 7969930266636251168782) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 7158066364012550996100) (lf 3260741) (lf 118760544075846) (lf 7158066364012550996100)) (node (lf 2751782921) (lf 8264898028930557345808) (lf 2751782921) (lf 2751782921)) (node (lf 48933703852101) (lf 963869282075787316) (lf 48933703852101) (lf 48933703852101)) (node (lf 1990885) (lf 1130522267685158992) (lf 1990885) (lf 1990885))) (node (node (lf 13624254603) (lf 3473791) (lf 7674737338654227218470) (lf 13624254603)) (node (lf 1071952929991475342) (lf 8264898036627138740254) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100948774286038799349235726) (lf 1130517864806744072) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040960235) (lf 118756383326216) (lf 16040960235) (lf 16040960235))) (node (node (lf 114908697059469) (lf 1135014319756378152) (lf 1153040265016705092) (lf 114908697059469)) (node (lf 16577454247) (lf 783718698971414568) (lf 16577454247) (lf 16577454247)) (node (lf 9003002018649834406036) (lf 1130512368053829652) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664461493) (lf 1153051256106614792) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118759605043336) (lf 1008911876090257472) (lf 9076870059731589120088) (lf 118759605043336)) (node (lf 516143) (lf 7896125292435443646508) (lf 516143) (lf 516143)) (node (lf 1826971) (lf 972868789379727398) (lf 1826971) (lf 1826971)) (node (lf 3326211) (lf 7674737328758622568468) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10000375941) (lf 3539279) (lf 130856380121176) (lf 10000375941)) (node (lf 92919941079177) (lf 783705505234534416) (lf 92919941079177) (lf 92919941079177)) (node (lf 15772246155) (lf 7896125303430559924288) (lf 15772246155) (lf 15772246155)) (node (lf 7047258149) (lf 1130538760896692312) (lf 7047258149) (lf 7047258149))) (node (node (lf 112709673787531) (lf 918813493921603600) (lf 7674728341350577111096) (lf 112709673787531)) (node (lf 368681) (lf 7822203200455068467230) (lf 368681) (lf 368681)) (node (lf 5436448841) (lf 698139315498287116) (lf 5436448841) (lf 5436448841)) (node (lf 139104127590605) (lf 6789149491433807593480) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7748434236364146507923) (lf 963877534184423468) (lf 9002947965552190685254) (lf 7748434236364146507923)) (node (lf 12953526441) (lf 7896071247040891846696) (lf 12953526441) (lf 12953526441)) (node (lf 103367511432038389123694614) (lf 891797948437413910) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986913369) (lf 7674584201973245181964) (lf 7986913369) (lf 7986913369))) (node (node (lf 999903581552459918) (lf 123158389325896) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 140750441922744) (lf 810743595673223214) (lf 140750441922744) (lf 140750441922744)) (node (lf 761933) (lf 891813891691561016) (lf 761933) (lf 761933)) (node (lf 3293453) (lf 8707800033984021921814) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4764917767) (lf 3318163) (lf 17181884534) (lf 4764917767)) (node (lf 11745468587) (lf 7822284257551779889168) (lf 11745468587) (lf 11745468587)) (node (lf 114912724082885) (lf 117653516173384) (lf 114912724082885) (lf 114912724082885)) (node (lf 1892455) (lf 1130538762373087342) (lf 1892455) (lf 1892455))) (node (node (lf 25840603750411) (lf 878307491057238046) (lf 8560262128882793775160) (lf 25840603750411)) (node (lf 31339638579221) (lf 7896071241543333707806) (lf 31339638579221) (lf 31339638579221)) (node (lf 5839151123) (lf 1130531059214909452) (lf 5839151123) (lf 5839151123)) (node (lf 131407344877742) (lf 8707745983091911983112) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 47830836371475) (lf 107214061289518) (lf 1153051260267364422) (lf 47830836371475)) (node (lf 1564843) (lf 9298167911833444024360) (lf 1564843) (lf 1564843)) (node (lf 9076770979996205891734) (lf 14496784472) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056427) (lf 127552879132686) (lf 2056427) (lf 2056427))) (node (node (lf 88255274414894044026257412) (lf 963886874261880899) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681115941660810297348) (lf 1008901980485648430) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6376054815) (lf 936856485035114564) (lf 6376054815) (lf 6376054815)) (node (lf 3473695) (lf 135250937036836) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 135252279214136) (lf 1138821)) (node (lf 15503532199) (lf 7895918111459421437968) (lf 15503532199) (lf 15503532199)) (node (lf 1035945575395639430) (lf 9298023803242437673012) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 141302345441489) (lf 1130531063107223622) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 9740205152083120300036) (lf 3219847) (lf 8781623046772594769956) (lf 9740205152083120300036)) (node (lf 1062952877763674252) (lf 8265105194513416765456) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 44535523139655) (lf 10402988040) (lf 44535523139655) (lf 44535523139655)) (node (lf 860201) (lf 8707529810309797806088) (lf 860201) (lf 860201))) (node (node (lf 1187857) (lf 810740302842593320) (lf 1153030369411907652) (lf 1187857)) (node (lf 9002857884217955877012) (lf 9298167906335885885470) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704738771155) (lf 972862741193359374) (lf 134704738771155) (lf 134704738771155)) (node (lf 16443662515) (lf 8560262102494514708488) (lf 16443662515) (lf 16443662515))) (node (node (lf 12416376969) (lf 105557948629027) (lf 9076870055333542608976) (lf 12416376969)) (node (lf 1024061) (lf 864785691690139692) (lf 1024061) (lf 1024061)) (node (lf 761931) (lf 1071946881670430756) (lf 761931) (lf 761931)) (node (lf 17249042624) (lf 1153049057485979662) (lf 17249042624) (lf 17249042624)))) (node (node (node (lf 2483101701) (lf 3211591) (lf 134153707094086) (lf 2483101701)) (node (lf 57727112241161) (lf 7084324422609508073488) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933166948361) (lf 9298113875234985246772) (lf 48933166948361) (lf 48933166948361)) (node (lf 1990887) (lf 1130533262801600592) (lf 1990887) (lf 1990887))) (node (node (lf 7453250302387237781643) (lf 13086818339) (lf 8781541983078813581350) (lf 7453250302387237781643)) (node (lf 3154485289) (lf 7084324430306089467934) (lf 3154485289) (lf 3154485289)) (node (lf 100949364644899552838074382) (lf 1130531058946473992) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15772246187) (lf 134149546344456) (lf 15772246187) (lf 15772246187))) (node (node (lf 936828446616682632) (lf 810742494416699427) (lf 9076843027138708570180) (lf 936828446616682632)) (node (lf 1107989974287270038) (lf 7895990182247599030312) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1761367) (lf 1044920335634071572) (lf 1761367) (lf 1761367)) (node (lf 1135041812513980596) (lf 78074720927756) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 156134677839884) (lf 112155286896707) (lf 1153056759033544792) (lf 156134677839884)) (node (lf 12953575583) (lf 963864884029276204) (lf 12953575583) (lf 12953575583)) (node (lf 2056395) (lf 1062940781927301158) (lf 2056395) (lf 2056395)) (node (lf 3482023) (lf 8707908119275567382548) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221666949) (lf 3539285) (lf 129757942218856) (lf 13221666949)) (node (lf 128104447402121) (lf 9297942718657935556624) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928551710733) (lf 963875879145553984) (lf 59928551710733) (lf 59928551710733)) (node (lf 7852564517) (lf 1130534363923857512) (lf 7852564517) (lf 7852564517))) (node (node (lf 112711552868493) (lf 963849490866135056) (lf 7674737348549831868472) (lf 112711552868493)) (node (lf 4362412049) (lf 7084360459103108497438) (lf 4362412049) (lf 4362412049)) (node (lf 6510223433) (lf 738675560435449868) (lf 6510223433) (lf 6510223433)) (node (lf 1135037413930598604) (lf 8560036922513145774088) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 3556941829) (lf 1135014320024813612) (lf 8707836089169320017990) (lf 3556941829)) (node (lf 12953526453) (lf 92364211814440) (lf 12953526453) (lf 12953526453)) (node (lf 135804653084887) (lf 1071941933532561430) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986683961) (lf 8707836057283482812428) (lf 7986683961) (lf 7986683961))) (node (node (lf 352291) (lf 954875276826345539) (lf 352291) (lf 352291)) (node (lf 581699) (lf 9297969756748374245422) (lf 581699) (lf 581699)) (node (lf 16980386013) (lf 1130522266074546232) (lf 16980386013) (lf 16980386013)) (node (lf 3277077) (lf 1153040261929697302) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208302727) (lf 3473761) (lf 9002758795676143108132) (lf 11208302727)) (node (lf 15772016811) (lf 918813493921644560) (lf 15772016811) (lf 15772016811)) (node (lf 130305886871693) (lf 1135023662652096584) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449927719) (lf 140754334679156) (lf 7449927719) (lf 7449927719))) (node (node (lf 43433863667727) (lf 86866653634590) (lf 8707908139066776682552) (lf 43433863667727)) (node (lf 64325524299813) (lf 86866653675550) (lf 64325524299813) (lf 64325524299813)) (node (lf 14295916691) (lf 1130534357749841932) (lf 14295916691) (lf 14295916691)) (node (lf 131407344877742) (lf 1153029265873731592) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10671546515) (lf 1008913530592428078) (lf 9076897071433748742214) (lf 10671546515)) (node (lf 1466523) (lf 7527055302971760164908) (lf 1466523) (lf 1466523)) (node (lf 53332287348821) (lf 15838961772) (lf 53332287348821) (lf 53332287348821)) (node (lf 1711436585126035516) (lf 135249460641806) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 99517145063557) (lf 1135023665269669972) (lf 99517145063557) (lf 99517145063557)) (node (lf 125908377182341) (lf 9298077843139431333934) (lf 125908377182341) (lf 125908377182341)) (node (lf 15101321431) (lf 1044942876092203076) (lf 15101321431) (lf 15101321431)) (node (lf 3195173) (lf 108862791794726) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138823) (lf 3375425) (lf 118760409858116) (lf 1138823)) (node (lf 15503515783) (lf 6420223621556246741008) (lf 15503515783) (lf 15503515783)) (node (lf 57729259987013) (lf 1008905279020531764) (lf 57729259987013) (lf 57729259987013)) (node (lf 1153045214564942032) (lf 1130534361642156102) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 9731907717) (lf 3441021) (lf 1153049058962374692) (lf 9731907717)) (node (lf 3154436111) (lf 6420223629252828135454) (lf 3154436111) (lf 3154436111)) (node (lf 61028331806735) (lf 1130494775062216712) (lf 61028331806735) (lf 61028331806735)) (node (lf 128108541542568) (lf 7674521149379438624776) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1140973577) (lf 92363808899107) (lf 8781587035567761784900) (lf 1140973577)) (node (lf 16577405107) (lf 774711499716657192) (lf 16577405107) (lf 16577405107)) (node (lf 134705007239381) (lf 1130534357884059662) (lf 134705007239381) (lf 134705007239381)) (node (lf 68727329415253) (lf 1153040260990173192) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14563844233) (lf 918839882200670272) (lf 8781695132953935151192) (lf 14563844233)) (node (lf 12685058221) (lf 9298023798844391161900) (lf 12685058221) (lf 12685058221)) (node (lf 1827037) (lf 140754334023716) (lf 1827037) (lf 1827037)) (node (lf 141304157438144) (lf 90169885884436) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 4630618117) (lf 3457353) (lf 127557308317776) (lf 4630618117)) (node (lf 31338833158153) (lf 7822194185559232315408) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874249) (lf 918839882200711232) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925315) (lf 1130537660848177232) (lf 1925315) (lf 1925315))) (node (node (lf 5167489035) (lf 774708755769425936) (lf 1153035864956862502) (lf 5167489035)) (node (lf 4362461225) (lf 7822194193255813709854) (lf 4362461225) (lf 4362461225)) (node (lf 5436465229) (lf 1130534357481406472) (lf 5436465229) (lf 5436465229)) (node (lf 7315742797) (lf 6789140484234552836104) (lf 7315742797) (lf 7315742797))) (node (node (lf 1204243) (lf 864785697394393132) (lf 1153051260133146692) (lf 1204243)) (node (lf 1515577) (lf 810740296735686696) (lf 1515577) (lf 1515577)) (node (lf 48934106488855) (lf 1098963531162615828) (lf 48934106488855) (lf 48934106488855)) (node (lf 1135041811574325428) (lf 107761535320076) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1279072875734794252) (lf 5235081283) (lf 1153052362060709992) (lf 1279072875734794252)) (node (lf 1581121) (lf 8265096202707324796972) (lf 1581121) (lf 1581121)) (node (lf 6510321749) (lf 1098969578946330662) (lf 6510321749) (lf 6510321749)) (node (lf 3178761) (lf 118757322850326) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1006706695) (lf 3490135) (lf 17181769832) (lf 1006706695)) (node (lf 128105521160329) (lf 810727102998806544) (lf 128105521160329) (lf 128105521160329)) (node (lf 59929625468997) (lf 8265096213702441074752) (lf 59929625468997) (lf 59929625468997)) (node (lf 15638241477) (lf 1130538761970434152) (lf 15638241477) (lf 15638241477))) (node (node (lf 7527046280383705464964) (lf 1134996725959720976) (lf 9076689898154307928120) (lf 7527046280383705464964)) (node (lf 11215908652483279650832) (lf 7822230222052832739358) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 123709085556881) (lf 1130504670935449612) (lf 123709085556881) (lf 123709085556881)) (node (lf 9298226494919463764140) (lf 1153012773199069192) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12147925139) (lf 864786790463569966) (lf 1153040265150922822) (lf 12147925139)) (node (lf 516147) (lf 1134999473396187176) (lf 516147) (lf 516147)) (node (lf 135804250415255) (lf 16845684774) (lf 135804250415255) (lf 135804250415255)) (node (lf 7047159865) (lf 6051207674188580175886) (lf 7047159865) (lf 7047159865))) (node (node (lf 1400995) (lf 1135019264605519939) (lf 1400995) (lf 1400995)) (node (lf 1630403) (lf 7822284274044454305838) (lf 1630403) (lf 1630403)) (node (lf 1135030266232471756) (lf 1071957876786708536) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3277079) (lf 107763145932836) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13355835527) (lf 3162467) (lf 7305793448880598712356) (lf 13355835527)) (node (lf 3020201997) (lf 1008885487811231760) (lf 3020201997) (lf 3020201997)) (node (lf 130306960662733) (lf 1008918473160114252) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040927463) (lf 7674476113383164837896) (lf 16040927463) (lf 16040927463))) (node (node (lf 96216999387275) (lf 963857187447791646) (lf 1153049060304551992) (lf 96216999387275)) (node (lf 101716973740197) (lf 1134993975838048286) (lf 101716973740197) (lf 101716973740197)) (node (lf 1744981) (lf 1130538755796418572) (lf 1744981) (lf 1744981)) (node (lf 7449944145) (lf 8707754990291166740488) (lf 7449944145) (lf 7449944145))) (node (node (lf 1302679) (lf 918841538447507508) (lf 8781623070961850581072) (lf 1302679)) (node (lf 2056347) (lf 8264925065921484406828) (lf 2056347) (lf 2056347)) (node (lf 5973401673) (lf 16846323828) (lf 5973401673) (lf 5973401673)) (node (lf 141304224653533) (lf 7305649321597894688782) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8412526040113757855906) (lf 1135024762163740739) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1026937276495052932) (lf 7896161322331974303790) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 12986944728738600517712) (lf 1071964473856475204) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326245) (lf 129753513033766) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204363) (lf 3547567) (lf 134153572876356) (lf 1204363)) (node (lf 31338833174565) (lf 7527028265980833103888) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535120453641) (lf 7896125296833490157620) (lf 44535120453641) (lf 44535120453641)) (node (lf 827427) (lf 1130538759688732742) (lf 827427) (lf 827427))) (node (node (lf 756683911430455428) (lf 3359103) (lf 8560118003799113007142) (lf 756683911430455428)) (node (lf 61026049777679) (lf 7527028273677414498334) (lf 61026049777679) (lf 61026049777679)) (node (lf 61029271330887) (lf 1130511267736879112) (lf 61029271330887) (lf 61029271330887)) (node (lf 15638233256) (lf 101164197019656) (lf 15638233256) (lf 15638233256))) (node (node (lf 44531361882121) (lf 918841537642201128) (lf 8560262135479863541828) (lf 44531361882121)) (node (lf 12416508055) (lf 7895981175048344272936) (lf 12416508055) (lf 12416508055)) (node (lf 121510330671253) (lf 1130494775867523092) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727329169461) (lf 9076842994153359736840) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118757323341960) (lf 107215269249088) (lf 8781713147352444665944) (lf 118757323341960)) (node (lf 4362592303) (lf 1008900880974020652) (lf 4362592303) (lf 4362592303)) (node (lf 1810587) (lf 891803996086911014) (lf 1810587) (lf 1810587)) (node (lf 3219847) (lf 135249863294996) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9463472261) (lf 3490125) (lf 135253889826896) (lf 9463472261)) (node (lf 7046897705) (lf 6641611572038928285712) (lf 7046897705) (lf 7046897705)) (node (lf 5302231115) (lf 1008911876090298432) (lf 5302231115) (lf 5302231115)) (node (lf 8929278100447367282850) (lf 1130531064315183192) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5167489029) (lf 878307490117713936) (lf 1153051258119880742) (lf 5167489029)) (node (lf 532527) (lf 6641611579735509680158) (lf 532527) (lf 532527)) (node (lf 6510223439) (lf 1130538755527983112) (lf 6510223439) (lf 6510223439)) (node (lf 68726792233005) (lf 8707601867903835865096) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12013707411) (lf 918828892922937388) (lf 7969930297422576746566) (lf 12013707411)) (node (lf 4362543145) (lf 9297969753449839362088) (lf 4362543145) (lf 4362543145)) (node (lf 65426780905495) (lf 747682760361295894) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880279) (lf 129751768203276) (lf 16577880279) (lf 16577880279))) (node (node (lf 10551960982613777367054) (lf 117653516124195) (lf 1153052362329145452) (lf 10551960982613777367054)) (node (lf 106115624304824) (lf 9298167914032467279916) (lf 106115624304824) (lf 106115624304824)) (node (lf 6241820749) (lf 140748629696550) (lf 6241820749) (lf 6241820749)) (node (lf 3326217) (lf 7305658333195195957270) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1543626759) (lf 3440987) (lf 135255903092846) (lf 1543626759)) (node (lf 8560118005452542083208) (lf 9297969740255699828752) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 100344237589254090412032012) (lf 9298167925027583557696) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906676901) (lf 1130537662727225452) (lf 15906676901) (lf 15906676901))) (node (node (lf 1171471) (lf 783715955963707422) (lf 8707800052675719594040) (lf 1171471)) (node (lf 12148170899) (lf 864777994706092062) (lf 12148170899) (lf 12148170899)) (node (lf 15034097808) (lf 1130512367516958732) (lf 15034097808) (lf 15034097808)) (node (lf 909359) (lf 7305793433487435923464) (lf 909359) (lf 909359))) (node (node (lf 14295670933) (lf 918829992434565166) (lf 9076843028238220197958) (lf 14295670933)) (node (lf 1548459) (lf 1008898681950814248) (lf 1548459) (lf 1548459)) (node (lf 135804116066455) (lf 13288824902) (lf 135804116066455) (lf 135804116066455)) (node (lf 1693418338057388088) (lf 107761669537806) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 88253503491431971867082756) (lf 117660831105102) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 46734412161093) (lf 918829986596061230) (lf 46734412161093) (lf 46734412161093)) (node (lf 794719) (lf 1130538758749208632) (lf 794719) (lf 794719)) (node (lf 3490077) (lf 127554355527716) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7305658333200028598407) (lf 3408241) (lf 1153029267752779812) (lf 7305658333200028598407)) (node (lf 130303739125925) (lf 8265060158517142978576) (lf 130303739125925) (lf 130303739125925)) (node (lf 121509793800333) (lf 1135023662652096590) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577847527) (lf 6051171642093026263048) (lf 16577847527) (lf 16577847527))) (node (node (lf 96217938911371) (lf 1134993975838007326) (lf 1153055657374416952) (lf 96217938911371)) (node (lf 134702591025317) (lf 9298077834343338311710) (lf 134702591025317) (lf 134702591025317)) (node (lf 48933972254741) (lf 16845488142) (lf 48933972254741) (lf 48933972254741)) (node (lf 893033) (lf 1153030365385375752) (lf 893033) (lf 893033))) (node (node (lf 1761431) (lf 954870335466537012) (lf 8781695128555888640080) (lf 1761431)) (node (lf 4362575917) (lf 7527082324569524437036) (lf 4362575917) (lf 4362575917)) (node (lf 12691792317210438565960) (lf 2097403) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 9445872513899808129212) (lf 9076536752677232869390) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1368103) (lf 6346391609265000529936) (lf 1368103) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 9298122879135705120814) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1585320401457315920) (lf 1130538759554515012) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3260711) (lf 107764488110136) (lf 3260711) (lf 3260711)))))))
set_option maxRecDepth 524288 in
private def p38369 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b7620f87f8a5b71a0c3724a5f852a1baa52cd2db14be1c6452c52db8e361c7454652d981121fbe3f792d1911e1ee2403c885100d1fe63fc92d101114b5e1e7840125ab0224969c82d25a322343db52cf8032007c08252cd8e8a38ea965c26705454b2624a8a708a0b141444b884d91122132963c3d5258b01141fb48938c7e1d9438885b28ff307343fc48878cee1a5a0f3c1cb24ae079a3d5c8930f5621ac2fd47ad8f5a221a1f2c3cd07c94b0e446882c9feb4b0c7fa821d1fbd4b0e11a82291fa54b062cf85b109094afe00180c2a57b072c0f152bb85461ba2105c20b0dd14ae61c4876aa56f19dc34a52af8eca4aba95acd791ace1d2c6b552b3879a191421483e4a5631f143f852af8e1a16ca956c2e90c8e00e40f240a984ce02a408152aba55604840898f62a5573cbc08d8f38a5531ca43be40dd887e16e422f40d981b2003c06e520587664812953c3a501de06f2952c7250e4218fa40dc73d0f051afe1c686bf0edd11964388873103507160d481c488c311842c784648eff17543bf43c983a6010c33182ff04a207ea1e3c3c906b60f1a3cfc04f07e51e76005879f0f391ab63568448882301ec20852a38bfa4a863c3929fa3b621a2208c3d70abe1a14208529d8cae0fc294dc2490d314a6632381e28fef0f5c3fb451d8a2214742d9529785c60de294ac5d109114a4e16e832ca1cb4a4c86d90dd0e964392949d29322e61d3c8c152938eae1d348bd529187320e6c0fe440b87ae102a947c3d503a60144013528d89d616ca945c65d08fa0fe2944c2670511345e68b8d150b654a1e332805107e920a643388288aab223c3f7440b8aaa102a942c67b24f91fde2aa840e8f531ea43fb5283804e02be0d680aea50302ac082527f87ae102a93ec3d7081949ee34482a4a4e70f5c939527183d6009a3f1d2710fc549e636d82a8a4ef129c3f3c7af0fcd47e643485fc908b47e442252758d4e1b92939c689081949c64508868a4df05640ae8026a4db099c154526b87ae1042934d25f0bf921061eb868908211f1644287c4904f2284420480d82aa209c3e7c87b0f9d1ece3d9880ca4cf1d8c3bf5265911e208a931c86910a3228442852618fb621aa3d7c7af1089497e8f5886a90af21cc42b525d8f5a215292bc82910ce1fd2923c5d5091529e61c9923690b3208c44788588ddb06a40d681048287135c376814324ae1e2c92b8a7914860b4c1668b27244a2db253cc3a70dbe0b0415d8a7114f228742f4834d248d495e9298a6105822f42929c2d5057e290a928c3a3074e2f423fcc7f90409490638d83890ed9227e35386d0901719fc37247df84ce0a923dac6790d291a7e34f87510ea6401234fd0070eaa410a34ec69d0c461a7a179d00d20921d5c829414382861e2c37684d70c0e494c17992568f6318bc31a86e486af188c31286e485e70bcc53882d3059a4902179c2f306ae0d1c1df835d0f6229e41668ba08f6348a444882090f6a0cb444f8739247d0d5e92892290bd21b7444887b5113e1e1c1d49205153a0b4c50342f3870e0e4c13383bf066e0d1c92885c924521c6c448889711361ed43d687b1113e202c3ef81b501620a240ed82f306ae496e2f491f2a4b3474444d525794a60b4c1668b37244a2df292ac1b50ede02c43599236a4a7050c1c886ed24a60efa43ec89f114221f2929c3410285494653c82d316ad493e3da889f0f0d493633b869ca43729e46358af724364782440c7af110148661c59218a4971e14924d1db1121491e3c38a53248b228c921d1eb245149065cd9225169d48fe2f486dd0f0548e61c983bea4530e1c9145225872648461a983bea3af0d3c8eb4991866a0db4156487783ae07641bc41438f1e1bb426b86072422298443b81a9038a071c07f8101132a26443b182cd17160e6c3668267051648dc1bc80490286009a908c38109ae48e490882d105aa489419d923d8bd248ee1d186dd23a7474c1dc523985aa29c291bc267051d48d60bf819ea3a7474c3c35233888a16ca918c35f054948be3b1839b0d9a1e02916c7470e8a410a915c06b013e003c08252298b921c6c3b6520fa41e0ee2912c4d714a6489450e522790321f6e44a87daa44b0e5c13381e9244611ec145522383d20e5c14448c387b20f6c2d948c19186230401352218ae21394283521f87da009a90ec1b30eda052438a8526a43731ac0718af6a433172435d876ea42f0b7490ac267072e0de2909c5c90365484616582d51461483e8f58818a41b29c40778a06a4170d2c0d252098b921db2903c15f034d48160d481770389480e32a8694a40319841fb51ff8fda47f644687f88ddb135c37683b114e2290c15f8a61075e281c8fdc0ef23c11bb61d983b123f51bae375862d0dd947ee8fd82c1158547ee08582c117c121de61c8adf0217038c8f041098212005c085481d8f6620723cdc79b10ee18828fcc883114d47de36f91f58bda1e1a8f9c6dd0f0d47c609e8026a3df06a40e351ed89d6149a8f5c895112547a60358104a3cf06f48f2c81723c722843f151e18bd61b741d4878723bf06f48eec8a90fd321cc3f451db9142227a8ecc3bf06ba0cb21a6c34d23af0e441df51d5872e0a2a8e9c89f1142205a8e8c7b10fbd473e25f91cd8bba17f28e5c5bd070206ca8e4c5e1074206ea300c443090517fe300858b0bfd471e35883730b65) (ReplayFast.packedGroup 6 0x72c0f041df8396077a0f2c1cb03c90f8e1e683e287d30f341f44207839a081a100c1cd0401100e1e784028407073410143ff879e0ffa202c3cf0809207e21693428fd7207c3f547e1903e1f82402c873100920fe4398870902b21cc41f47a7902a1e9a3dfc8150f7d1e9643387a49067219c41947c790ce1f1a41ec883107920de44188368f4722543d14359912a0d6241dc89510752026450880884cb221413242db911e0b6a3e1c88f0f851e6644687988c4321e4310459590ca1652408c8610b29202642d8594900b218c2ca47a390ba1652274c84909d10d66408835885b7202416d4265900a0992005c7a300151e863d0800a8f331e6400547a58f4a002a3d3c7a700154d463b9865b26a14f0631a86d0a77f19d40348495080114b6031852ca65b1604996536180d24d82199c3d706654dde211937686230f5c188532183a64c820f1c64b03c54b7e1ed92dea1fb01a487e46ad87b21ab23bfc7630efd4a9e2f592a6a55b08e4956479f87aa1e7a91cc3ad2471102e03d840aa523074c948528b87aa4a2a94ec3d525391fde03d87f6828f06ac0a347138eca1c4a138c1d704e108660ea821888930f6422441fd83a607f20fdc1d303f507de0e981f683f3074c0fc43f387aa0fca1fcc3d507f11ac63b386b08efb1d8c3be477b8ec61dea3bcc7630ef113d61ed84f483eb074c0fa41c38352070a0e4c1a9039107060d481c08f031d8c3c05209871e48221fac3d507e90fc61ea83f0a50f0f54943522f8baa48ba7b9c06300d23dca43dc47507e91f5e1b6836706591f2e013863104310a4e0b78026851b0a341af829282db05240d040f182da03c43eb887b0f954d0e01d9342a77b01c49ddc68124f94ee61eb855306654ede35386cea6f719749bd52178762485a401c81510054ed6222848886270c4c1bc53b38cfe1d0a951c5df254521562ca88550a854ca63429328909722544255343879a19149a15355879e4d529d8c07d10814c7e0a085b28aa315443a1451f8a3e4c7a9d7c1cd053e080a1f3c3cd07cd08160e68204a75b07343358204a7570444044536d8cb64db29aac537080522260e6935490bf4d2c198485590aa222442f53a98cd64d729d3c07724d54e9608e8088a7471a1c3a153a18d4e1dcc367455da5c202122acc55d0ab14e1603d9384a66f019499b539f8ba2149a9cec67b081b0f5c038840ca66b017409c853f266a4d829b1c6570a364d8a407c8a1101e0d629cdc67b264d4d760e6822726b94e66329808c8a5b19b425184008a5314a42cc852ca71301a49c453978caa221a1fbc3d507ed4e56200883181e61f2441853938cf21a5a9c8c35f05454e3e34d86270e854e361d5832b06ba0efa9c5c67d049e4d9a3e8c88d0fa14dee1ea937aa71319c49ac9368a70f04e40b553858cf61fda9c1c6310c66009a9c0c295020d4dfe1e787bd26c24d669ac8832a6fb0f5c329937b809612041fa447f88fe11b42d945598ab216ca9bcc17f03494dde02e8670a6eb1c3c1bc4325864a0c9c1bc53738cf64d9e32b869a811f073402d9366811b1a9c3694001811a00040475371879a00c41f3536f8cee1ba29a9d3530ee6099c91186d8a6c70f549b1534fa69e1b3a9b6c70b0ee61cb2968c7db0fc9208e9688822a6d700c49625369839a4d9e3398204a6cb1c2c3a15363809e0fda9b0c1cd0cea08129afc3d50cae0fda971c1cd25c602329aec297040519c61e786710a6a100a416c82d111a1edc045535ba4ca20ba9acc86710014d5e2d184828aa318d4377454b8aa2152c2d953558532080a9a9c77326a31b449a7c6350e594b161e6864d09fa0f9a2b4c3d72589159e2b385a10ad14d36027819ca69701f493953498b064d1e2758564a68b1c2c330863ea68713fc1f353418cc21464963520187aa48027a3c02f00563d1a3dec6710a7e100a207c8670f790cce3428071081d0cc6198836506654cfe32a869aa55b072c9565339839a4ce299ec1cd052e080c078933b8ffa1f2644287c8a67319ac032820488130f5c2045337839a04e4102933582d61ffc999c87b0fad0c4603b840c861b0c441ae830ca6631e14997d1dd03754cb62e585ef0c254cae0bc85f30ac94ca62a98408a64f195c34a47378e6e4c9c7ef8237200d4c9e11d82431fa91cde7548e9f04723a6a398c1d3009207d236cc7370c4e1cc236ac6d90c4a1b52992c71b0e3a3162991c78f0c314c8633281fca63f144c2d9531d8d4e1b9a98dc0a301a54c6638586610e5d071e1b0835b0be2071a98bc5cf0f1d4c561d8832aa62718f401350e38c461894373427da1c646048b9875521b9078e0e5803504fa078a871d0e322f21d4c86d50e38eae1d4487153118146040a987c0a301ad4c363b18790a6171b343c653098dba45da30dc3670515186630d85970c31204e1ac881f10254c1e31186e6a60b0a2c149826901a94c0e3a193018652158a191c3230ac54bfe2f88612a5fb028c06a52fb835a035297cc0a302094bde0eb8269004d4bd63a28e34a5af017496b52f38cee1b92978c3ad077d46ae14a86e8a1fb19d4200c3cf080143b687e87530ea243b287ed0fd0eae46aa977c6810dc94bb61e7806908054bae02d80691df54ba616e8378a1cf1d243a390e6a5cf0d841b98288a5cb0754341863ea157016c02e90aaa5c70814970d1fd0f6d4b7e0a2854b09e9)) (q (ReplayFast.packedGroup 6 0x18d4367549d875206fc3c2949b82ca526639c832ea92f08241515495868e1a727dfc65903ed3b2603d927e9d2b0eac1a483c29d273efc74a806900ce3a4a74acfbf1d92019474a4fbf80b2016c02e8fbea9271944a115491808607e2a47c231284544d632a86572269523602b81170109522ea1087ef000147c603991f0a91319d41015487a846047496c5485805e047496c9460a9070474000548180ee4eeaa3fc135143d3f5e2818fd6a8fb12ac408c7af102151ee3328870914301d445054798cd6015c3db9477a3fa0812a3ac07b0ac951ce02481f8a8e30ba40ef454d8cca1532a37c2330c9e0bc4042946d8fde0792a27c04d289d51ae32c8886a8d3485c10c5467809a198c18281faa8cb012c1f954638c1e04b426e54618c8e508aa2fc66500a20fe2a2ec3ab23ad516e018808aa8b318d43128732a75700ac02b93aa8a9b01441fb45498a9a15242d947f38fe60792a2bc64528a54c3e32883e5257a112c139930ea8ab195c438540180a250029f2c04f27c921c60258870a8a70f9c1f285bf09ca118c41e8810a8a3193ca11540184925002444c66f1111513e1298659289b0bf40fd544b80fa4a12a24c66f10c951061759440a88f01ec94254458896510e32883e4a883193c0f253df8ca24f7aa1fc66d0056047c24992d6a87b0b74197543b8cf60c423f9c7f302a950e63e787fea86f02249708202a86b086c34e54338cfa196434d54318cf61a6aa17c67d0d3550b63448218a5a74b4c043542b8f3250a63e080c2a84f104c941542588a62d329c0c06b024a028c9c05423806a09dc95e54218076507e17481e4a83b0194102541b8cc607eaa0cc2dd07620cbaa0bc5970ac95056311927ca8270e5c91b5411819e121aa07c15f23d950360b98146a81708a414b8b26a81316843095407807a1944a0182e910561ea40f2540580d219d4444540389fe0f9aa00c67d0cb24ffe10c81fb242e07e29fec66503f54fee33281f8a7f3010c0fa47f38f9e1fca9fbc045013d4fd619b81a0a7e70cdc198448d8cd608bc1014487890e166c24651c78cea01a414c8493238d4e0633a806923fa4e0410148a1854222829eec3b3065d4d56033935485030d241df427185021aac13853db87560f029ecc5fb0f4621aa418c0630a5a0a6c41853d785ba0c1a9e7c68704314f26137863ea78b051c013537f8536291a9a9c62d0d9d09c60528270a68b19dc964c6530d2d1de62e78778a56720243ec528380c24d12873c5cd090541e635388629fb300dc9594fd78c9a0f9a7d8c29704053e5e1ad833494eb29d40794f7b808a3dde32b83f49eb3168c30b4f31852e4a6244acf591ef6066c0cb93c71e62225401f8fdb1f623ddc04e8fd9092a3f5c33e933f061a3e5a7ebcfdb092a3f547e9822527893dde0cd8fdb1eee3f6424a8fd51fa608949e74fb1a6fe3f6a7bfc3af03813dee7ac93c71e624f2483c8fda9e633f6c9a98f309eef093c037809e9eeb0b840a349b3a1ce41cc1149068912b3d6479a8fdb27924b2444a81971e624f649e38fd71f62028401b845327b60f3402f8c67136626d453889b9012e02449418aef02ce3f643cc87a7104220d49ee4f578c3a0f92798d3c71fb2104c7eb4a758f921e8244ad2c927923f6c44a93d71e623dd47ab8f791efe3ddc033853727e63dec7ed889514e94fce01b866925664fc69ad84029eff01c44468f7f1ef54fbe2d18612a7af4f1c7ed92c9112a4f2483ccfb11fb23f7424a853718cd225644a8071111a4f5c83c842921154b269648f5894eb3de49e48f5726ba3ddc29b8fdb27b204c453a53ed8fd616527bfc3330e963dfa7cbcc131f2e3f52941c1c30b424a0a7cbcf9705da3f92964d3c725914fae2f881c2a5933f6c9ec935302624b229f4c13900664f9e050879ca5934b247ec53e58a4248029e3c07124fd4d76038888ca6a74d749e493c7012a01bc9a9819b26ce19e41985353a78e01c49a98fdaa78f4d749c5935d0cae4f249e3819b0f6a0cc2941c1c103860d941b385a3028e4a0a9e3d35d1fb622349a9535d9fb64f1c038935ca7c711140574d899b0e36242d953e1a666002a4c8c3b113211e963d28800a7bf114c1f253dd87ca187420053db892a3f629ecc11b1eb14f5e219842720f54f269e4818f1fa94f1e9e38fdaa7ab19a420053d380c20a5c3358202a7a31a0493550938e061bec84953c983224f229e7d0fd279b4d649b053c9a7923f6a9e5c6530d290b9e13a82e706b14f269bf806d24fe3f747ac93531fb2125463385351fce4f245a78329044a3f4a9e4c21b049e4f12959c45325654f1e93f935ca78b3d647ec8fd32787018c33a8297238f471c87e53a98cba0fd29bfc7031fbd4d767ef841d1fb14d4e7ee841b1fb14d169df8675052e471a9a1c357256d4cf63d893b2a677228c8f59218a60717c48f752e386ae1a5296ec67724e94aa624a84931ef94a66079933b0405471e41a88030405439e11f822520d922863418218912b2254840841320f12256213841b20ed223e3e7800a911b19ec93548858cb64d4a441c67325b921ee343930290f3018499e487384564b8a2a8c67f0aa11a7e3b391c685e71a7c179487187aa21ea433c0572751219602d935c90c70f549a2486180d24dfa3dec3cf0f7921763a290e690b7072c94c48498ec64aa240dc5e51035037625a80dc83c3) (q (ReplayFast.packedGroup 6 0x201c18482d706762c4a716c8dd049238b4ad4c1ad0352396e150810c9c5b392408e827b010222e40148d011c5a0284ad487b90f86396c06155a9847a00a4a464e5b8102112c09684da9c931a74124824d1b0538b61b08373051e16c42cf8489025e3f6c22a8a329c230dbc2d683212b4a1c4a6f9c50305e22e0a6d7c5e12af9363608e80290b62169c2cf85ad291a0214680805d28763622674d5c7025932c602c938692c306b40d495ae927f043468b48dd8dea35c245cc36106e60a3c0d581ad2b7222e40e9928f2b76009c46e893f04f6363249fc59f0b62122c1b9836919d2396c49f82a51b5e0a640608960927f092437c8e4891bb35bc1b08373051e167c2d881ad035622e4947848b03a6009c0ed95b906d256a415288dc917356e41b08373051e06ac1b481ad2b86569c49f95cb05520a940ea8027117232c46c6c6f519d932c61ea845b1ab522e6ad383d519d236346f980bb08a622e4ad68e2d1c9204a470882331961572ead381ab035a24b4ae588dd1cb6363414c8daf03aa009c31895ad0432392410d8e1091bb24b40d681a9021a06ac0d695c903aa009c1ea88dcab9724b40d681a919da0a6c0868cc4ab4f572cad38ce8ab8756e41b08373051e16c40d583690b3e06b424583d5004e075415295c72b9224b4ae595c319d1572e13b827b1b195726ae4829b052e36caae4c5b10b4e167c2d68d030532345aae3c1ad03520432ae2cd9b052e341aae1ccd1198a333c14b8279125956ee0d581ad2b7557061b98369257556fe0d681a9021a1bb414a810f286d56f69708088ab7707e40e98629004d56e60d581ad2b72009cad5c6312b5556e631986390dc925161d083b8927f06ac0d6893f1282009a46ec1a9128a250446e80ef1a0e116c66255b7ab6e08741198c94ab6f36041138c92ab6b56d411a82291b0156d66c5821d1b5556ce09486ecab6318cc3158694ab5f04a408155ab8c6e1b92708c3d51be6194413b803707ae3844483824f19621064ad555ad87ae38441ea8df3082e24f2ad5c05d290d56a631483d52b5209ec4a0845b1b0a07e412486ff1bdd56a666781f904921bfc672492d835606b4496892b004d569e13c8cce9093174c1cc8848ab4b0bfc0fb55a3818206d2ad0c209069609820d1c15f06a2068aacfc1d703aa0a8aacec183030e009aacdc5df0b7a1e8aa94c3052a51566613682a8ab2f0f541ec8482ab2b16e4a9d55938e461c9c31f559187665622ac7c62f0c461ccaac6c5bd2af1562e1d981770381070e2f98179038556262f98179038906161d981850381561e2de957924c217eaac2c4c10bba560e2de957924c217f2ac0c7e30bfd55fe2d485a30ac955f60de957b8fc617eaabcc38b017206d2abbd1131e0610648a0557584120a9aab9c6a90891551e1d49546aa53198c0fe42ab8696083412c42a785560d9c15345e78bce54a2ab8c4e5101155be1048330aadb4abc27a556b876255a610487d78fae0a92ab3c65903f9150e39e8542aacb1cf4272843f0b7e531c3c255638bde16143094c6f8e361c74637554f8b9e553aab0c3ad0549557e2dd9240aabb0eb4908555b897e29c2aacc3950f163a52aabc3950f160f12aaac8a323e9554e152933d065947d61d491f4a3ef0e948fb42f5870a077419e82f4a9f30524a7c5551875a475aaa7c78b24cd55362e2876eaa970c04397554982821c4638884f4aa8f47740df527981be49e2aa2c65f03ed52de2e594b6aa87082415255418cfe1b9aa9fc1f70cc6197c3c0553d8dd646da35fc5c50d7d54ee21f84628a8713942b88542911717bc30b47b38f66222aa9cc213262954de1d195018bca5402a9ac715241154ce39e953187461e12a97c3ab050154b60f482df060d54ae2f391db2a530ea4a80524b8bce0ea439e924b2999549e26b85cd0c255476065951caa4b476c8f9c5eb075247caa91c1e9060d548633e8694aa3f1b7c3c3551d818a009aa8dc1e904b1546616e830aaa2f135c06786cd27dd54562d18488aa2719741fb55118e720594198550f8b9e1df240ac81508b954360678134aa1710fc22e487d90fa1c12a84c5850c31541e33083f4aa0b13bc0a35503842603ec151484f8fc2213aa80c73d0f0953fe4489240a9fb07a418454c587265312a7dc4eb0ac553e638a830aa9ef17bc2c28614895710fc25553efa7de1222a7ac5c50d7253ce1c7876ea9e3057c18554ef8d1e1d6aa76c4db0c3153ae44d883f0bed53a6067828ea9cf170492054e58be24812a71c3a707522b0aa70c395298952f61da94bca9bf15d42ff54dd8752477c3c254db8d0a1022423c0ef0bd61b8c2558843108e1ebc3d187eb114e06fc29e8788908b211425254d98bd210fc35754d781621acc14754d58dc61e1aa69d1eb24811abe3c38845095502b614780ad0d5e1122a68c36d0515186e30d83bea99f170438c876ca99b1c6490454cba4921db23aec75d0f5a2292a64c4e50f12531e40288a8a98b0eb41e254c3875a0aa2287c50f0b6552de2f794b688bf52cc22f54c1870a16fc06094bf82a606daa5ec0fd260552ee2c385cb0c2952e61a983c6a96f160430a54b581fa0aa2a59c83d0fb952c604e812c90af215c45454af8d0a103240ac815113552b633181f6a95711242d954a9913220f423154a78512529613586cea947149c29194a1809e4ea2a4fc65b0e5e) (ReplayFast.packedGroup 6 0xd841b785ad035a518c1ea865d251e0a247a38c871926329413b8035046a518420e843302421fc46508ca90f8a1a04a4093d1191204bc2a988dd116e112c31f83f10dae1c843894f47835a06ac67c9463251e4dac1208437084a33847a38fdb1c0a5184a4087f51a1a103ca465463a8c610c421b8de6a8c732942148c9ca7431be46fb527b86e60da40d681a9021a49ec1884cf999f24dae37c8d709cd334d49c38d4e9c43015c02c8d0f0fee33ea6edc6f91c2933e67348e2119f2323c6ed811d0056000c12093bb24ea199c3418d9f00b656fc0448d090f6e47f44334dfda776378a67ccc8f19f239a47108ddb023a00ac0d681ab251e0904334805d01121edc96195e50a5e4dac6f5933d1bfa1d343de8dc30326350a9b5cc8f19f239a47108ddb023a0904015866925ae017404487b7258657942f187b924ca12c432283e707ca16fc272844b089a4dac6b394631af94dae36d80df28f9376e0d681ab251e090400186b319b200c437c8ced2776376c9b58cdd0cd2017496a95e4a6d700c425893bb1bb64dac66e4e219cd212c4647824100061acc1b9836105121be47108ccf19da00bc9dd8cdd0cd201746ed80890f6e4b0caf2936b19b2346e32e8d1aa6d70174334824125ae02242f187b92b5e4994662849b28ad388637c8c8f04824dac710805d290a354a9b5d3bb1ae1487e23991ab8a320fc26edc10f0dda376a734c7031ac53886120868b0b62169c2cf85ad1b12521437c805b00ae016470a8d9f1a12351c450831f04c53876091811d19c1380608e8ccc9bb7045c08e8cc49b7704d437648318142044c25188309b2b19fc93a4d91846a518267cc00306e606ac1b081ad1c3a33e464e865d251e0a2437c8cb50d4e1d4465c8cc10ee61b426c6c68124e9346e239808c99f309042b6800306e606ac1b081ad0eae1d443a58e01251e0a2468d8cf919e2376c6c8948500b60c846db4d1b848233d46c994850df2016c02b8e651b7656a468d4cf9835a06ac94783d5048236349b68cf91b2a521437c805b2bc136360d681ab251e09047108cf91b2a3634a304e218ee619741ea81ab035a1b4436a8639243d38062cf85ad1b8637e47008e211bf938762b6800307ba1d5c3a8874b1cd2090470e4e698b3e16b464c8cb9198232f4710c65b26da1c2c3b9954b0a493876001874b0ea21d5c2b680311c424e8441091fd0df239a48d5936b1c3a579e02e808a9c3b387470c55e3abc61a0c33f8dbaabc739943438db2a6d7578c34086851cc946ae02d820305820222734c0031c421be43338e689c3b169c2d68e1d1b3e1c2c43d4e69abc6000a710c0310e961d4432287b924ca0f9c37c85711cd2199c334866b006219141f384f71c420f5c9b54e698df200c432287b924ca0f9c27b8e690f6e4b0caf291ab1c4139a67328e6926da39828d5c6810d4e0f5c37c87b723fa1ee4932864526d6016c8d58202abcb017420155e3a4ea520c67653a1848200c440f8d592906331c0c5808b00b2332a9b5c03126d60f941f3844b09ee39c673892751cc139c632d95e11cca4e8473855e18cb61c2c9b68e691b7e577e35392e49c433874710936d1c31577696987bcabb707c41445313835606b431d9312abb31974aebc47307e9575602e95d3846e022a9c1c1ab035a4e0aae8c37306d206b40d486770cfa0a9408655cf86d20dbc0c9832ca72f195ca174df38fde0212001c0031add34de02c808491bb028408980c29173183c1e2400386c20dcc14788b911ba000c6478df3008a356c2cf85b1008a122c020804304f6116c9cb845b0b3e16c4245836106de4eec5cc8d25082e34bc33b9203061e34dcae6c2570d394e5e9dd8b99272e572e6af84171ad5569ead395c3813228cc0908d62ab4f4e5c0218b192b6a228404b92ab14654e5e022804300824e5c33b809b267d4e5e1b0859f06de16b4187852b16fe054c5d24df3990e011402180412b4e1bfc6729397198e333c66c83610b3e0dbc2d68cf1061e14ac6f9400380063332ad7c05d035a06a408682a119a2089c33a95be8007000ca35c6ff1ad5396e21b94811c1936363fa840f2905000e08e88dd117200a46c6864b0466508c3fa840f1cb6000c02e8084800708cc32594230fea103c3f887c5023a09ec01480850006015c061845528d5396e6c682330c96508c3fa840f11ba22e401481ad03524a14ad794872756017402d8d091cb6367aad7d3970cee56bc20c84232b864c9c6f555c38b3e19dc2d8932709163804adcc60f09b156be2cf83610f0208cc32594230fea20a413d802906e60a3c70c85b10b3e4c9c2458de308b60fa438c8baaab5b56b470284351c1156b620f84231c4951ae68694811c0938b633b93269b1b237413d88b906c20dcc14781ab035a3634716928f009a07bc12993971a6f167c2d8848b06c216b43c0852b28d62dfc5d58ba50e3e054c69b546b88b6370c6fc8d2105da1ae45c44e2d84f60d841b9828f0b3e4e5c3c08d911c5a19dc04085b10b3e51ac993848aa8d72eac993871b0e32014c5bf816117494e5e32a92b69c93208c0444e2d8cee116c9938d849b1b363413d808111ba0d841b9828f1c5a56dc9cb86770b620d842cf878116461ae458c9367091538b6a3588dc9b1b237445c836106e60a3c7248e2d28d619dc10c8295047a0cdc08e827b06c20dbc6c687bb272e)))) (q (q (ReplayFast.packedGroup 6 0x5842cf81ad03564a3c242861f0056387465495c72bc2000c043823d011250fc3dc87bb0f86201c46e8d0505af09240e981ab035a24fc353867727321ba40f581e9052a009c4bb833b05ad34162d881610b3e12140018ca92b8e57843298a1f025e574434b408780ba06b40d5928f005634140438d831b2643f42008f571b35364e2498495268a24fe2d883730b4e0da42cf85ad035a06a4152893e810f017441587bf010d360e329942e9a0b017410d824904a636649df86752b7e341230fc02b02c2000c65495c72bc2194c2d881ab0b3e06b413982772bda1ee43db9265258651fc69e928f090a4e646c1821b04a6371c02e861e9b0706b40d5928f0df637dcaf48dd71fae56947304d3d8b62169c2cf85ad1b12360c02e9335063e0c8469e87bd1b254cd602e95b7266951feaf687b904ee00ac0b080031952571caf08653047a51fcaf7943f0c3e57ae95b8d8ea66b36049df86752b7e340230fd43f079e4994139802b0b6206ac2cf81ad251e12149cc8df707ca187c3268e61266a57ac69a55efa4ca09dc13981ab035a361c9478de3079a0f9430f864d1c324cd469295eb816a57aaa3fc23d02c2387465495c72bc216c40d5859f035a017402d8d9f1b0e4a3c124848528fd57b60b08e1d2b8e57b402e805b00b2367c6a3831f1b8e08f400055ed8056058470e82c7011157a66c78dd7289e34d2af0c5b10356167c0d68ce5195a38a4706802b1c3a107c1e7805d2bc257a413b8d8b03a64a3c2428def135a26c405a8027009a34bcaf587b9010d57ae932879d029a0f8aaf4cce5195a38a47068e1d2bc2017420f802b0b6206ac2cf81ad2bd2362c0e9928f090a37bc5cc89b1004e01340f88d2f1822054c043882307c557a6af0805d083e00ac0d681a9046650fc04494871c9a1ee430e87c311ba3444adf810d054236aaaf0c05d083e00ac0d581ad08a637bc9478d8b0466521c30e84b725ad571e65492851ad54f7e21593df1c2156be14486d4ab531214369554b8df632d2a92c08925c22222a47c04f1a51157602d855d1111518601594611b46366c6c0949327bf495c9ef54618056016c04487b90f6e15548fe88891b1e524c6fb53779b46366c6c084531e6309dc5cc4e01825a285a0b0cca902c235aa6e8c23d1ba10586001837306c2194c0b082890d2a4e0c0f5869c99f333446d98d9f1062340a65cc2a52b8d22e6015803119b118d633e8cb882c3000c31a81611c0233e4001865306e60da445c9521054933a66ad84191abd33061b08369077d22e667c80030c6a05843298f3119d2571c1b083691982290c45c92d58cf61a5245cc36106d24b1445c84dea563094c34e4f31ab8e04b4644cc89057e0ad45174cc1ab9219f410c824d077d32f65238c998b7a324e8e7952510d1322651582cb148122165b682cb17a11c5e33692d68d431944a4346358ca611cc369862d264d058667c8cb5190e000c329837303560da40d68cbd0da21b5435086370c7218b4013871702c23254152866f2b8e3224050811300c218d4798821b044a56dcad28c988c6b128c9428ca082c333e40018653190e32f436a86d10d4218b40d681ab0c7218dc0138717193a324c34c81ad0356000c32986d10c7218dc01386350492014c660888502c21cba649c44b006e0864ae38249049a32246498c990142044c13b8651291e323695880c28e2f327465a837306d2323438b8c8905520a6c96a4717889650ec650866d0e2e32e612686988e2f1c5c12493768e2f326465c864d006e0f341b0836f19260c240e5827705d6523c5c487ed0fea1e6c414871707d14b5665c836106de0864124824d19263264184827705d62da2646cc9d1972193465a837306c20da42cf836f0b5a325415282992b8e3224030954b009a4b54646852b0616518464c554b992a324cadb94232a5347fc44452d584a61a6265ecc9d196a194c1b983690b3e16b496a929b192a0a9414c8cbd04a65694a278cb9191a14ac2818b73058e2cb265ecc9919821dcc65c93cb0cf21d2465e54618a060bb45e4537786c20dbc7df95bb009a0c2a94dc67d25354b5665a93cb1926199c33e867b192a56dc650829900d2524c8ff820299f351f467c52c5a58a108c20c8deaa58b378c2178e08a15700bc0158cce9c2308cca494cf980064b1468d8ca919ca32b46f7802b023a384467c8d8b292619443fa840f2156521c9d5805b1a2256a46d550ab88324eec7064cf9995a384432f8cf924ea199c3408683215636ac04487b72b7e4b5299ac04d2a514b568fe88651a213846353821b044e08cc11e8dab1b1637440ea86830cbe56ec70880150c7d4b160018ca906e606ac1b081ad0512197c9478cf928c251f46728def0056047499a8e3d25aa086c113823d2a9636ac6e88e5511420c7c6888d4d00ae14e404387b90f6e49943e892c5270e3944a338d2ea5ab1a9c32f8cf9266a0474015880b1c7a1a9c72a92d525de383296ac05d25aa4dda99ad3bb1c1a49d49c1867f0d06013472a8dab1a5e089c99a95cf1a99552e113823d1b560c846e8547da5ba000aa30cca900064b746564cf9835a06ac94793bb19f24adc6564cf999f2106495b8e0c99f34adc6f74ca980060dcc0d58361035a33e49b58ca91e8e4a3c1448d1a9e8f4eec7a38431084a37f27a3cca1082e3272654c00326d61a9c67c83730356) (q (ReplayFast.packedGroup 6 0x10a46f14c878e06000c40385b10b3e021c0ea8d99090a187c9a288a1199a0dcc0d58361035a37bc2298c8707ae009c02180410512362c69782772b4d321e6888d991bde3834209849518c1187e643861f19ca333e37c8cec933301040b1461f810e201c6438999048e333c70e85b1010e201c2cf81d51b321214643899906c20dcc1238289199e49cc09080031ee6026430f8a34999f38c437c8e289333358c043880703aa366400181ab035a333c32f804303f6009ca2e89991ab6114c66649998b62167c242891f05a22662667c087100e321c73081d51b320dcc1b0828924e616c42cf84850c3e2e8c58d8fd908a6333c11a8ce49fb337bc11a8d848c3f187c7ec84531732104c2148e0c9fb3378c2498df69ee706ac0d680270c5218dc3694e6184e63d5c7308dba9eaf010cadd4f3199ca09dc6c54e619c3a339437b8cec9c3b09dc37d8d8e9b77338413b8fda920f241c66c4c87900e19f4043824f2592000a49dcd5304623562403c80712ee201c49d94811abd22de2d885a70b3e16b466e82771b11201e49d8373116e358c043800306d20a8c64388072b9224fc654803504ee364c6c887f10fea1f144148dbb1fb257126ddc65d008a0fd422588dd1a1201145944d939a220a5c6d54ca99b020a5c680493f8d4e4dba403cc8706d20dcc151893b06c222dc14488070c6624ac13b927d1b0d201e6b18c8702420da41b982a312760d8445b8289010e06ac0d68d991952201c013893f2b6a364c13b8d850852362a6c9ca2b01322c4249fc5b10b4e167c2d6893f250a364a6ccc1ab035a0f5402280269953358c643812106d20dcc151893b06c222dc14480870b6206ac2cf81ad090a201c0138d991951364e6c98d9e9b3356d42d885a70b3e16b494293771b2708746c44ca9997202645934c8786d20dcc151893b116e358c0438cdd19a23314667821d02360a5c49f8b29a70649f249fc5b10b3e0114242893f148a291c2598a42927f02645958b2709662ca249dc8b71ac6021c1b981ab06d206b449f893b0546321c6688cc5199e087408d8495052e2cac4b18a470132009a643c36906e624ec15185b1127e0d8445b82891ac6021c2cf8ca91b26121464384531e6204846c08f731a0219d424a80a1052e4e526c9c36906e60a8c65481ab035a01149c180270c72256c37795c8995306ac0d68413190e01149c180270c721ba4ae4892b12c609dc9544c879b0a341c6cd8277092a0a5c5b8493b927e0d841b988b70512358c04380030b62167c6668c871952121449d841d1a3b104c6f7493bab6a048449d8cb9013250946ad4cb994de0304518493b835606b449d8026995306ac0d68045004e32a449dc93b04ee354a654c36106de107420d95131b1638f428c851b04ee3944697830f05e224c2643c0030ca6574434a497786e60da465c493f86c20dcc45b8289000616c42cf83d50c5218dcad4490784ee361245bcd63035a06ac94785b10b3e12140e980870086009c4038ccd035a06ac0e98043004e4a3c6ad8453082626c2403c3d71abd1a860d581ad120a241c013416185121b4a043c37306d206b40d481612b8e021c6528e051c3a201c71886a1054a368c0868299025e34342518a468d4305840438ca52b8e381402e88b71c3a338465495e106e606ac1b081ad03aa24fc4bb82891fb609dc68e824d1b96364c643802707aa379c20c86a0990f0174643804f0832379a6c9cdcb1a5234f66f994709a3b3f6c13b8e05127e19f42d385ad1a3a0c7c190856b1a9238e429f8b1e9a3b3f6c13b836106de372c99f8e35061234161758b12990f09dc04494870f7219442aa8de728e2523a4bbc1611952571caf0867d100e0dcc1b48249043236ec154493f80ba06ac0d68233047a3f6c6e5928f063e0c846f38d491c721064aee480782c2571c654947d2bc11eee113867525ad021e04387bb116e12dc403461f8c3e337245bc1ab035a42ac94788b8900f1eecae3880719ba107c0b08e1d000622dc333866d24ea33b245bc05d25a61002403cca902c2571caf0808708a6201c00186fb25ba37da403c7bb0056058470e8087089632a4ae395e100060dcc0d58361035a4a3c14493990df6131c6c78e150466017496b861d290d1eee043844b19520584ae395e100060dcc0d58361035a321c2298c9d251e0a249cc954a810f000c65481612b8e578404392dd2a950b5e1a88258810f000c65481612b8e57843298087083e1bec95b8e14810f058465495c72bc2021c16b461f892633b216bc0030ca61bec95b8cec810f32a40b095c72bc2000c2d8837306c2167c015808703b608cc9ef828905ae12146f19399287e37da16bc61f010e08cc1b0837303b60a2458b8b9907aa0d841b981db0512058470e81ab035a0b5c0138135116d0b5e1b0837303b60a24119802b02c23874ae3804f07da28c45ce812f05ae34940a980010fde077a16bc233005606b40d4805d290e022430e87b90aaa077c08695bf02a6082468e40878056058470e8ca92b8e578400185b10b4e167c2d680871b12017416b823d25a634f216bc653287e57aa043c61f0056058470e80031952571caf086530b6206ac2cf81ad251e1214043893f043609241298d9f1b8e016c04487b90f6e1eec3e191fd100e237444482d6927f2d34113942f1b3d021e0b0802b1c3a0174969805d0b62) (ReplayFast.packedGroup 6 0x241e0438003010223041b9836900fa01dc151944925ce0974483812f142e33b615a8a14920f0204001807d289209741b4807706e60a8c02a800d118235bc0b095d9120e36ac6c08cd11e62366a483c00300aa241c7268d8f19da37dc798c4312909241e85592e70006015404388891002103c04495bb053e2c4448384311e6151261b4800300ee0dcc03e82a300f601540438d6f2b4e058446095b32892345437c8d10a8934ad43db91fd2bae219ca248e4cabaf36ac37c8db2ab6723046b78f57117256ecad984311b36350c4338801081e34daad9c8b91a9a36ac6c995b2ab7734442188d06ab4f000c03e807700f6015404395a72b76344421b8d0cab772304add84371a9233846d1802b052e56caaddcce51a9a36ac6c9802b2b674f7c3db8d36ab4f01dc03e80551182569c6728d111b56364cad955a79182015403e80770e0650d66868da3256a0a5cad352b5a7563332934d2690edd3d5e23992869ba3368c14b8d0c918335bc10d94351182223c95a893b000601f410d943511824ad449d80031ba2223c03a807906e6169c1b485ad048238346a68d112bae3d5c19082a91c9a15ac72a829b2b75575e70684a31c9a57463419274a56b09041198d8a918323046474f578d4e50d410d836f0b5a223c6e882410466362c32f893b0006007400692e503f60bfc19087129ba309046e8493b809224ea6c1c7950ef9347668e8e289ab305fc0d0493b8cbe0a1c0fc48c19ab2355403788c10436000c7ab893a9ab323041128d589183086c0cd88c10642360c95a55cb88f64beaae2c6ed2593049400148c1ab96086c46095c5012e4e0c96455c5ab8a027aae5c18f043601bc460836906de194c9c983349eaf0a1c7ab4d1d9a3a3832ae3c00d2b8b00fc001495d835606b44ae55c3835606b431b8639004d56ee29f8bf0ab6b0a54ada47f38c9e0bc43f955b5a3fa080aad9d5a7275550c61299430ab53089c14b948d2b4f4b8410051ab8cc246aaad2d1ff2579552e1b98361035a035406c8049051553ce02380d2a91f04ac01f809ea8ff06ac0d681d500fa009aa3ec651007a4b6696c92bca8e316c42cf81ad01b2034c0258482a87f0884044542d85fa149a94cc29f0cde125c94c53dfa3fa08029cac58508114dde24a8d5ea6df17b40de536b821e042272dc41f1cb54cd6006810ca5eb01d408652d39c6222246d152a98b9253ca8f2d1e507714a3e21884391bd549ce5a78b2701de2a727ecce1d092e125470a4f7380fa50b2730c5c90edd38f624b8cec9c3b16c42d3859f0b5a343468b84931a11366624a8b2a918335ac1148d54911f089c1208daa910b06a44fe85b106e6169c1b4859f0b5a0aa45108a1701de343468b95c9092601f468446a1883e50fa30fc88f02a90586340931c810f000c6668113023a33f40358c8e8007000c043861f12321a841b9836102c2221414481ed03d61b140e9825527064c4c31f83d71b32321c0d581ad013a23026ccc003010e187c48c86a106c20dcc442828903d64e0c0f681d326260584362863f07ae094412a8369077e321c16a8994910b000c043861f12321a840d58369035a36640e9865f0086091c12a81fd004e0f5c442834d190e2654164893c910b0f5c48c81ab035a221464388c0910b0dcc1b4812919fa0a8c1a68c871aaa0a5c4424d998006021c30f89191ab6021c30f800312321a8410d8161199a112c01b8d5304ee524c3f887c511ba36626ddc03d0ca23874a494d99ab6633f24b0c3bf19110586001808702c2187c48c86a10132136a403c961100e105c2168e0892c3378c6f784211bd5201e4038e0c82c306ac0d6816112bb18a4315802682c3000c043861f12321a841b981ab06c206b46cc80270c6e257412a816092bb06b40d58d99004e18dc00186d3035a06ac6cc802707ae4e0c00180870c3e2464350837306c20da414482471b7625746f18d9b1c7a0a946fb8961053239846834dbb86e60da46dd83d71c1a36ac1b98369054a39344b082991a223986251896692bb0f5c1b983691cc20a944b095c912ba105c6ed4e61a70638f61b983691b7756cc151931c9b33000c1b9836103a618e40b049198cba0114aeb46a18d421a7430f808706e60d846cc81d303aa0a24ada8905120e246413b95b303aa33441b4959f198a0a5c48549198c66074c93e8e3d123136666dd836106e6021c6cc804305121a8434e8e61199a356c13b8b172b964eec9b54e618086354a6ddc0871b32010c35082351aa5366635081ad0356009c6cc8629046a08fc6dd4e3d882e361a6ddcd531ab20d140fd4d9987ae1a7448d8c87ab96356a403c4151c791a8634e8d6a8c3f021c00188070c3e321c3508e29049e4d12350c087100e07546cc8c871bce06ac0d68e610d42010c01383d71c0a105c48d823f1b960c841e492f51c711a8664388070c3e398404381d51b32379c00186a70b62167c242837306c216b41448dbb1fb608d43508b1900822c5c1ef86d3163a196c2954e61810e201c0ea8d99190e3384001861f0d4e16c42cf848506e606ac1b081ad0496091c1448dbb1cc2009c31486d29cc33f6c6e5836106de010404c8d29060e570c17480bb1459321e043880703aa36640d581ad199a321c10d824f048e39841eb809b004d39863818def1b163834229803704ee194495e84131c3b495c1f24d2f883a))) (q (ReplayFast.packedGroup 6 0x4bec433810f2bb202246cd94791a0d00063818103042223046b7837306d206b40008ccd001a015403b82a310ce11ec0b095cb01b6043c1398287011251f46548ce490cf219c6d14ccd80021c0c08182111ade3334418c8311b46016c67d483186e60da40b08831054533ee3358cfa90cf343408b95bd10cd33ee4608d6f06e60da40b095bf0545333600087030422230466795c9199a015c6728cf5822e0222672c7b723fa1234aeb40018e06040c108800119ca01f408b8ccc99cb01f49dd4cd9822e3432000c21102060f5ca3f80470d1235bc00086f924ea34d2000c8c10206084403e870300021ee43db92650fa2207c9dd807d07ae51fc024804701020dcc1b48ccf05523dcc131831f0d12388403e86f91cd214bc4204ccf81be333637c85b10b4e167c2d68d17106238c23fcc05b1aa91fbe6c28d210cbe24ec14381fd05fa0982081c2111ade1fe40818029006200bc3f788618902356a3f7c1ad01b60a1c9bd8d84820723046b781ad02061c0c3f7810f01aa572c0698ccf04e60a1c41588611fb51fbe3818103118235bc3f7805d01121ee49328ccd199f112c6888906999b230402e80890f7215549328d6f016206b406d8273050e216c6668fdb2bb236123f7c8c11ade06b4702847b2b96049c06d8d0904e60a1c02b8d8701121fbc42d41039ade1a9c460800d19b2333c22580cd020649946888703120d3366024800d118209cc06581030aaa216c6a9410382061ee40454103835a06a402e805b00ae367c68482a10205333e0248047009602c446080d9021e333c3dc808900ba016c02c8de31a4a361c6cf8d470c8a522c18f8dc6999f23046b78555199e34846c2864703ca1b4c178865b1bf1333e9328d6f199a34947eb8e190cb61b4a666c8c100ba19a404492d70f6e4b0c666840290c31ea442d47f984221fe40878d6f0b62169c2cf85ad022e048c37c8d171c62572c00686ec8ff308444308ddb016223046b781ad00ba19a496b80890f721edc93285552586100c37c8ccf199a37dc3fc848110b6334613980da999b178c3228703199a0f92667c5e30162012c0248df71b1e1914a218703199b10fca294ccb850e3f6a483c47b0902379a430cd6f005200c401786f90ff306b46fb87f91b1d20c609386ec8ff31204389c28701b50846001821100ea1c4caeb88c10006084403a87131ade241c41888610ff200ac66747f980060154460866b010e1fe2430c00300aa021c6728dab1c9a00aca92483180060034ad388312b663832418c42510611c4e4838003001a35bc66587132b4e51244188e0c8e2708446b786a7000601cc03a890700aa021c46088610e2633746cf8d47005602243db91fd26711c4e460808700060154483821100ea01cc6b786a710c233346ca8712999b230401580890f6e47f49618ccd1a7e297c2464ccd91821ef49b086db1ade578c93a48619c1a33946d58d4d005619d443080891caa1edcada9540999735bc3538003042201cc03a89071182332c6668cd11c1a36ac6a688612a823952668c9070422332c04388c119a22004207800099a323044838211199633346b786a7000601cc03a954119a2367c99c8d4699a3000c108807300ea23043818da31a92218471c4ccd800601d402a829519a238346cf8ccd091933460018055010e33446728dab005619d4a1b4cd180060154043870319a133360018055010e2004207808900563332668cce11b4600acade848c9997396c71484251c091c4e6728ccb19a233d421288608423241c10887131c1a34244608cdd1ade20c49d587b723fa4f4c6cf95d11bb520c621b8e0508623d5c6f147138422241c0018055001a021c4608831084a19a4add8cd90056022496b87b90f6e49949618d4f0e261be468a471380f233ec36d87030e25353e00180791ade125425187132ba2353a389c05500361ef43898dd703fe578c6b78de71c6238e435388631c6a1d4c1908dca9baf07fcaf1800d1ade576493a8df68e2707fcaf18d6f0cbe003400e836f0b5a19141f283e7089613dc7388dd7048a07ec17f83210e26577c7324e71abc635bc3a98e709baf49d46eb4cd98cd210944608d6f198a4ad43dc87b724ca4b0c20084030936128424a8ce12bb222e4a2b8cd8ab771094001800d118235bcadd88b90056331466892832bb23382addc003084a015404388c101121edc8fe95bb26c2340aaddc4250006015404388c101121edc8fe836906e60a8c460842527a61bac67c4d118c8a0f92418c00300aa003404388c11ade3394688802b2b6602243db91fd1062353403c8dab0cea2192418cd1119ca000c483808102ca20c403f5079852a4c72418cd6f001a56cc4188e4d0d0633b693a8d6e8423241c0018055010e23046b7837306d242acad380890f72155467682111ca3084c1514ced9c1a22dc42d8d868423000c676808104ba08440438055118242ac6b789072b4e02243db92c31ca241e47989485199d41e698e8d6e9ca3000c040825d042201e40438055118242ac6b789072b4e02243db92c30f72155400d8d8b19ca34446a69493290e20c43de8def0c9e393472a90791ca1569e9738003001a569c21295b3a892107c71455a79c1a10dc2188e051bc6346c6ed5449884a1064aec8dee9e6334042968d8e9c03128c96b4ced8102021c4608e0125ce021c040812d19d9) (q (ReplayFast.packedGroup 6 0x14b6049869c893f23042968d6f035a034c143849e8a5b16c42d3859f0b5a36cc6fb8e311c2a509c68b449fab920dcc1b482a50dda127c296820b0fda47f444492d30236340a296cde70236341a24fcfdb02363402200c12b2b9508460008c8e841700f432892bc805323040008d6f00064dec105803f10ca00a2105cd6f0ca64e0c34a40299942329465a8c9d192a104c8e340019ade00041088d6f00024b746b780290416100438987f9093e0a6429647f99b3e106420f8d9b2bb2368a389d2c52bb256b2296cd6f0052082c200849f06e60da4152800101022304296886726f64d8c001808700aa1bb409780730ff220042078713005600b466347f991124b4c20f8d9e8e271c4c20f8d371a8d1c4e69b8d488ddb06a40848a471fb238742518e048a5b35bc014820b080257646744521821e572c043449f9c2a106420f8df72bb238c2200cd6f0fa20002105cd6f0002194c96a8d6f000200a4290849f2bb210044608de30a5a000c043805501121edc8fe88850b4e10042cf85b10b5a35bc00080290a4257646f1852d19ba127c04388c10006015404487b90aaa38446c487b723fa194c1058e1511124a6c6cf452d918235bc0d6847b2b96049c06d810f1a120a1c02b852d1b0d148620085211abd14b601780890f7249940d6947d1996510a290c521005200044608d6f07ae51fc9be88610e261bb408787f91ab60f5ca3f81ad0356009c0e9852d006202243dc92652b7e18741f2844b01b609cca3e8d528a5b14b46cd471387ae00a4a3f871300b6015c681471386d20f5c014947f06e60a8c0d681ab10c2009c0e995c30a4200046b7937d0cf6230437487128a5b06b46c0852d199651f2430c521000235bc9be83d7005251fc460837306d206b402a807719b20a8c43095c90e2624ec143825301b6112c483803101121ee43db926523fa0f8c1f288b909ee18749a882031b7d241e6cd8df71b8619bc43948b980620f9430e864d040636da430c67b26391c4e66c87130df6379c96980312b791c4e0d68d8f1bee00bca3e808904e61ee406d9265288914b66c08d9b005e3924a214521880200a46b780010ca60204460837306d2000c043801d0a5a1484430947f00ee0fd438982a3025e4b9c9cc95c928c2291c71e8cc490c3230401484010006021c29680551ade00040408cdd005602243db91fd10c2221603a8d9f11124b7470a4861810e0dcc1b48d09025e082c70a8fd905524dfa389c02900060074000808128fe01ec03b812f0e260dbe1b7836906551c4e0018087118235bc1299345110914b602a801d1c0a51fc03b94348a434b04000939b080200046b792dd0df63852200c029000206ac200802b005a14b445c90ab198e4d8ca278ce319aa14840b183050e251486000852d080200ac0168cc711724d8c67190ab289e335429087138eaa33c2296c401005e354c6b78029080200c40d6828710c2036a24fc02f006206b4aec88b91b0a11ec389440180ba00a44608d6f035a334467684012bb211ecae5812701b6043c139828701121edc9618f3128fa341c2968df6880333b4668805d07f600a400088c11ade32a4667849f19b202243db92c31e62100470e8fd90a5a38c2200c05d118202243dc92651ade06b496b84010cda09cc06d844b0902510c6fb449f9ade333c0ea80b1118206ac0d681a900ea4be4013810f07aa241c02e88c101121edc96187b924ca38c46f38fdb0cda510c32892d7080610fc24f9452999f092449d4ca980ba0dcc1b481a9054a32a4084810f01121edc8fe8cce995333941fd8cd925ae38747ec8ca91b4533660918cd899db000433b8cec99f306b406a86cd01a5082e33b86a706e60da495d93450cee1a9c105800299cb19b433a8db299a335bc00092dd00ba230404380890f6e47f43298cd12a420fec67c95c92911334602e808701121edc8fe800300ea333e6b888891aa933361f292572579332e2258cd092ef19b466544018f721edc2aa92c30802187433692bd1b1d00a66b78001042200a2483cd710e2f124c38b42118cfa4f2a014c907042235bc00088c125ba0034001804b1b36367c20c80291b6625dc3368d031997045c7004907842235bc00088c1120e219496e81ff005200344bb8ca91a1234348e38d149953016c0ff811701121edc8fe92c311124b4c9df8e1490cb0034001865310c9241e00680030096194c433886588f64f2c31686d301962192433c867083210ac70248679bc6107c6f3486588f6136a420c6cf01a21b42418c65128411f4633d93ca842300349428001810223046b7821100024dec6b58425086e10c4a31928f120e378c418800d0052011c0248f471a4236146fb927b0c8e341c02b8117010a15743dc87b71b3615543e88689108207943fb852f029605ac6a1483187ae23046b781ad28fe572c06d8d9b024e09cc143866b1a0e3614432802f23fe216a3f7c1d30092009a000c0011ad5040e24a92d6800308440408d6f035a040c1eb8703000200a4018802f005a51fc48387ef01b6333466540018e06040c1088d6f0002219c654883110ce0f5c1fd947f009637f2654c211020600041eb8ca928fe012c9d04ca98422040c381800110ce23046b78ca9199a1be47184ca99b36333c02d8d07022e32a40444ccd8cba21c2654d5c919c9219e6b789071182003402a807d00ee) (ReplayFast.packedGroup 6 0x535272dcd99115539569a585669c7b3354a4d81ba9c7316642d4848a9baf07646eb4e35a3ea49e49b74e318b921dbc92c89609c5347ac3ed85c912c21dbc05886b3282538962cb95149c4347ac3ed83970b9233444b0876f06da535a6e3c76704d60de2149c5ed1b8d05d60ba82929c3b01ac04f4e19872e0de418381f125ed05be0b79504897b12f41fe84a69c2b069c0d0806d013d38460d582df242938362e4838f1c1206ca6f7c1011bdd382692c92089c0b0db41524e01861a33c42944dfd873e0e845654df986da0d7c1b98dca9bef0db41af83089bdf03fc0134deb82ae009a6f3d01120ae1d5c8264de386120c2c02681f8929325244a5863e9bb71aec5d44dd785be009a6e8c2cf05922c826e5c87727920de2054c0a92622488a6e3c0e103790a46148830e9b870de443b826b0c7d0bde1cb82f69b7f241c5ad4db380960fe26d5c2cf057a2cc26d3c4dd2081368e0718d9f8bd606f26cdc1f105190bde14582f706f1366640e83b89b270e840de4d8f90321f6c4834d8b8b52120a6c4c6b92a99361e34790569b0b09b46504d818b9255e26bad2190b924964abc429186da0a426aac2dd27b9353e133828a9a9b08cca434d49807251ba45bc417116d1576113855c9a8f018494c4d4380b656a269fc4232ba934de11a94849a6b173ca8b487380b621ca68ec3a72a3d1b1632786c490cf219c68e42ab812a0aaa697c4b52b2934a62f694dc9a4b0e5ca7e4d218076500a68bc0611f6113a61e984e885b7074416d4265839e0992670c38b19c133562f68cd492c30e3c4b04d1580e2523a687c03d2885343603494889a13194c89a4d0780763f5a681c22927a534061eb93288f7b019c3de4cfb875e4c0a67cd0ed0e8a1d343a590ea88fb197c23e4cf180a24fea676c3952a9d33a6028932099cb0ebcac44ce38b7213242fe4ce18b8e568a66ec5f10b0e185266cd28726f60a2266ac3a90f0933461c785c90fb647ac0d994f92411333e1cc815f0e520c2a666c2092629241e2e389069997177c2fd4cc78bb633162de85fa996b0d9c1ad828a8c3f0284019861e995317ec652d29f0f0932861d89496993b05dc1d9832a96530db41ae81e90515290e1cb94d1061126d61c194ce92c317240da495b8d9a1dfa483c0bb036914ee29d87a2918307a4131447d80920a1c0fe446b88d611f42d948b98cb6577a45bc0310c8a19a404587b90f6e499496183e70ae25792442c3b30389123602d848c90c300f432883e68fdf06ac0d687ee8ff3196c9a747138ee61bb6307878c8d8b0bc40f2449f8cba487a200c00d24f9084623986ce805301cc0864001800200a4647409386a60962014c211005201ac9644029805235bc24f840100e21b141b483731ade00a4108849f080201bc151809300e223043768e091a1e37ac6d38919052e366471246ed9ade00a4108849f080201bc049806d00e2043c37689190d951bb62d385ad0052158c1b48373054623046b786ed26f61c4c7028dd11a9214dc597471380aa23046b7841b0866342466e8d9f1c1a028496e92991c291006ae38003270610049bd927d0ddb1bb47048e05084e378a376c6ed1bd6106c6f346ed882a104c71246cb9ab61b166b384151abd127e10895c71ade06ac0d680910006100467e8d63093e009c1eb93771109127e67e836903aa567c4ad82971aa9084646080290422000c043836900de0dcc03582a30d8a127c0388d6f1b261b2c04a8a1c8d97201c48c8dd1083a10cc70446c5812a285a24fc211000601c42d385ad005201b42b1836900de0dcc03582a3010e23046b792dd2b92127c12a8a16893f000c038806b06d201bc1b982a3010e57243fc8a431496291c1fe88b68423571c0148d6f0b4e16b40d6840101a621849bd827304224e0c02a807100de01ac0368563112a1b144038677093d1b160d680d304e64bec22588c10a5a1c4a108cd6f2b8e06b406992fb0d964dec4308cf9080200a410886c52626027c37683d728fe096c1a8872f1aea35ac3a88d668ddb4bec6b781ad01a609cc22588610052230440386ed1b1637bc296c6510a591b16ae392fb1ade06b406986c504e6100402a807100de01acae0849e842335bcae392fb035a034c36586948053084401480712b8e2ca2432c0cf0d9d148604f819b04b500a60008c8f10ca35bcae380290a42000c9bd88671abe358c44284952b8a33f2442c1ab035a26d44dc802690cf34bc70284171bcd148601488650a421c0c702452180d633f4460886500520da4037837300d60a8c03680552b8e35bc0d681a910ce49cc2908093010e046c9bd80d301aa21846f3827308963f6c322852c90cf0f3c4608d6f082e10746f38da31a921974963937b039a4f4c28d8ce10ff64fa46944521a4e6024c9068a428053571c43280291ade0dcc1b4891908021484001806f00d60a8c433806b19f9219e0378c871aaa502c14b8093148521960148d6a90c306b414380d28e27378c6f38d9b2506341a376c1ad01aa112c06982730dda191429687031fb51bb63818de68a5b00f466640299ade194ca908d6f0ca64adc460837306d20a94014821100d6572437687130a5a1fe6043837306c228ac50b825505111c4e043836106d209cc34e809304ae2582376c029001a08440d686ed04e614b406946ed9ade00a40068055042210049bd806b093e))))) (q (q (q (ReplayFast.packedGroup 6 0x56a29f4c2e1199912f6a1a84bd068e4fa460082092bb912f6a1a84bd068e0ebc0548d810fb2476c70482b3179a0824af18739185217a43c186db054a0d7c1df55e384120ebc8ec55e181be328225ec34701522e1c2e483872482224444d882710a2474490981492b1633940bb920501be2eec0d085d90ada2e7c5d884bd07fa1cf42c98540abbb05dc9c655d78296053c3d35435a86a2c82763d58b02ee3b1c64e55d58512572632f95c8aba30b841bc55cb8cb207eaae4c04303f5571e71e95c5912248a2ae1d1e323b638f41b68e34a4ab099c92a88a30fca38d26d1c0a9170e2b6c6c083a90fb2478c6d18c28ab8348a49249500ab7f195434b862f0e5d56f632c828cab771bcc3b755b58d66121aad9c7e1113a48a2ad6d2430fc956a63ed91eb24260bb490455a78e724d22a1acb6701522cf438d9434ab470e1c2e18153036556567048b94a4ab0e3c2e487db23d6495271ac3a91c6955e66cb92591b11382638d8e08aa9f1c64704554d8c461cbaaa0c7db03654ff602893fcaa4b19543974e198b920e3c70c8960aa3f0a3c14595178092506aa8ac2c105a62cc2a7ec5a3090902a6054945d28f953e60248047060d4eae9d58816a9bb0e8c92d4f3186a23cc26f1c3991bc61e02a6bd5ab25c9035e00b800d01ad39c60f78e70a9ab17b41d481baa9a30e6439485d30f014dbe1d4936ea9370b2462f54978ba2122c2d4852aa917134c6345489a8c2010c18354879c7a205aa42ce3d0fb151fe1c892f0a8fb0b541668b94a3d30a94153826d23d151e636d80df054d51ce32d86d0a8df0b145a4546383ae075415251dfa3ea0ea42f691dea8c30c1c9e481f8a8af01ac97c54538cbe1b42a24c6530d2e511631686d09e630b7479850eda1da1f62a21c04700920c32a1ace0916cd509e16982cd16414a362e8928ca8430034083540b8fb655e2a01c8570a814fee27985b28eb31ce43ac53e985662efa4e9c9d313aa009a9eed3c928e60c1a71ec5ed075238f29e9cbbf0566300271ed1e323b638f29e4c3070cc60c2a6f1c3090cbe378a9dfc3a91b454b5e96b8acaa757476c66a53a18cbe227a9bfc04b263507262f981c8a6fb0b545ca82b317b54b162e88482a43f2aec90f8b769c1338246c04ecf875e475a70cc7e11c313b1e962832e84733b1c75a82391d9d4dde927934fa79e0cba9a2c5ab0b3a149299cc3a723c60a4a998d33105660ae4590533196620b145bb52798bd23142594c4f30ac51f763ca884888c3489c1dc40a9a4f207a4a2e80a905aa0d44998922f061a31240a4815f099a171c05d81b118ae1f7441e8b290d6611841ef8c3ea663517416a80a9021e2ca43668773189213346d34b29965202a41cb895b28ba1e52594d279021e0d440f4839716514b4e3ca9266a4f34b4c054876324f21acc0009216a65f0b549975279a5a6099c93c80a907620bda997c2d316911abe2f486aea65301ac03782a2a4f34ca4969945d01521d8c16a89a9134a49e2994c3b125a549e616e9279264305eca9c42fb86da0bec14552d3a8ba36ae6d592d285ef1d8c1cb82f70516167c17f8780a6271b7c82852e7872e1c9c364877aa5af042c5f942658e72059499841b1817606c2054c0a9076209926cbc38f120d099616a826505822f6a67fc73d1a511e861c7921284cb0eac054410184ca1e82054c34519fe0b5408089a5135202a416e8213042a082493c92d716924c340f98cfd1b2d210636e8c5082030b5467f80a9262602a413387df02020b5467f81a925ce26a44d287df04ce0a8c372867f108237bc16f81810669040616a8cff01520404989d1dd15d1040616a8cff1352269405487df04ce0a8c080835705ba0cb433f92d6a6230ea42f6932f23e94c1636e9060a5cf1d9c97352fb9e4208d476252e78d4e0bda96bd2790eca1d9c31f48418c5a188c1cb8840a593105c77851dd87524772714c38f1c51493e16e832aa1db17a492740a985aa33fc5ed82b905aa33fc5a48343015138c61c78e309c3322743b84cff872e1e341e24c9b993608fc6574cfd872e4b22054c2d5072e043c1df89a9134a2f6c87692d703d20b74106820f1a4a0c1c97382630caa386457480a901c239f467e8cff023a371c1bc8f2f0c7e011c38592f7027a0cba973c2d525ae0e5c876820d077e2f6c087824f1c322ba405480e11ece3d743a68d289c3307a41cb82dd060e0b541df89a903520b740ab92050b4a386296bc397077e4b4e9698bdaa1db0e5c1df8bdb134a26a496b81e904b2096c16e832d06563494183867921da01b438586550082009c31f81ad1b8d4b5e1cb83bf25a70ae45a452c983e619541844d979bc2396411c8d96a58b1a1c03a8218a58313d42d94fd3a58208dc1158fd2a5833a7410f8e9aa56b1e341e1529ba08a411c3789042a5331d4c828521f874a487a710c38f1c414a3e01f8288a4f3043c90b8e11035a000404380270d660344aa54e19872e0de470c815b25ed21060f8828b10820a228eec26705461f7c06f86db23ba4dba521c1f3148549ce03793cea43f1b7c14991dda3ba47d290ac5e51a39483639c8165066944d62e284550edd43b616f813d060d43ae1c1876ca1571e448084fd9a61a35fa7ebc6df0dd641827d8c15f06193dce0f4828c9e8f0d146ac4f3184123272594d305165239c60ad83069cd30e044834e658bd2) (q (ReplayFast.packedGroup 6 0x595648282c9122932a62ef8ca8ac5f0e044a2557b82ca08e276dc1d31db550362be8c3ca78b033401351e78cbe524216fc2df281942e608b811b1d4941b681b903d0ea6400a834cbd3120e290228bc9ff058658da287c5170a1d370e1cb8dc29e5f40d438190429db7075412c4eb78fb633826f5d13f22e610947804db38cba0fc2157c65d1b65090e0208dea823f58bc1574111823e090c0888f389ceb06540c793c4822304447524243822a046473a423b80e2010c04f411f9ec63cbc08f8e7c84731784abd81ba845b0e848f342238086387210fc21f045a3adc111823b047108b610f8243045a08e275bceb7045e41a210fd06d1db6087c11b82389db7427c1108edaa0db41cc836822b1d7941ae85c906b044608ec766506b9d7608bc83550b9a1163c3c11090b8aca70e5c025804f05215946b288f39023a3a92b28c121024639d2b27c36d06be0c3ab26c5750af23152b25c62f09e9592616f8157028d591e0398075249d59161648a94ac4f0acc5ec5625ac4e5892b21c071026510ee349843a9ff30a6c14b8ff8ac6320fc2fe4a738af215f45395625ac865894b188b14ac872dac59282c5148142ee14d82972175589eb159626ac8318bc311872cac7f15e458542d783d20b5a157ca9b15820abc557563d936a0e0c907563b8bc20e84b1cc5fd0fc606f2b1bca9b155e0b14502563584523432b19c57d0af230eab18c2af0566286ab17d62f152e0ac454a562f856e0b0c555557d8bc20e84abe562d907e17fab13d62714560b0c50b562b85920af41678b10ac530dfc1c18a3cac4f0ac415b8a14ac4b0ae41578a2eac47476c8f18e3584ce0ec471a5621803200340b1561f8c7618a43994e619faa3efc8034d8f871e1f6c8f589611cc202c46c752499a3a49246c4561da4921dbab0dc653113d320e331872e985b30b46418c34985b1c6c6165421801e5082b0cc00f001a0412b0bc69504b507be1a881ef01360962a5fc3870b8652faa8ac5d30a454fa60b893e8a98b0d241e354278d3a415a92ac393075a4952997d42701a303449975427a84e0344a62951485270e9c14955c38762570a616c719185958560ee8fe8a84f0344a13477ba95a55143bd476b8d761daa068c21b01a1584e1c1876eac2313cc0a383710b65224e34288928ed71c6c3b5477187121dc2132c3b104120ea42f68ccd04ca0cb2b07c89f0d4e4c1ab06c357276d376e6ed8c7b0d7a2efa6edc6b91bb5256e1cd895aac170e6c1bc560984120d2c64e55e9870e57a2b03c1531f39581614486a72c07197c3675579803e00640834dbf87da014a6d1c5d10b6611b42954c838e3a320a6c7c6b3051912f61c7957881a3363c0688da301522cf41c384bd04ce580c5a492d71b7e489e9139594ac0712f4af9c39b2a5d4b5e1cd86cd2a3e48ba6d1c0d116ce02a459e83871b4657ac5a44da3897a4b5c6c740d19b1e12f4af980d10152474caff86db15b62ba41c383a31b460ee440b91db0f0e17a4582560185c60cb2affc209076247728e9c20907621f7a387c3a323a503466c784bd2be61c3c1cd8793134a03440878f450242518e26f9040934b099c65040d1897a1c3c6c795f307361e4c1ae80ff134a0ed408782090fbe56acac8933d066a05d4068803f09ba58024d2c3b50c6618e437294628e1f12f46c782670e1e0a240f581d32be61e54aff470f8352363c1da84bd04ce26943b1837910ee57cc05487950e1e1b0c23e83b5041257fc3ef803f0dca19dc12e56019d66048c82049a5abe61e446c784bd134a0ed410487df06ae57fc0f580d1276e353aaffc2672bfe0ed4133820919420b843ef95ab1bdd269616a89a4abff0ed40d48d7f06f157f600f801101a957ce6c795f309794cc68f191db1c691c3e6a7877b24ce07b43879330abe70e4caae52d78f1a5312909c37d2b29363e6c782c125ad48461d592109b1f57cc3ca95f3097a02a4909839b12b657f45e68bdb17da0e1c6c79594abfb57cc25e9213015257f415e8c0cabfb0af41c3839b12b6312448387d923b64854ac88c5aa42757cc0549213179a2f6c60095fb870257aa909c2bd0152303462f83872452539c448889b18ae476c8e89215120e484c62d8c49029213ac2c185d10a4e149498c932aa9cf568c92c94e69b3356a46cc55f983a6075412d55f3abe65452afbc6df0dba2fcaafac03f01a957ce25e95f1875e4892af7c2e1065d57161d795b387260f12acac3a32bb9526e40b947da3b654023d2c3cf0f4950d62f99348a43f130c25242ada3c6476c9b791f501be0ab225ec4bd28f90ab636d82ac9b470cec57444bda84e12f46d183ad072a48426d1cda3059a487a1e0c3ab068e0f029bec67b0c7d368e6d1937ca7a70d7419753318ba61cca6d1d331097a0e541d79210897b50d425e8da329364f4c3eb8b0e932308244c847a580d21e9468647d7876208241a395950fd222a466a91f50e721b6c3eb5595868e0ea42f6936f0376037c0b29243ab2a32826d1c4bd1b462aec0548b87071e490c1d095e8a48712f46d18abb01522e1ca1a8b9507560d1c92195c32b89490e6d18b77097a2aec0548b8724861f949538bb09b4712f46c095b31b4557b6152834b2b2b0db466644bd897a5654a4dd49b177d565625e80a92b2a30341648b86ab2b0e3caca95eb874657a692188192bbb0cec1dc55a9871e) (ReplayFast.packedGroup 6 0x5c9cb8f866507aa074c71952cda59a5c9eb90805b28b65c966fd87511bd95c76322843126e14b363b287632e3e3d5c332837506c616742d5854d10e2149c147971c9b1b5c6cb8a81d32e4236341ea80510cca38ccaec86ff0ece16bc1bb85a50b3a397c70988930e8a416a719c7030ece16bc1bb85a50b3a381c71b8893259936369d68801081e1fec932971b04365c946c68437086237a26c6cd8d0e0637a26c6c05b0062344404484cd1c0e1be437f8e331b1a38bab92d715275a2004207805b2e36086ca2d87631c06183c1a38790ae4733a4a3dc05106ea0d8ca3d53adae36086c02d93acae431d943b1971f85fe320ab8ec2fd19d14aee3b3837506d61a04a4092baae375c541298d6ca8f751ecaec828eaddf5b743408e4f2e36339c14396eeae375b743408e4f06ea0d8c058828f1eae1bec71553cd8eca1d0c29793ccae2b5c546de8260ae2b0dac1b897152e33196434a55478bda551ab8bc73d279b4f3497657158cf20cb29bec7670eca0f5c9be57138eca1d8c396570b8cca1d943b1970aae2319ec13056eb8ec61d14b758ddd0a325902b87d7071bc11bb63b186ed2dd55c363a4874f1ca638fcb85c5190e59516e218945aae1310942188de4ae0f0d8c1b597058ec60efc3c74dbd848e09446de9700adef5bdc6f684291c4d5c0e6e784211b915c061b8836b06555bde21684331bd15bce71d874d1b995b866ff874d1b895b7e2c293c69ce737843a68e729b7b36f420582511b7a1044b7996df1b7a094420896e12de536f61288dbd2dee5bcab7cd6f91ac15bfe20b8d60adfb5bf420e84291bc95bf670384171bd15b7eb6f8dceadef0644b7b56fbadf6105c2108decadf7382c2168de4adef5bdcb7cc4211ad15bde6e487571c155bd637c8e32ade709546b656f1a6c236b2b77c6f51c955bb63b392eeadd71d343a58dce9b7b095412382511b7a35b2b74c7650e855b963118742adbb1d9c3b281d307aa199431f4dbd9b7a37663b396dd0df24bbc6ec56dd87ae1d9c2d7876506ee16942ce81d32dba224c31f86812dc95b9e3a68dfeadcb1be43a68e66adc71be472e56dd8cbe198c37f96358ea6397a6dec7672dba1bac14a96e32c6a202c6de56358ea61bfcb1a8e131c361d5c3818e0b1c461c4c7035635ac6a200441992ed0a5e1d4c37f87570e061d3499e905b1c8e38ec73987131cd95b8e3b387630e061bfc1ab8dcd1bc237543c681430d9d36f63a68dbcadc31d5c3a58ddeadbf1d3472356dd8df2376437f87531cba398c3ab87031c8638cc3898e6a9c83390448c8e26adb7383c6f88419195d190e32286431bf55b6633a821d1a2e47fc10556a3872a5a8ab6bc06f0496027ab6ac27925795b4e0378043048e027ab68c6090a915b3e33091ecad9b0c7c44256cb8d7a1aec54056c98cee1a0c12e569d874616ecb4e56c78af216dc66556c58dbe4a8ab61c38d0d7649a2b60c5f1075e0712b5fc0310c920f9a0f3c65103cd545e17f9516ad7b5af4b5f8efe8ffb345c46e87c50ff94afe95f8084ad7f443c2179156ad7b5af478b8419224d5af620a84231ddd4e960158227274950fe017943ead77016c1138088a5db19d49765257807a495ab5cc2eb22313fae7ea8feb04423a7ab5bc8a323d64aa2b5ac56f198d58c6b189530ad670d6c1ae841127620caab58c5cb0a455abe2f794fa994b177c65256ad8ba2148a0f3c1e707d129be26784d514dd5aae0378218ad53033c14656a7807a510492bd25707d15a9635e8b22ad471e2c3be51ed8b9616048f64291872e07a414856a18b9217dc92f9208ab6b21ac3ed91eb12c24aa405895b4ad3f4b440dd569d8706332c654886b10ea47ac40e90eb0e920ee2a78c2dd068a53c2b4dc3932a5d5a662fa8794ad2f19ec20456958bfe1194aca56938d8e1c943c055dd86fa5772b48c5f52d1f1e544ad568d8bb615d42fd568b870e06ca0dfc3a9037d151639e8544ad130e9c65455e3868e578a0d8c5c7036122de02e88b6a4f7520493d4d3f805e34fab33c3812ccd4fa61a593e882df05640b74e65874e399266ec5cb19b91b1601c86c4ad0f0dcc00086b306c20a3ab42c02f1fb552762f6949ca61f00f498753df80be4f7a423c3a9108d4fce0b293f2910701a444152698b7649a2230c38108c1290e32a8a42ad070e8c1d38b24a543177c95085faad033b8c2148f0eacff0c249f283069f1742ec7c082991f1559f61c581b4acf70d6c19756678716599ab3cc171028d59de00b800d01b51f2e0ea87ca88c311840da42df82ae0b7ab3ac51906151afe92c86beace71f6c4b080b1072e0a3c1b68cd0a4d701ec93550b9802e00340694a239452288c92589fc9ec71a2431f44818bc21f643ed91e310d606f408d85fc855f12041574e7da17239f40918f62aca7594c1f95645ac6e3b8cb228f0eace316a42cd8526acdf0e643c05631ac6222a2652cca50bf959b62ef9530acd72c8c1648a289e73116c79c565f83a6597ab34c3a32545599e1c78b96accb116c4d856638862444264dcc9b047a09046e95661870206d2b1bd637223e10648a6565f83ae0a2ab2ed6371dc6591620b8ef2ac6f1094218910297d716e42db8bea8a2f58dcb2282cf0a2d5916b2289fcacb71acc00042df89e60b7ab2cc17f249d3d2e13c82771e95595e94383f10f3e1984186565380a2594a17dc39705f5))) (q (ReplayFast.packedGroup 6 0x33dc6968d130c460c8c3a14cf787f61d942d585a510f636a40348d07104247f496190fd25da14bc99e8e4319b71b8c103471f96ae2d4438f8b3699873914655c66319551bb666d8cc30dda1d142418cf68ddb1bb466d4cc38ad2396439c8cc32e4239ca691ce6f1c06363469d4d13809a513267bd7211c89336e2b48e3f09063962376c7390dda39ca661ce590e8a39ba047c22b011d32ae12287650ec6519c9a2872c993f1d9c3b186ce9007120c711407d80fa15a6122869c8907183c3b1878c853f09142d7859d090a24ec241407d80fa35b2121d7091946105c64f407d80fa090c6b084251921090e03e82450086090c14f95cb27fa15a470796fb00de01b41b58371033632ac6e44569848a0a7c9fe80432b96090c036806f1aba105c20a8e3f03365c02244c6fb1c2d0a7e1b5824300da01bc00e807d0ece1d941b881d3053e15a47078659091218fa2b4c24300da01f4037836b06e232ac6e4819b0ad10a7e121836b00da01bc1b8829f082e200c655c3370655200e1b183710ad2066c0cb8dc526820c2a2b4c07d0b3a16acb7d97030a9a0f24a16429f84860dac036806f06e20a7c6b684898cf20cd214fc36b06ea090c035806f0546024400e82450ece1d940e9863f03e6475cb124243808601f4122837506c6090c1ea86290c6207e40fd8489291e0a3c14f96fb0d3238fc70784151be10a7e1ea863109120d8c1b8829f0e264cfc72c96ff07aa3572244c36306e2200cb7e829f267e383c6f884131c55090e1228043013e0dd42d7836306e2090c2b48cab0912330c9fe4cab8b5e0dd41228043013e090c2b4801f00fa0d8c1b881d31006065c0cd8cab2a3a4f740fa4cab848a010c03e85af06ea027c12185691006066c0cb876706c616743b18371090a336ca4493c90d9e0a3a2b4d48f025202ba121c24500860dc42d581d3004e15a4244948f19b6090cb3c47a5839a1e92244c2450086027c03e85af0b3a200c6789287019e122434e86b3195633dc70384211c5533de219841b1c1d32ae7058e3f083a3902401c8031956382c2098e269957109c20a8e06900737946f4841b1bd901f66558803048a010c038823b07ae0dd42d781d300fa345409480af004e336c16f93c699b709141ba836303ea07ec32f828e8ad306440cb814680fb01f465588030dae15a4b7b819b27725b822b4ccab10061b5c122830507ae1d9c2d7837706c616942ce83710b56074c33293fd0ad2224c0af8cc30a4e0f2438190e499874d0414f4cab80fa0c146558df1197f0c1412296ef19e132ae03e8437087209146558cf12dba32fc3a687452dd65c84a3d8e36997f16941eb81d30b3a1d9c2d783770cca224c1228cf128f638ea655c7651bda32ac7198dfe99571d343a28dc52e4237ea645ce67105b1d14731480383a601f464f86650b4a0f5c2ce87670b5e0ddc4498cbf060a32bc4168803194d20b62a68433195614643a28cba90070914310d47b19e101f61eb87670b5e0ddc2d2836b0b3a0dc40e9807d0a36224c310807b0669188636b843103a601f428d842d085218843b383d70b4a16742d78377112632ac1b5837108160cd2310c1d30eca1d9c1eb863f0d02199c28d824506ea16bc1b885ab008608ec0fc86210322065c0a380272a3a02bc09493c71b4a352c695852f04524cda310c6f91c850a7e0cb819b061501f636b842d0862198c32f86230c8a0f34188941500aa01f40388c97195632cc65d8c8b0cd64aec65b86a3053e18849668cbe8c43073438386210ddf200c10346d7860a35b209bc1cd05ca0f341ba85af06e216ac094812b1a26339c0578061004e090c09b81471a62187c0c884ff1c7d0c160e9865926f909161828cf7048a09240e9851b0cc635b49d68d76860b0c146b0451b8ece1d941eb8f62860b0c146de8cf7048a5c1c66143e38a9a146cb3a430587f633dc12282491b7a0d8c1b8830507c6108c20f96db0a9a38fc71585190a360c2cb91447d86c60dac30783bf26190f8e67b8249060a1d9c1f186670cda393c10486ee87c733dc1248245060a374c02e821b07c6198c3328e531be21d2401886d687c733dc1248245060a374c02e821b08fa37c401883e31ca61d2436bce572e2a14bc41695e487c700c467b824904361d9c3b2876319061cb40f484f701161ee493296bf07c6392c22586d688fb33dc12482451ba61d943b196dd0d0e5c3472b430599ee0c14b6e868708fa1d4c3ab874d1c8e5c2c736447d99ee0c14b6e8687048a5bac6ef430599ee0914b87971b19ee0914182847d2e0e39ba23ec05d04361d943b1866328b61ee4932872d09ee5c72182d71b1bf61094334805d04360c146a295e4860b20d43df808b29061bfc0168cdb1bea348c182847c9a8b33dc21293a31a8a0ca4b7353a38a5e1d943de93a31bfd5c6e67b824527595c563b293a2a75b1d4cb8752cd8eca38ca67bccf71aad363620b8d0684231d9c3b187030dfe329c1088cb299ef36f4b8a8cf71b1a330a719c6850aa61d0a6c6c763068e1e3a67bd7152e425c6c9d68d8d084a1bfc400840f00b64e943b3876319ee1d1467992cd1cbd33deb8d93ad04363634212805b2e2a1be437f8801081e4e947198cf70cfe0d0cb71847d19dd33de3b3876320b633dc966c28728a538ce3b386e5279a399a6c6d3ad1002103cb8d971504361d943b18d8d259a) (q (ReplayFast.packedGroup 6 0x91403393fd06c60dc41f1802b00ce0914678947b04221a747154211842200ac122806719e251ec71d93fd05fe1d1471b421180ce5b7433f867900560914678947b2dea38aa015c703005501f61c7920f255100ae01586d700ce5b7412293fd00fa153414f821102be0d8c1b8830b26821a746e98e3f060a36b4343874f1cad0c161129389238e395c33f8e4e853f019c2a692870056091433285ab0792344c0cd939e805700ac03396dd0e0632fc108ce0f0cee1222015c21100ce5b74015876707aa1d9433292e50cfa0a7c64d87030e0209147258e4f12761a84673429f848a019c9fe82ff00565b7433e8d6d00ce5b7401586870ece0f543b2866525ca1bdc645421180ce00acb6e867d0e0632ba015c0672dba199401582110df632bc33b8cb680571c0403396dd00fa091409187030df600ac7278e5d1b6a0a7c182402b80ce5b74333807d048a19dc7258dad1276339c0158a5f0c850c1649d8679060a399c0158882860b471c677429f844e36d2117cd13273d04de03992f880cf0a7c1828d6d0e0611f4117813700ce01f4122851b1bca383c1e686490cb215a4a2797211a4e386c68388210d2e199c33b86790cfa385c70f8da10d461c1c0e6879a8ad3019c6e488031c1615a433c874f1c3d15a603381370ece1bd43728e168a370c1423e96ed1c9e08bc37a813688fb08bc37f8136853f019c6b0413780ce04dc6f28e13048a0a7c65191e704e624ec66f80370ad2383c03e847d0896344441287c511ba342c0948222853f091449d8cdf006e15a4707807d0ece047437c8e1708fa4b6c2258da11a22208cb5d413780fa09143b3876503a60f5c182829f1be2392c49d865f19ce146c31f80371b5a199c3408e4f0532190c657804300e208ec09b81fa8c87089c08e805b286d0a7e3b392ef053d155e1148d56853f0f5c3b385af06ee16942ce81d32dc61be432f88931bb2399cb90882c845f019c70383051c5608bc0338e07060a38ac1eb87670b5e0ddc2d2859d03a6198c44997212de508be71b87450ea238ec9668e2680cf155c3b386b525e6019c14f847d045e1c04725422f80ce0a7c23e86b5045e09141ba83630e3e1bbc058828f0c86010c1ab81f88c871bf4321471f8ece0dd41b586e50dd61a0c15146ef845e091445086ef00921ef4120871f192d1ef6114822e8e3f01ac092809e8ddf08a466946b58df6019c14f847d0e0239721f2c063092a4f52117cd5d00ce0a7c1e7807d048a1d9c3b2876303a608bc01d86ef0c921c7c32c87bd08a22d7448f891d07ca18fc41086670cee19e437986b51cce1cec3cd47bd8e3e19643778649045e00ec0a48067053e01f412288352e2613dc9a283e7104220ac96187bf2bce329c0c893931a961ef471d4835829216743b185ab0a5621ea38fc6ef045e0524033829f048a16743b185ab0e3e198c29588350dfa21ee71b850316ca1ae45ac48359c56394c228850316b11c7e3778649045e00ec033829f00fa09143b387650e3e38ac228891f07ca208437991fd1c9e4b94b78471f8dfe1bbe033829f0ece1d8c37796031c5d1bbe033829f0e0611f441a8e4a88fb1d9c3b19602845f019c14f807d048a155ca128557048a08bca3385ab0b3a11f42918067053e01f443d82450e3e1bbc689865f116f1c0c72546ef848a519c45b871f123624ec377491b9baa1d4c72548b7848a397c49d8cf28e3f13dc1229467116e2d3438f891b1276193472f4b4da89e1964122836b06e206449c9832e923701f4122871f127632cc02e803126e2048c72448b780fa091443dc451169911f623e855780ce359223ec22f00ce0a7c3b3876308fa11442ab86590d9e20d632c807d048a1d9c3b281d3123618fc33e86771b62471c72e471f8cb21d9c3b186cf19d5155e2298451048a519c2ab86ef048a519c49d8dd52c6a392a377ccd719e61d4c6734557848a519c03e87631a260bf432f871f1cbd11f61228067053e01f45a6422f80ce34ac117829f00fa09145a6422f848a11442298d3312763322033c0670ada32ac37780670ada5c94033856d0b56167429186ef045e01f412288b708fa2d4427e84ff1976065469c447d8aae1bba117c569045e37c4033856d00fa16743b185ab1956148c7298c6f0eaa13f43a38c151ba6395c17e8cda845f11f4033856d07f61d942d285ab0ea21d2c6558cbb1cda08bc43d8db88c870904659447d80ce15b465585691ada019c03e86690c8611f46fd883526aa35442ab831f045236e22abc47d0aae019a41ac07d105e49946908d39032a155e3ab8ddc88fb1d44033c0670aae1bbc23e87531b9d11f6377855700ce11f441a44998932202223ec06708f920d63a98de08ddf15a46b646ed80ba00b404545579986081e2418d7e80cf33dcb908067090639ba033c6ed1af633dc2b4807d0ece1d940cc8cdb0cd2348c3a1852f0aae0c840338069040e4bb43738835052a1bba033cd9d1a3e3504683806727e1348e67b84830d0e370433f8cf700fa15a40cc8cdb040f33dcb9084831a5a01a403e820727aa348c4174d2d9a461fea103c06919ee19a42418d2d040d348e9328d229a5b1b847354cdb9be234c4683882123fa4b0c69686670d0e19fc6d68e4f00d2336c87e4d2d8eca1d0c297832125da36b267bc6ed0ad20fec03e82450eca16942d58e3f1bda391c33497211c8a) (ReplayFast.packedGroup 6 0x138437494ec99770f5c8134cb787ae409c31886290d360f548218cab882e405a64dcc9b2222105c8b94c9b883a104c88f482587aa0f5c4128c97190f58dc2118439085e4412637c41508423b924f1c3fd133d079e01e81e6923b0ff44f1491b87aa0f6ca8a482587aa0f5c3188629104a597434a8f0e904b18a431883d712361054412491b8c5218c41ea8ee307ae3b7c21086951dc921fe2168ef4904b10b434a8ef4901b405c81384191d4d1f363c690408d9718dc31883d70dca26e436e902c8d4726e447584950926477a2a7c5cd2b2d113e1eb83d50a9d0bb61eb83d5089e0bb42a7c54f0f9a1a8c3658d5f082627a23e6c3d71ac2105c64b8d6c8d471a8c1ec83db0dd21f34302860b0b651f361eb8c970c411ba61ec83db0c0e18342d946a38a9e0f5c8198c9b082a27a4826454f923a0f5c1ea8d5d2046404c6ad841b115e405a176c44f07ae0f546558c970a9e404c80c842508423a8480b82ed0bfe21ac8f5920903361d4c7ff42ed8a9e0f541eb9013089e325c80c8421202e109475082ed09f60f540cd809d1ffe08fc49142ed8a9e0f541eb9013089e325c80c8421202e10947508769032e3e64176819b1ffd0bb617286290c760f54176872f203d153e2278cab192e153c20c8415082e40dc8218ea90336401c35180b1025625840cb87db0fc23e6c435889d0bfe482417684fa8d47113c2a784171956325c20a904308323aa40cd90070ed2009400e801500463cf401b86a30dd2065c0c88f9b1f7204e43e6886b0bfe13ec4e982e529ce31bc4f647cd8f9a56a4406891a8dd3113c64b854f082e3cf43b486370c521ba4139827b0da2413a374c44f0a9e105c6558c9708323aa481b81291ece1da479e86a3006e105431b86310c5218ec46e87c5104a246c435887f0bfe25244f184a320a21c1437486b30c92504c1f494e71311246e8f587cd241219341f446a38c6e18a4225845b0d9e413a2a7c44f192e0f5c8148431085a3a8c813854f033640022a7c44f07ae325c814842d204e35841ea8c870ed218a41ec863b0d461cb4287874d2062153c48d46a387ae325c3519028995f47fca204cab889e325c651c3d707aa328c809841d2031328e20984292051326e1eb83d52046104c8194c978c6218a434a4c8b88624b22637c7690c5218ec39783d907aa0f6c2e8852b0916052435984e789ce1e825aac2dd072e548a35fc6bf19c12d461a2965886b3073c0e88358902b172440a92a893d3322c6b18d65115e41024d8c3b50389247e73289e288bf02ec22f491d923a247c1ea86070c1a35746ad88c2923b0f5480a491b8c6218ec3a148af8c16181446146ef87220f122ebc3a3077113ee46a80a91311115622a901a892315d44f4444f89f6271c22785c90bae26f4248891b10d62d642fe84b1123a26c425a89b889cf49649544491889e0f5c1ea9017204e124443587db23d6139c4b092a90ba25992248c4fb138e17242ff85fb092226e22ebc4fb138e113c2e4876907aa13dc37790171ad2359c3e6886b0bfe17ec25885d916a2175c46147cd8fb647ac3d0850324111bbe27d8579138d13ee22784fb137a1c6422784fb137a1da4314863b07aa482444d91d10f421cb4377904889f70f541ed85cb09f614943e5c7150292383227dc3d507b65ac2227c4fb089e26f429787690c6218a431d872d0e861c6439e9062889f161c22744e787aa0f6c3ed91eb0f4248240a487150a55113e27d856d16aa26c463788af0b920f5c1e58025003a005401189c70bf621ac3ed91eb0f42258467092092552052401980b1089e02dc49e87150d661e8c27284e70e3625d40aa82912ce6504c3e687cb0336064c749879889f715b45aa89b118de17244e18585138e17ec43587db23d61e844b092092552113c3d184fb0b0626f2637cc97138616146374c978bc626e2645c60f1afa325a5aacb5516a2322c47581a9192e31ba645c5eb13712d465a885cd18df271c5acc5dd13712d562e48b5909622d546458c97138e17ecb508c6f10d617443ed89bd0a061e8264bc60f0c0618246bf88c2991712c42cf8c6f138e183c6be4c6f8b920f541ed85fb2d4221ac38a87db0f420524281852b13792d565aa8b598b920f545a885cd138e56d42fd4b5596aa271c307891e96ab12c41ea85ff2d4221ac38a87db23d61e844b092a9029202c435994970e3226f25a8c3d907aa565c24286b3169b02c4718491f87aa408a48ec3d907aa0f6c2e88523258a121438a86b30162386248dd1eb0fb60f5490487a10e2a0524280852913790c6628183e886270c6418942a98d4e1aac15448938c4618b4369487b80b221ea441c05d005e4b6243dc02f2ba521ce39494f0906b0e3435d85bb0edd20b602292009047114c6dd48038f8a20941f447bf8f7e3ecc29c90308f7f14dc29a8fba8f7b1bbc7cc84fd1f391bbe28084ff203d1b5e29295070a4d019e32580668d6b4004351c753205d1a8694380cf19e118867978621206e108481246218866106c81445698b96184a28dc3c7077e0e543c64489846a08c4803447d846243721f1c675083e048c43943058d4e4c1c36742458d1e1a345aa42118b9e5a8a033c27904624af2015c21100560c1471380672dba09149fe847d1b9a0bfc71b87510e8e0f8a23ec74f0eae0f8e71d86791c550c16122862100cd0a7e0a186148423)))) (q (q (ReplayFast.packedGroup 6 0x4efc4cf4d458b7a351266fd1e323b6472466f95309ab70ed4a5a4d51aafa0a6c9504d4b899e209468e49d58f2a27526a2cccb10ea20746a0c3810bad34ee00e86dd133d34e63c695c492830eac4a04d338bbe3472691ccf306f1344e26a8cd7874e5b1200ed69b00391f7e1d687de996f16f400a4b598bbe335a4d9c6dd103525061a0943c927b24f483a823d1d7d24f611882331db9249ea05886a8d3326cc1188235043a427a1eac6290c760f5468944918af21242348c5752b0d18de99891f887771c6cb50401d9a4e00741dd94b8803b349c4a084b1003a005431b8477127a272c5ac96c28c6f2504258801d002a15b431b893d13962d642dd94eb106918de31486310d3218dc36895ab124e1a4464bd0510dea413a4f1c86b199525064a082ed1a4e272a4a0cc9713c522be1d58867a7a654ba31ac6f9230d153e2ef9586877700743c64243874e1b8c07286ae803b56ac31b86290d9653143c5860b0c0a183c00e86d10a9e25046b788c31cba1bec717401d803a0e4c36594c50c1e1814305878b07761acc00088c32e0e1b2c0cd86310c520f5c1ea8695048633221ddcd230a9e552c01188c2803b0e4c36594c50c0a182c3c586370c52348c06786cf004622bc0d48369003a0efa011c375196d0076a6283bb0f1618dc31486cb0c16181469180cf0d9e183cad583d707aa00744fd87df115e18d44338cc8803b1b2ca62860f003a008c086819b026534c620e84371dbd348e00e800311860d8c1ba802b051134861a492388a7714ec25249ed872227b24a7ceef129e3bfa68fc0df23bd2766b0e91f488a702c4098445188a6114479f494f882e3c824a0c941129e1af44ec492785da249a679d46b000133ae80a8f39207132de015828a99470ea4950424384865b6a537c38b04f606d24fdc02b06ea0d8c14549e399460f5c1ea9015204a105c81b49d393a6268a4eac3d519d6408a4e9c9e3132926a62648a6e93131094770496f87fa1292232c4650771252e75b886a929312d42fe447d846a11f2491c5f729a621aa48fc5dd0bc223c248ed09d043a430a295c5d10a5523f625b843f2951235601593fe8b6b0ecc0bb943c8a0f095434d44fb8b861c7491043d983661f6c40c85d6835f057c1ed40b9ab46213c2834025896e54ea00ac91d0c6e18c431483d90c760f5448f89a907020bb44fd801509f6235419d88fd10321f6c0d981af120e16d405880b913aa122c3668948802b247c4d482ed13f60e0448e86370c6218a4012801d002a18ec01182bf05a20b2c4b789231292027469089d30b8e06cc3ed881911fa0cec10482d7131123f631b86310c5218ec15f83b9128a25bc1ce88fd05aa0b4416588d51246252407e82092595247e48f8d2713f5247ea2e89890b92252c4b792411122476c48f494ba8ba32dc4c48923067a18a400a81fb0c621a5c3478349247241cc0ee894a996f0eb41a3851a93eb0e8c69849ed86824f6a4e3c39119e50f6e1ea83db0e52174c295491d923a348c4d48d1f029227b44fa819d138e27d41eb83d51a660cec4c482dd02fe16246678cb693eb18c4314809d138e248c34d8693067e401a4f6cd1f033618c431483d707aa271c1a589230d361a4c80c902908323aa248ec91d0696347c46a891d0336248c3188629138e1a6c04186931d51247627d8d231352347c1eb833b2002054c4f68583138e24744fa4d339d3e3ffc20c90009a630df4a4d95949a5b1cf49228cd49a5741bc1138ec29a47348c46a932f0f1a349e1ca952e9a47348c4ea86310c6e349c4f68153131255444b786e70dbe18a431883d5138e1a541ef868d2255349e31d86290c62347c2c189c70d2a27d43a1868d0e7a4152691c2ed13f618ec31486311a3e0f5c691898902a627b42c189c70d2a27d434687430e7a24748af4d239a42252caa882b512dd34861ec83d50d9a033c9234d1f88ee271a689c5290e5e342e1ea83db19ef174c2924cf385ba0d041854cef85ba0d041d5832a99d70f5c8198c97082e415a673c3a72541337e0b287390acd336e7e98fea99af132c2fe4cd3875656ca412d29f0bed1ba62e7876307b20f6c0d488248d9711dc31b863119a61d8c2e789b90dca1b7436590611ae21ba2365c47713721b7431b86310dca4bfc36586a32075334e23b8cc892831ae435d894099930bb44e54cc38f7e3eda65fc5ef0ac5186e1c9861a997711ec369447788ee32fc2108cbb0c6218a41ea8695203132fe1ea8cbb07ae404a65dc477082a10b41eb8c97205132de17689fa9957192cb6a4c9b84ee386223bccbb07aa11dc64b8c9a88ef325c23b4c9f84f2082a4b3c2792db111de1ea8cbb195611dc8ca95ab0dea465a465c2a1020d20962f885b289470ed4ac44477904a1acc0008477025611ec64f447788ee330c31b8631192e1b948cb4477998632ec65b821b104a0f5436d84770252410c12a824f054e128c7c28f331ef23e04a4980692a51128e36d84a32176259a23bc3d9197e11dc1ed86b3000233242d988cb09bd332631b86290ec60d8c1ba802b05121b42465cf3b004600742f8810519763d9408984a31195330e65d841707aa405a65fccc30d66000464fc629193e32fa661ccbb196e20941ea8cc3202e3f7420b82552085330e65d83d51956209431b86290da604a465b827319760f5482190171eca093cb6c8ff2997f) (q (ReplayFast.packedGroup 6 0xcaa4bec71912f912ae25b84aa9acb026c0f582589ac31ca4a074d578cf64e9a69dc4cf2ab5342e104929299eb5b2c51986b91479337e6378ede9173096c34c890480470b741ea87650056008c45c830881ab005c00680d4999747940dd4cc985ba54e265bc2dd068a0c2a653d00f200a1d2c80349e98be2185a4efc3fd095927561da80fd03811f8e9df87e30d95124e2b78d3a891f123c24987a311461e0a176c26724da0a8c91b82ed05110f661c083d893a7478c8e449cb8fb647ac90e49c3a3c64a9a110c3a3195102e62e1815301710816017822100b6569410249bd84fe0a141bc49b9844e22224d1c03707cd232e03a88ca934309ec06140158146011c00a499f861a33c4a4b499580ae33d24c8c07724fd0b6e68192e1291904ee09d82db0fa605aa4c6c5b70bf5260e45188a90fb61fa40de861f8f42187c4b046178b9a135c30b497f82e205ec18a497b8cc21e024bac6a9014e112200ac01523e125a600a8dc292b300546eb4175802a05d24a9c0151bdd251e00a8dca926700546fc48b9802a22e248fc0152b39246e00a926e92270054ac94901802a547247cc01525ed23d600a92a48c7f005431f4027802a009a478d27d0c5a1122475c78d265d1ad635a9028823304a470e41038232040a473c8e71d46105475048e7885e108c80948e396d22e040778aac91c301141f948bfa95e158a45bcb830182307238fc67d06d7096434e430586d635fc18283632e09155e32986d0860b0c1445f8d6c8907016ca1f4305860a5bb437c8d72860b155c6bf830509065be22abc71f116e35846ab871f0aae5c5a45bc5571af6355c6b093cd0df219fc6b9471f9afe0c1419084831af61d2c6b443058ece1d8c182852d0e3e22da441c41f1105227ea4081328e3f1974368452d80560dd41b1828926f6008a182c8bf1ada22dc01587031fb608d4b7a8de900563f6c3b387630e3e329c218830504e61b54b07947308960a5471b8d0f104247f4246889e860b10c40158fdb007a1d9c3b1852d10b6112c3f683050d9e47f414a865b091a38dc44fc74511c51c7e470876706d61d8c375871f0c56567c44f86cf290209cc22596fd0a59238601583750b5e0d8c2ce8763090a56ba38fc8e10e3e005401f83710b56028c73a48e180d61c7a45bc8bf116e1bfc47048e39c760c846d248e1917e1c0471548b7916e38ba461c71d03c922fe6bf8763292a1e3a456c6dd0dbe2fc23f7c6df0dba2f82365c4c1239912061d083810b7a12040da463b89d616042914477802a0a3c14580a324e10f5e1338ca107620de4666800100e61acc0d7828a87ab00541d8826705ba485c70881ad2d0e53e401396471ca10f2e1b6835f060d0c5600a80c727890bb600a865f2bbd06be00a87ef000500760d38315033d00561768015003a22fc1eb891f035e0f2c2b6847711d615e466f89bd0fb223841ea814923950f2e46187390c7622fc17680150d9616f41d1823902ca0f6c0d7863b117e0bb400a85bd2afa0e8c11c801d123e17ec43587db00be4a8429783cb0702472c0da81390066028414d816b115a4f82470c1af0b06057c23b8d0b1991230e45f83a305da00542de8ca88d971ce431d88c311c247ec365897a91c31b2c4a948c3835e0f5c0bf85670b0618ec45f83a305da005446189bd137225d42db837d254255f424b9694918706bc1eb817f0ace160c31d88bf05da0054ad586cb12f625fc25c85b72d8e58ec43480df2c46264449982c312251b2e1768015117e1a8e19d8d448c7706bc45f83a305da005400e88eb08ee160c47a85b72d8e32a4434873923b605fc47884b91cca23841ed88e30c630df4b4a43db868a50620d7c2ed002a007445f83db11d623e42be89f52d3a11dc4718901035e16221edc8bf05da005400e891f07b654c4454883f0c62331c1768575002918c61768015117e0e8c4e1857d0c6232a21edc73d13860bb400a857d117e007448f86310bf621a48ed82cb1a3a0f6c4a3463185da32da314d1cb1a8205249fa444f8a7e409a1edd62312d10bb6318863b0d9616143a1801d2b560f5c22789e911d6270c39e8d2913721a8c24b916a803b007417680150b0e1b2a176c8bf05da0e042de8629199621a443a91db103a0f6c6a2966d2b2a0ecc0bb83370e7250f44c643db917e18a42de801d199621ac3ed91cb02920e0468583db0b06230c4e1898313be12e4b4a48c38ec606a400e85d31186176445f86290e5b16f4374cccb10d2476ca9946298ada11dc00e81a9117e0e042ba8cc90ec6174c48d8d0b11861ca40a485f31306489c8e54491876605dc1a2943c803b1ba4ac88629076648140bb8597002a22fc24886310c761d0c00e8d45066e0cbca1e835d2c3e360a314c6e9002a16f4ac888bf003a18a431d83a309221e443968ca920ca1d246a246e985da1ba422789ca917f00744ca84770ada275400a85850b0e268c4d085e50e7a139445f88e719aa229492e89d30a8122fe00e899508ee275400a858513461cf4318863b0e8622fcad583d7297a25644cf89d30dc645aa4eac5f5003a27544ca4d6381fa562a6aec2dd1c7934ee39e84998bca13942db85f710d2476c42887830932150245fcd3b117e005269dc01d089e265245fc01d117e16f42ef84d50bfa21a48ed8d5d11ce56444d18d3b1035357600e85df0b7a13542fe886923c6) (ReplayFast.packedGroup 6 0x3d0c0f28425082e10847589021209600d401f847501aa14820f2cf430cea01a410e81e51d6251dc044c02f0c8e1edc3f68089059a4af20f2c647043a354c3f688210dfe416c8338919204200f4105886103ca09cc27b871d26a2418a6a9d1fd2702340c7b74823904635363819054904708749418f6f00d6208c7a1803f270204943f68821261e40849bd93f720b6095c3258cab04f2403c01c81e11f3e0bac695d3e520c5208e10e91c71046417a42dd20320c5208e38190550cee08744119327204100d633a821d025604a47a18f6f04ee00d468b87fd2db21fec22590210aaa3dec42d905496a706247cf94070322412a488c21d1222095c0cd904b1307159c3df8b52922307fc198490d89064b844dc4757824e0362356c757209511f63ab900e85c7029c23486ac845f0f24128822e830306ac48096868047562c1d8959f04ce0a8c10982e308fa0604b43837906f649b40118d23194234ac4868aa92bd62a62486c3b12b3e099c151821305c611f40c0968706f20dec93680230db6348c65083a11a9a354c48689110bda1e1c9888e3d0b9222a43ec889103661fa44da813926de017c4c14d538676237e46f89449a9b2cfca4392129a570ec4acf82670546084c171847d03025a1c1bc839324da008c6918ca115362d2cae38b348303099c65083b12b3e348c93686db0546084c23e80b1019e0b8c48081ab06f20dec1c98d2b050625846c787d9114606042f495c30bbe2a84a5e8b5e83030ec4ae187830f0e1ce41d1832f03022a6a695cb4b16ba2d842e381b5074643b223ec3b104ce0a8c93687650ece0d5ca6b42ed88fa3f6a171c3b106ba0b84171890105d9348e1d882670546084c3b1839b1a4624040d595d09a470e6c3b183b104ce5a1c94b82ec80470e5c01145338a661e8a68fc38108c915162f28544937b00ac4de4d0b8b06358266dc5df2a6513ee0a984fa863300ec18c4c6f884631ba645c4291915323602d93a4948700aca0046118b9618424dcc05b137118ee2e5863a90e70e6443943e5883a0f924e1c5d52d2506fe2f681be91cf0d9c473497580ee49ea237c46f12e925c60ff93f292c736ccb29476b870a1daa4afc0351a9925563298a4292670d4473848e786ea24ca318c57d0c61237eae1881691af135431cd4df0aaf54ac434446588ca17ea0ecc9c310d1024e1cd86cd29d1006e0eb81d90c72155c1c9965f0d660004049801b1175024e46f897101260b0446b48df83ae074c319c393051202c4b2f86b31c61155e31c86330aad22ee3b1960a8c670afc168890b0c570d2c47345578c722554319862b03aa074c66d82bb1176155c48a40938726024a31cc6390c6607540eb83b10dca0a9245cc8b9128921960ea81d7054a0a8c36d8d1e812718e431581d703a60a24432965e804300d464692bc80370ecc1ad83b10c7218cc37281d500360084086809308c73fe468540939a32075c0e989631a46237c8fa80931146360c144965f1076257c05886b3096e10fc2e384628aaf02742ab4d238dba258a68cc763075636340094d0b9eb60a647b54cdb85aa0b044aa4c9b870e241a49bd655059e0b1449b49ef89ea52aa4c6c18f033615922b9c573198d18f638a863c9317363c3f2497d89ca02e24a8c3431a15253626b8d7e8f970c243e5830692631e3ca5b48b9902e478c8ed88b8925b497cb46492b9ae23cfc48ec27b04f23cd2487c5bb21d522e69b7947923e921de2bc898c8c2317bc2c086108d3716ec2fd463d829247b22cfc1d503ae0ed443b45578d2a0972049c09312560b2c4aa4093856a0afc49b401387560c1400981d703b20e541bc859f00021acc3c086332406004c0eb81d9072a348a009c093117224741c881950026155c319862b03aa18f40e9819b06a61cbc34d8d7312a214a49b38ff48d3718ac31e872f0c661a6c35d898b124a0774487491d8026155c0eb81d906f2074c13c8d528027517445c80930c56075400981d7003618f40ec891d06f2000c6ce872f024a0a8c496894d1b6e0a5c68c491d8c5618f41de872f129a24741a98904923b07540e9891c917318cc31589310d2a07540e988b8926324c40e981d50d32086c319862b0d2d24c62ab86bb124a239ead895f88127155c498897d0722024c4f7862b03aa18f40e9872f11ce241413c909c93df07540e9894d1ae609e4762822720e125f61e289318aae075c0ec893106f2074c0ea95b71aa609e46d04931877a24c40e981d519b525464f7871b12f924c61de8edb124a1aec48248e791ce34aa43bc0fd0545155e000855710ed243e0ea81d3212a08a483745578aae1dc610d86330c5607540e986971fe9155e1c8862b0c7a074c3b88557121e2494482872f0e36326a2abc39106a618e40ea801303ae18f40e980212bf224c4a92855701a604948048fe11fee41641518f6905d60a5c4a84c9b99363f923b8c7711b43024c482477181260e441bd890f124a17246d087e1113a1c6c3b84da1924a172431c862b03a606d43688d70812707540e98092926318e42ab863d03a63cfc8048fe11ae2549449882eb20b13676009801b0042034c0014d8d83ae07641c9965f2cb60de26c1c6cd0736597a473c233043a3b52406c8e7101935fe2e693ee9aef1d24808494d92621c6c4a64d73921e1c6c4924d7184f609dc7f049ef93161c744f74d6d86b6))) (q (ReplayFast.packedGroup 6 0x40fc0918eb081134d44833402182063ac4044905500424e2c7fd40218042022482a81031d6206247dd80351fce513c4b8900e848f09540f241038042022482a936302063f9ca27904b201e4f943aa90628207022482a81032062512c03c410384660084044905526c6412c211805d07f609dc01780351ff6091c7dd87bf01161ee43db855525864d541ff866d20be0b6c7b78495020640fa16dc2a1127e32ac82d4247806a3fec010808920aa4d8c825831f201e091c69542778042022482a804f1eed091e327802f1a7e0bac11b946c83cb00d47f341e39f7600547b7408980424f948318753201e00849f2906303321d448254079806a3fea028d34b1ff500e611f848c804300e482a849f007241540108fe71eae01d2010c0211ede00e4028802d20b63ac401a8ffb20aa01e481884250e06017481f8d370df23d0c82f80a3024e232a03cc0351ff64154101868905424c72028d05500ea246424f402d8dfe4152010c02d1fce00e482a80511d62015c37f905b26f63d0c69b80210df21094006905f277640c2028c045004201447a14021846a191c08980a104ee008437f844b2752416a028d37b00e900b601c90551f3e19940288033005a3d0c75880891ff6340c400883300f240c41f28871207d0226123893b00eb1bfc82d40518cca014401c90551af201d47588089048e01bc0edc8d50d06080a044c0751d62199401c90551ff6340c3fd88010f8620cc03c903107ca40fc48c928710e2416c2258f43022602844d0407980720b8a03ac03920aa0904a4687b725860b6c7fd9287269640c437f83e520b611cc81f40399f3e01d47b7803920624e74758802d2896350c7fd403980ea3dbc7cf8079207e51547a1803301123fec081928700723f9a081c0891ff651547a180a10226195c225847320b626843e387f50dea417c443821b0492078c7f34089a8aa3d0c32b8675006a3f9c7ab928720b6112c13d87fd0436221c37a905e80f3195c081867700f24e2c7fd80350a0e3f9a03ccf9f00ea3dbc08d8495020619dc758802d083e1eec7fd81db201e08f437680890f7218740ce855500f1076e126936680f335e403c831f1486403c7f38231283d040e03a84b11ede046c24a81030cae076c127942e83b73dbc24a811b09623ac4099841f14e1040e7b7905f05363fec1538035148e3f9c099813104aa1a82044c41f020501d67cf808900e601ac03b80751f763ac48188ffb006a3f9c016813900aa0034113854d09ee076c807825326ce572c33b82e520be0554a1c888883b700b41f181e5207d022632b8f9f1af202247f38a431ff61a7412a8eb1005a079481f81230aba076a0f2d4551e8604742ae81e4891b066c80741df84aa1a72044cf9f006a3fec044903f28aa50ec7a19031007309dc01c938b1d6208cc08e805d272e093469e900e81133e7c01a8ffb0072195c044904b27163ac41198123272e093480782e9091a14641f883f70896012c7a1827703be1fc43fa87c5081e4afa246cf9f1d62418c6a4805d033a4e148184089806a3fec044848d1d62093c9fb448d8ada02041198123086a287412681a68113043c258938b1d6204d4119937b2896416c818864b04f2220a01ac0891d6200d4818844da73a0b8e9de905504071be482f4089806a40c401782e32042022482a867b091a10bc82587f728763eec7b78203089a3d0a246c08920aa0b8c8108651005e016c01a903112be3d0c1018161a8763dba044c2e3204200d481886ff01121be482d829502c2417a171c05b006a40c410e82e320aa12344448d0320be52047b7449f8e0640fa246c02f0ff615546c88cab1e864dec82d42e3806a4e6c8184203852e00d4818821d040632ac82d808905c64152044c05b043a10c424691fd01110b8e01a87d12061080e14b805b1af235ec3f687f523fa103c4448203132a417c333842f0856412c81f82e308121524b68847909b1113614b821d29264f7c3f641e59c5a417a01ac21d00d2079401a844d1d62107c20c8423207e408482594551e8638b482f88890dea1fec82d8555093e5144831444d806a079433a821d089a408401e86510826105481f904b0336403c29087fb0aaa508c655820b28823d0c82d827320c611ec44992028a4350740c88fba889b079432b8035008a0fdc27b821d089a40fc20d904b03224d049b18fbb20c63e7c241c03908b304e43f9444d83ca195c034821d1232515482d8f4303c61fb48fe888903b74adc82f403583ca19d4034821d03b611347588823207e00d422c90211232515482d828d1e8624740f18a310fda47f4160820288b307942268eb107f608744888b53031e403a226c1e50cea01a40178459207e11347a1895f023a190c325890d052a416c49f905e88b300bc0f2867500d208748e3812320be120c33b87b90f6e15548fe8cab040641e482d444d805e079410e94552042194422687b70fda20844ca92bd1a1e3dbc139844b0ead113633a806923fa22241018a5f20bd079603490550c8e14842268eb10e06257c0f2903e889b415429086f9043a208c81f8d531b221fb43fa86ff23fa4b0c414905b1a0643f497689190bc640846dd886108b2113425584e51021148682a8675043a076c0ff8425083a105c2108eb1207e408482580351aa601142908d9100d61fb47b791fd1a2d354e82a81db03fe) (q (ReplayFast.packedGroup 6 0x117e22f844b076e193c2e394bd057e0f4c1e889650746191e2f486468f6f131c3db458d879a0f442c647b7896e26da3d2c56d0999193e46485e90c9d13361d1875688bf133422f40b98e3a02e23abc3d3079e1d5a3b8c73d280654023abc73d2a021794a0146698f4619a238bc4b70d5d1c4e73285e9298d1bb62f488ee8d5b17a41e783d10dba487a22fc3cd07a239a42e3845e8d4f0f3c1e885eb24ee06f2350c6dd0d5d11761e683d10dea1bec22e46718bda0f3c1e886708c9f0f3c1e888c9117a193c341c66b29b919c625b866da3e619ae36e88448c970f4c1e8864a8cd3228ca80466787062512332d1e30fd2205c45489450e9e54c2327c64f096e130c463464f939a1334464464ba7da06ea323d4c724b518ce1e983d10b2a1fac3f081bd022a06d22c6c6b9102914161e683d30e32170428289b48b1716342c5450b8f46142a2c6d25d114a179a285c8530c651426284858d0a15191615196248c87190c898841922c1190e2188425221d090e246858f048511f623e9261193518fe1e883d30f4504060e782750201162e2c6858b0c671cf42a0462b871e49a230ec6c10491167e37186ae8407173c3c041ed83da080a2b2c069082a19c49ad88608abb17c40ba81c48a6b11cc6d9452187620d1cab4450787460e0cb4e85bb07721d3c3aa94cb2cd912862ef85fc893f05dcac5819d01ea03e4171448d874e130437192a288fb16e45ac447b8f2e410223bc5390a6a3f0a22ac26d015d11460678e24889b1fbc830440399262d3a14bc0df23c22d3a100c29700c20802009c0131a4506060098180802b004c00a43ff802625fa1eac01307a90f9e0098476862b004c18a43e580264df20bac01302e90f8e009895285d7004c48f42e38026246a16dc013122509de009890084ab004c431424b802623d2124c0130c7d009e0098026848f26f40fc423780ca4da2115d3750ef9004e3b8801283af08cc76b41d3844e3b1200dc5bb0afa177425c8922802718ac00981d3003608aa009c01b0025074e0e981d71a3224520ebc24711b5074e49288db03ae074c12382371229091e00d89050562242c1d88864846f18cc009422b920a245449b82b11166167c485420388a23cda0f6cceb08a211520f2c5bb0d95022e8ed91e30bda022c0dd41e389aa5b0a0edc74303ab1cf40104161936a22448ed95368247532c2f34103a5be16ca045d51119a9022627585810ac901e60f68d4e80eb33c4026852880cf3acc1138ffc80c717543c0405184c2010c12d40398272017c3cc402d80be028453a402180ce41540109021005a10c4758841720624ef4101403580924bf2016c06720aa127c0168eb1006a019c82a8021204200c49328d110896419cb8e84f700a2412c3a89063007201d2028c02d1d6200d403390550042408401892651a22112cadc906680731dcc3fc40358f720084810802d1d6200c4033905504821be44ca905f1ede5204818805d28b500b6010902100ce415432283cd005a3fec0378035206219a401c805100f2245c0cb8f9f0076022441787030df240fc82f948f0d0622848338f4304323dbc30780630142100c297858909ee066c0c883e7283220acaeb8b36811300848108051005a3fec03c81971f3e49942aa8d0720c61234037806720aa35e49568fe70086198c0ed407980a200b47fd806720aa1bfc82d824b201e1d4c83190670e061c4c81f405180ce41540168ffb20960144125847c80a3412c01c806720aa00d44c1818f08f900e60339055007208d47f34039806a019c82a8021047e00e4807904b0792063c0ca87bf0a521ef42b38c6c806b0144016c06720aa08a401a8fe7004240840339055005a416c32f844d20621be482f86a700f240fc0448f6f01163d0c1438cba8117191468180690cd6200441984030ff649949e1849b09420a5c01b80a10226268c68887a510f216fc2b884e502ce2152044c06720aa00d47f38079207e010c08c812904a2137c80790670c1e1ab203cc0671a9900b601680678d3a01e47588067048e3fea03cc0671ff600848108089201e01e420c9031006a3f9c32c943080f3022480780671ff6022c03c8fe70cb2094c4dc888720bd022e0338ffb03ca200420787fb24ca019c7fd8089201e0084810944f04a63e7c68390632a2e32347a1408980ce3fec02d8021204200c4115810301122004207808a82070084810803100ce3fec20c810320610226044903100ce3fec01090210062040ea1d8d431edd02260338ffb04564d8203cc07900cf0084810867d0d3a086c1278249049a3ac47f3900f0062019c20c903128763dbca4687b90aaa510442d406782463e7c01090210d3a09247f38651049e3ac4018824d201e086c0ea8089206201744af8f4303c61ee493285551a1e019c10581610896416c139903f02064e6438b905e83c700848108031132a21ec0f141618042408434e82491fce19441278eb1011240c402e895f1e8600c4126900f0436019c105905b04e611ec9cc875720be25dc7b740898042408434e824f1d6200c4126900f04923f9c10d81610f7249942aa886100ce082ca2084f720b609cc044906282c30084810869d049e3ac4018821b132a0582091c02120421a741278eb10062093480782491fce086c09187f5081e52347b78237287640c211bc4190dd9048e11b88308207) (ReplayFast.packedGroup 6 0xf4e02f80e703eb1f6c8f581f487a3205c434889107721a6c3aa890e853b0a7452591fb150907d6002838f0b921e840da8d89027200cca15400987220b74668800880eb07d4a56807485b30b741a18264853b0b6414e8a6885b30f4454894e10f160b6454743d1919e495451c955114b60f44079d1e329aa03cc9b743d18b921f644488a6f25510f363bd961485b316f46498a84853f252c671429d85a20b2c51295ff147103ce002871b00be48a4706889b0272053c8e8816b12c24f9c3e940098fca228c66a94d50e7205944a040078cc20fc2002c29f0b7a0024003800507a60f442ef959b079a4f6445187e510d617f422f84cd08e216348fa863f07524dbca6a8cd5092e059439c859502d60eac1a48873065e1f544c082d90f920e1c4098633053a03ca2cac3d307a20a7cacd88a30b1a1f948fa85df0b7a21ac2fe936f092e133423885d308be4f642b683cd0fc2342c4bc968b02920d246ac458d88be0a7c2de83d307a2177c9ec858d19ca16522c6c29f0bbe16f41e983d12b3621ac9ec968d0afa2702238c4cd08be0a7c2ef85bd07a60f44acd886b0bfa12c49ec856d100a226c1e687e10b1a18a4672864f071e11c44b092090ede44d40a480b10e2a1accb3892952d1a2742314c29f0bbe16f41e983d127b216562be88e88b1b0a7c2ef85bd07a60f44acd886b0bfa201444d87e511464f648fa936f19aa125c4f287472411133622f829f0bbe16f41e983d12b3621ac2fe93d90fca228c3238ce50c9647d49b7849710ee276a22fc45f099a0a7c2ef85bd07a60f44acd886b0bfa1f9445188e523ea4dbc24b899c8a1715b40d0445f853e16f41e983d10bbe4f642b683cd0fc2566c40c81770a162754314829f0b7a117a285c29f0b7a0f4c1e8959b10d6133445e86cb1339133614f85df0b7a0f4c1e8959b27b220644518381074659b43a783b888bf255c389899c879b0a7c2de83d307a2177c2ca429f853e163414f83cd134e117c1a582d11241117e14f83cd134e1334490833f08be142c40b8d408a170a7c47d83cd134e0e8c1e983d123b62024a9895010b861ce44f989eb02fe50d222fc29f079a269c2668921067e0e041d18ccb1a82059440b91db08be54c4a8085c30e7227cc4f585831caa022a266c29f099a25b428588d3013a1a0c47d91fb13c11a0e14f83cd134e05dc1d99589034a1e944f9450b853e0f3415e89a6899b0a7c1e689a707020ec4104850b11a602a44c384cd067623ec38796090db63812285c29f099a358c47d44cd84120a7c1e689a70702099445c82dd0a150f3614f84cd19ca23ec1e689e0899b1a0c14f89f3099a15dc4e24683853e172469389f8879b0f344e2447187a60f4423846718e2a32da257c0df095d19b63a3876c8cd7026c9f48095004d193e2ba89f68c9715e447946478aea191a31fc3d307a2531c31f46478af2279a31fc3a90fd516362f489e08b1712fc2fb450b8676261a282d58b08bb061407a802687c70ed41f181c0830b03e40c243cf8b7624b4920429f88ba0f4c1e7829f0bca1cf428289930aee150492e88a5247e2672282c29f29ca1414aac850a8a0b17941e983d10b9213343d1857711461412285c29f079e272447f85770b16133214fc29f0a16539447b450b853e27041e689dc8a0b179c47444cd87a60f3c1e885e50a150a7e2c2829e88bf0f4c1e8866a879b17b41e783d1097619b214fc29f08ba0f34ac888e4879b117414f85ef07520f344cb845d0c8e26721e6c45d0b9a184c4ce84b109ae1a9c45e429f879a0a7c266858d053e17bc282868d08be15ec4f887c30ce113362f78505079a0a7c2c689c8879b1edc14fc29f079911c63d085c925650f362f783cd209a408c30a94b70c3211c41f8879f139e19847d0850120c90a7e3c585ef099a173414f861309ae1a3422f857b0c7e23644f28ce5021623fa31fc5ef0c7e233446487c30c7a1b74aaa88b08c7f1a0c1e983d10b9235d431f88050b2a228c421889b0fc2347435692a912c225944a186b3016229e2266c78b135e275c266868d08be26bc2bd89cf0c9e18f42f683a90c96228c0b28cd50e72022222fc3cd079e117a338c8ff0ce22792341cce50dd9193e67288ec8a0b173c3c58614899b1174266878b0b8e265a266c5c90b8e275a22ec45d0c9e141426685cf2ac61fc416a88c88a0b1a0c22e44cd88ba141426687f28a0b0edc3c7845d0c9e52dc282464f87461a0c3ab89dc8a0b1a0c4ed44cd8af6141222ec45d135e193c45184cd053e17c42f788e913820e84a80464f88ba26bc40888e90be2193c14f4811902213362b68585099a2702408c45d135e0f4c1e889b70bd60a7c2f789c1099a27d43d1857112e617244dd887313910a7e2e6829f0c2518f68f587db0f4218f490440898bde0222400c2e3004e0fb429247fd8e5248ba3f9c9c913ca1a0e25d86828fe3117425884d70d0627323f5c64b0a7233523e8c3050b651a0e2f483cf07a21a0a3e3c40924fe188c00683f48f8b0fd431d47578aee1d5a376c5ed0dd91f0e0e18179269213ac3dec5630f771a14188471387a60f4438946a781c61a9a335c5ed1011193e2b6858529ca133447b445d8b8e117222fd01720864e6c813445d87a20f4c22f85ed101220e431f88a308ba47d2323c3cf07a212dc2f4866b24b5117e2e3845f074623bc1e983d10c8d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xaceb4d82b292c71be481d43cb8796488a4afc269015d255e9d493e50f01254e02280410a49253e036807129f5252e1b6826b065e1cfc124492da69624b24a1c4c10996306a476c28f11da1b3a49bd34b295e0cc2496d711124b0984b8c825892470984490c2590cb24ada48fc5f509bd00d653c8035051524762cb85a30915246e3119352922f099c994809f00864a3a31ac90d0c6a45f2486c6f50dfe45fa485d4a7051923b6147865f0511232e2dd85b917dd18c66e382488b1b10e42168ee085675a6448596990c620acc42488ca88f723b482b42b3ad3224342fa847b14ce299425f858d056629b2376ca65097e335a23dd6990bea1bb44ad84d508f51bb6b4c85f5121a1bb46d349158982134461c41d983b2473a489c5d31a1523a648988e915c5244e07180e5158124462cc8d8a921b0b54b4c890a905f24cc417490b8bea34eca31490587e219844b14901815616ca47fc57d1585234e46995a291f70cec479c3a308c9234e3ed886b10ed233e3ed881924251636a6685790b1918c62fa88cf0b7a18c45308a5114ca12e42ee85fd10d61f6cad18a670b0623244694631919e34ec31847998f321f02318c8cf0b7a18c42f083a10bfa21d440e95dd0b7a1784b1d80df0742294c52b857d070203bc2328a3f067e099c6508a188c63233c47995910c62281a47bc4eb0b0623d63de81c291e7233cac88a02824316f409048ef95ca568c56748ed882e40ca474c0e117a923960a983d891b7177cb1848d98a9a0a3246acc3b2b46300a469c4df2069233e2fa84df09aa0d32466c39b0b3213c43be87a524cd1ef60bc85f30f7a4caa465c4d50bea11ee26f847a919315f453048c7808a4ea245ed1850de2462a459d5a314a122c60d593fa91430114027819e910f06944cc81a0905f20bc064802691070e84aee487ba50e195c10f4879851e0a3402688f88ca31784b1c42058ce6194410248658cc60972431c0ab089121862f08af890b74c946078719181121562cc941690a715e4506484585ba0cd2417c82f004d210eabb8c8b1312440241cc8f9015d20ce9fe941b0a45190e321894e905f23e49f14811803e13cca5547cb82fe0f6a0b9c17d02e51f262bc8c4c8f4b1b24399476182fa158c038819e8e270b8445d46ed8982132c62146e18af22b92356c4bf141505ce0b980268d370a2414686532949075e0eb90708d070e5474a44f983ca349c06e448d83d2488c14687731bed022e107808a820308241a5960081bb040406e41b18af61c743b040dd81ba0a74a72848c81bb0a7406e82d518b5037614e84d505aa079414e85df2b062e4c06e968f188d037614e81e5189e16f4365886910d61f6c41d85dd0b7a02ec64d81b11a5e037421f8c0b0d662024a6884f918a912ae0b584a1a666002a246c7c915cd0d363ca9040858b0bc43b042b98d921b0c12442b392b6369a149c6e10955079614e81e505260b345de4293ad361e940f2c29d03ca0a4c15c8839075a0acc1a9955d06ba0d7c104955285730ae4162834d29ca0d2c104848d07060b2455c82d911720cec5c2448d97262b9c6c095c30fb112061d89542858b0b3c1628b92869b2c7c1648b4685731bb44174293ad360a4c0f2829d05aa539415c95ff15cd0ae616a82d3168d0a4e14e8293057217241a682bd15921f2c9b787e5131647ac34d434d8e262f6215cd4e503c90a4e1498b47057a2cba149c2cf05722f620f2c29d10661ab414e81e510660a4c24084c109410ace16982cd163d0a4e1498bbb05662ff2149c2930d060ebc1a688110b760acc246483985820b345ba4833ad360792418c3832b522512417cb75057a2e4a0f2c29d05aa0792411c3870369205631393c0902701140d3477b8b0e15a2389c71315cd1d5e19f8b3a89430eb48eb8baf1c12309a240c5bb075a475c250886b0fb647ac6c0875683cb316c14e848118b6079414e46718d1e509a0f2c4d50ce2302c914889b107e0792338c77b0b760e5c0af85df0bfa21ac8f58671241112062408b9290232dd47048bca85270a4c5648b750bc2561c353c57d17c90a4e2dd8815102613043538baf10220a4a40ac5e10d4d204e2fe958310d24ce455c469b83d21a6a3e5c7cb159203945814811a5a256323bdcc552c9a1dea402c38d0b291fce1c685df0b291fc635c86bb174d1fae2f4870e8fcf1d9494b410185aa0a72008c01107ed001600281008073001401c402d800a00b230fc0050c3d002e002800a8f4f00143d34799800a1e623cdc0050f351e76002879c8fab1a343af41ed83da33aa3e5c0e101c62fc23e4c10b189d1f0e81187b78c1e405a246c48d175d1e9614e82d518b91dee2c694cc8eaf49045c244818bbe078a121c4c1048507960f28c4e8243120408981212c751c4e8fd8c4e8ddb0b24b1346ad977602a47048c308d4f2b241598ab880130d04004469ba4822f2a341c68316ea0b14597468385660ae458f464f8e361c640f3464b86ba3b1a323c6e3096a536231fc5eb0dc203bc95387e70955004600884f48c670e5c0f482dd0f9518a66c484c90b1b58b444d429d853a283c2c694e5151d1656a67925f10ed16362de829d141e2a148e786dd099a12fc434886b10de4a8c53491db0fb622041aa83a7247e06d452587390162578c512868f0e0a1acc1638a791471133625f84718dba59a222fc4bf2d85) (ReplayFast.packedGroup 6 0x554452549b784ca202c4ef955105b23442132c80b04ca2ba41ca8adb24222a9c1a48b5884cb277c693880b181a09945a481dd10162d2434787951fd23efc82b426590160d2c13289b718a1277e69389de96b3077419e868f1cc1292e15a8aca93bf202c15a8bda9017202c6b1880b05962aec69f834b176209944dbd1e106da5782405c2cb057e2dda137c26f101525ae1cc92d2908333a4aa2848a901f12ec4ef47d58aee1f52255c14d0955074619d81d08ebb0aac13481568e771cf43ae92148d5f03d404e8157033917161d98ec6827702741a5849e817f476c4078cd50e7604ea024c049189202fc57e8d63057e2fb205fc04918920b2c5d482bf17da0a4c6a14049809202fc62f838f0b8a2ba493c92491ac62f6a2e2c049017e317c1c786b90b8a21044ec40bf809202fc3578d63161e17144db8d4d11211abe02486af0b8a26dc44891db29ba0afc5f946af857e300205fc049017e1abc149896b0b8a26dcb11889092d70b445b340bf809202fa357c7930daa376c82e40bf8702171c2f683a3021e0afc600896b0d7226dc71889d91122226c05f86dd23c64744a6a8b590379012669d80491a3216fc66f86af15d128c6062827702e602440d246af8752004c06f871718a116fe5a482bb17b5012669d8049052634ec5ed83a70dbe1abc574809d18a217a421f834b2b22127c62d85bf18ad1abe69d8bdb074e1abc62840499a922f6c6918b950d7a02743ca80010ec60ec41a5820927d2568412c865914623d4cb3b8049004e07f49488a4a9a930ad45ca4d3b9a7634fc3b18d2b19be352419b8d43154e0ce41ea8ada9a93337c14a810f1a7a0b445534d3b9a920a4c69d4d4da3b653745824d3b9a9a358c69d4d4d821e0a541658d3d06760b645c34d498f2a0afc375930517e5346668c8b949a7b17b41c083a31a821c3c40c86dd06b234f26a1c01301be47841688b5e9a7f0b2c1688b209a7b17b41c085c70746350423089c907b2205c05f813923c600b40de4d3b85962aea427d4bf109e13ea149c20927d226941a582928bd70244013429381f603dc6b2802681df17ac077829282af055c0ad80269a6f174c1c3839b2d1606d40a480b10a4e1dcc91b4d2f8696490a1e5c1e906a20f2a695c2d1057e2cc2691c0c11729347e27285710171074619f8b3c839f073c0e8880e9a330b2c688c2c71691343e36e89d882471c6c1c481228b7f16fc39e94c8933b13ec42794c090fb44e48d4842d236d151636f887c804b171c01244af83e2009a0c3c3fd0dc615142a081650b2612bc9f54183a606071c9f58367030e060c4ce4717887e1b7438b4d0b8bc655c2012c0c1004925be36f89d88d5f1b7c21f84b70d5d12ce2f1843f096625ba175c5f305d51abe07786ae9a0f09dc14649cb871e272a075d21501d5340e143825c9817302c204466989ca19a267bce5b2a6133ae2e386bd01823384a59802499bf03f400940eba9aa4dbc09c80eb09553366010922d20921d2c8294ccb8ee60bca65dc39b0f025344a8f4c9b8df6414217dc2fb2a3d32361cd86c90caa1e02644d11322e610bc7814c3ba4fa0c44b214c1b8512049c0094c0b93222eea389c26707621c4a604d645190e337a5f8c42f22552eee340934b054d2d664d387a0861f242c1b6830e8c3f04e430f4b5382ca02225a7c4d514892c7e2dd9612960f1cf43c14ac58bbe1f643ed87e123b621ac44e91f52b7617f2548c99519112a3e1658aaa949702945254a8584da292a185c36d06be0c2a53cd1eb07061dbc23286b3066e59ca53acce1145d14ee29d8c06920f0f3c5ee43558bee21a48ed886b0fb6241c1aa95008a7710fc36e853b247d19b639e96888a0f0e0c1d185df2d3a141c1e8881923b647ac336966c90c317744304a698dba4c4252fc0df0045296e26a958281e748a40798890924f249c2ff465187521942525c3b125d1290e2ee8b069473133455a4a31a7321b4c13782a4944b03dc07d8026941f037c00949f9960e1afc55a49f799262eb24f9cc93170127c699894fe93d715f42fb47838bbe20943c145f98bba17e204cc09904b9279e81d82991fe12796b3b812c93c31ae435e8abc93bb17d426c904093b7438c95b49498bba25224ebc6dd1589255e0278956919b13ac46649d183565842323c3a70c8d091e32f8246929316e44a4499585aa2652486c7011219273e26a8d3a82030ec408049cd872e54b222fc5dd08bd15761d9855c92a30acc27c464d8762254218cc64d063125e60878978891f17a424749c98742332a24cc56f093127161d0823887ab0e5c1ea49c18b7a347a4dec39905b61df24ddc4bf0992310a4dbc6b92c2526d62668bc6935f324c5ea49a7827200b23e7c26904d61122005c7cf00150bae17581c49347010409649a184ee488a4cec277051d26661d386e3104a1e1a4cbc6df148d265616082cd16d5264e8a2917f082e445a4bbc00112ee5a1a4c5ccf923310fe602283f893131b7c673498780b235224c1c393242109069438cd9051508ce1208233212d26069ac8d0c8c631cfc3a086308ceb23e4144430f8cb60c3a22ccfad1f9611648c944058cea10123f3c3ab0fcd25fe1a98260806b099c1c980348eef1ddc36194aa92f3000404389778d66552a072c0e5154118c618b863092e713ac67b49718ca656f24b6c59726ad25961b6814711f1)) (q (ReplayFast.packedGroup 6 0x17e62ab82bf0502155c48985bd0dc226222dcc2bf056a2aba2dac4bf15c5167e26a86ac8aaf16f400282810b722afa255c05f016d0f2e2648b4e829b16f41d085e110d221ac8f187db02990ace3cc88dc829b47240de91cb2cc205440a6802c800b5174002429185ba334210bca0111fe561a0b5c05f0c3e06ca002c281000a085c0b585bb052215f42838bd08523043c2f085bb0bf621ac3ed82b305220e8453c42918ed217d43cb85bb071e06d40d980b102920f2c14842b38bc216ec2fd886b23d620d43ed87690b3e24a41c1957d138a06d402f80a103e9085e0b582170aea0aae4a88a90842f17842dd85fb152221ac1a28e2082d716ec2838ac0800b517400240b7871659f405a81b3006612aa002c005016e15d435340b78502001405b85e102d62f745ff83a1198e270443582d105960cdc3ed8b3316f2472c1cb82b282d70e642f0816b074216f42fd886b0fb6085c6c582ab23960d44159c1e902924f5a10bc5e10b7a17ec43491db19b6085a155cb2f067e270210bc2cb16e905ae5ec8557198d02de5608ac90aea16f4663886b0fb6472cb3082d1029202c454b83cb151d00161408217000a02dc2be8be8816f2f742f082df016e05ac5f788cb19c621ac3ed85b505a20e5c5998351013a07a4460966101621a6a0b5c3a10bc216f44e0957d066e0cfc16580df16662de416e809d2a3608341cb882e816f0acc2da4005800a244c155408b868a05fc3a083310d12159a002c08b0bc2244c5f585fb10d61f6c43491e30a5e00144d7957d23920b4402f91cb2cc2052409c80b1006602840b583cb0fa624243ce40058bc22fac2fd886b0fb621a48f185f9074255f48e482cb00be0e048e5966116de2dcc05f813902a202dc65186a5000917e65e9829f16d5022e2fa8795073217544b5877f0efa1b0416d85f907421784662886905960b445888345011517e62de89ae855715f42bc8be2842f0b7c29785f515822b341cc82d1152e0b74499879505962aac4a892e703d2085c15589a08b73324c5e3459f97ba16ec3d5859e8b6b2f741658b788b3f20d45b544cb904a179a1aac49d1a150a463388b24850316d414082910d5e2f046728bcb0e7a15d45e386dd097e16f43c14291850216d41488bc12d3616d41408291178233945e58a3f16d216f4ac687db10d615d42fc8bc685233b3c2ef8a4105222f4c26585b90b3e0acc06e857506a9167e2ef8a4105222f4c265958316d50a46767859f17ba0e3c52085bd0dda2dac4a885db0aea5a342ca886b10de2f5c3ed91eb106e057c4b09209255202c438a86b305222f5448a8bd1164a10ee04183fd08751bb6ac28bd48b3f29040d485f50ec61f742ef8bd70af2561c5b5922f07660b741a28491193a1c9c391868712d112d6317954c8503267c37682812d3633946d386e3056a12d2140c6ed133e0e9c6728281075e17d44cc95c5072657c406783bf066e1e34985922f2d521c541e493fd025a04d492380df096210f42cf8c270aea1cea4ccc6ed133e369c2ef8ce5097e16f44cc82b50aea2e126d3c2b51701267e37685b50b7a34cc454883f180e267c601464b8c9654ba140c6ed050216d4528969b1b4d0a066d386ed0b6a36b41d78393050136b61218c069b4f1bb46d34da9ab0a301a6d3c2c1056a28b26d2c19104c13686ac38bac9b3b133cb6141e394362c540f18b4a8ddb1abc37644998aea5032247c5bd09ca15bc24784988ddb16d476786ec9b3716f433646ed8b7a27ac376448f891e15026c6c9511b1716f46bd4d138ade561a4f5c5bd1a25267e2ee84b913d51e868f587db071e25843d0876f01620524359899e9ae30e9c2de86df254126d626895828b6b0afc2da85bd13692c1e2ba8b06896b2e145bf85750e7a16e425a466d8aea19b22dac6af0b6935562de84cd17e912d625a87828d5f0ecc16e958b068a05dc76381850d5d329613493e28b6b0afc2da8a3f05922da44a88cdb115220fc6b894de8b6b0afc2da8d55194935ce25f8a469aab0edc2de8d551b1603726aac5bd0bbe0e8c4898179149215e411089c10e720cdc6aa4ca5857e16d46b98a4e963f29bc58f45b5857e36341648b71074613042de8ca52c561ce41a885b48e5b15d43964d91ab1e4d940ea4d8b9b165a32396c5db0e5936361db82b30dd303742ed85bd1b061ba26c5c86923b6336a6c1c3b71b0315d406e496b8baa1b344b54d7f807e4c6a6bdd68d28fa21a26bcc53f206535ce2dd85068bf313042fc4d7189822f1a4d1c047134520062e888009adb0ffc52583149083160c6ac47318e6221026b2c1712bdd35861d88e3c9aa73be478d84171dd1350e2c68d429a9f0d747cb4d4d86ba051a2c6cd4d0b1a32226a6c427086610d47724d499e0637ac2108ef09a875a047804d3f809e0fd269dc00f266934ae61690fe9a47032c6cd4777a69e0caa2dfcd2b0b7d02b62d987770159252e3e785b2842f0d9c1a2817f05be2d444a5821711f134660d28301033d09960bd817104ed012602495f304c9344612c952104c532ee2e98cba8f670274ae4404984ca5a3c02441b18f6606c266fc03928512fce5dd927c97630d746b64a4b85c20564a8249dfa7563502472c5c311c9233e46795a2936f1cc49fc812c9017027490542659a4e09946b1880b17b61e547eb426584ca202c6938b9484cb26dc132880b15d2) (q (ReplayFast.packedGroup 6 0x1c54333876d0baa18ac4484667ad1a2ef21e8c5bd070221a4435887523c61f6c40e91c907a258bc19f8b2287a30e842f084ab07a1126605f83c3aaa20f0a110c64d2aa217842de8221093217ea326c6a7017d18ae25589d28bab057c3ed87e110322274b17890f066e199a2cac1bb0957478c0de81cf02d5078e0f181ef86a20b7410493e9264207bc01380f71b09117e2be8b8a83c7078c2fa87cc87875a6442441e3817e078c48983c309f1078e05f886903c60d44394815f0616333c1b293308787273ca6f4355834e06742b6957a85231fc45de414d945e042c5c740bf8bbe03fc0a68291156e02fc1cc87630c5621dc434886d23b61eb41a288ff196e1c541aa8ab919b65544557435587621b843e5875915290cae5c8856f17250a460a686710bc216f42fd8221852221a20a6c2cb01fe08841e180ff044216f405f85df0bf621a443588510fb633840a6955115c9053607f85df07620d1416e83990bea55443ca8ae10efe175436089bd042a0cac5a881650a862b9a05bc12107420e2c2de85e10bf655f4950823910d221ac02f87db06b202dc1aa814c84430b2c11085bd2aa2324c62642218af216f41d48d7b04410a4616e83451ac108862f085bd0bf621ac3ed838b1b5e08e402f8359016d02fe07f80bf04422adc07f82908443088405f85bd0a0e0e3c2f095510b2a2e42110c0bf2aa22e5c1d096670bc216f434d957d0472119419f80df02ca0cdc9218b22817f16f411085072aa2088405f80ff0fe5088605f86ed0b7a03fcaa88aeb04421ce4161864d155109d622f8ae2817f1bb405f85bd071617842fd886b0fb647ac537876e817f16f43769551017e12ac62c40bf8bc217ec43587db2cfa0e2c43491e305ca0e84abe91c904ea017c8ed9501017d12aeaa885e10bf621ac3ed886923b6478c4d583a929aa4dbca8084aa8ddb1bb407f963f0dda16f407f85792aa2141c57246ed8b7a55443769551071617842ca850708be3132376c57905963162370c20916a1145e2f085fb10d60e3c2ca83590dd90a4655e838f0f3216520f1c1e305221d8c1cc85168d5b324c541454f99265354016936e8a2f0b741a28a728523145c148854f2aa223222a7c54f02be0a442b685751e8e07922a7d5510a9d19c62bc87dc8a9f153c2de85170bc21f8c338454f8522145c07f83c3aaa21b82148c3c30a2e03fc148854f2aa216f42f085fb10d647ac3ed8a6d13421bbc904454f8b7a284c4ff8a050d7e0d3c50489e323d654d43d04291878616f428b81e301fe153c1c8834f0d5a17842fd886b0fb60a4451e894102920b74a4446ad81fe0f0c391454f8d5a178450243c38786145c07f95510b7a153c2f08a432b0e17842fd886b23d61f6c6cb9209171a1bbe38a83450f41153e2a78aae8787145c37785e110a6290c1d6834f072217d451f83c294e723fca444a43ab0e2e5a429c6ef0bc216f42fd886b23d6145c42983ad069e17842de85fb1aba21a2184c309005623fa429d587299a2e42377c0ff0dde2af452195868ddf078c28b80ff0dde0e44429834f05ba52246b488fe90a7066ca3f46ef95ca553c55745178a2e15b43778d8310a629ca377c1210a2e15b41db80ff1b021bbc429c15f1e8d199e38a8e008a2f214c2de85170bc2199c2fd886b0fb647ac19f8a29163e2852429c1210a2f0edc07f85168ddf18ac16488528ccf17842fd8875103a1bbc333966a83c70d140f146ef8bc20e8423282cf2c51078e0f181a70dde1d8c1cc88fe8ddf078c0d285f5147e41341d8817f0dde360251fd47f0f2123fe16e9321135e055a11ec5f511fd078e2fa82dd2642078c3b1839910e626bc0ab819d02fe16220f1c3b10ada03fc2fa81e307224ad20f1c5f50f2e3acc8088517047a17842de81e32afa045c1658a14935f06b454246ad8d5a29b21f1c419206503fe1da82dd02ee12441a29321262a0854ac492052b16168407f8157033a051c1f1804326ca0c324d0ca7514c5267e2bc8c44933700847da853f2049211610a88448fe72abc3f98ae48f33177455a45bb8b760e3c3cc4999a39e2c02136c26d01ee111406380ae8c03180437247238e46284a47fc79511fd25beaa0886a90ff59146048c8718de21fa4b5c41f229908ce11992fa92c31b746264941871616f40d94933a67a0a9a473d3b111ce0a9a48fc6ff20ad1f3648f89cf0f99239e15187b106ae1a04473491584ce0e5caed49098f2e23fe2fa84df139e4102465d64126ca25023acc68f0eb120be2678c4085575174155482590d65b1a402c1330262024418a47dd8afa2e723e4c16b03751e6656281b28bd7025c2f54015802a069239dc69d0d1a415a391c9ff0fe62832376c38f0bc236bc11c85fb24c205aa356ca2f100a299a353c15f0b063d1a352c57d17351a6e2bc8bb88d130e946a8467198a631344028b8e8c5715e455b461f812e009a2fcc6bb071a25ba155c5570bf20aac15f85bd03b2313a155c5570bf20aac31582bf0aae187c2de81d90afa30e230fc557074a1784087861f0b7a08e46d785fb00be039c43591eb18a6266c90c81f48c5718ac15f85568c57155c2fc85bd1ae2076448987c88c3f4a9c25f95808bf30a042ab85f9057e2b9a2fcc2810aae0aac2fc82bf15d6187c314c57d15bd187e1c7861f0c522b8230fc5df0b6a0ad415d862b155e2a6c35980cf1ee5) (ReplayFast.packedGroup 6 0x17c05b85bd02aa17842fd886b0fb60e8411c957d09ee00142fa82cb0072002c264837d08ca472cb3082e9016213647ed812f013a4fe20aac5bd030a0b2c1d192a11952351416886db0e720cdcab58a9480bf02dc0aa834d089613dc2de85e12afa27142fd805f10d61f6c165800b2396598415f814f0296028449482b2869b06141618155816e06d42de844b09ee00e62f085fb10d61f6c1d0823902ca55f4165800b05a2472cb30814f014223743e080391a5e240a005c05f000a24bc8e59661006604e40aa80a1001506d62de82cb02db061451c40b7816e05b42de8185036a114c57241b58af216f4002834d036a114e5eb81d9189906d62f085fb10d61f6c00295a30aae076460340b782da58cc0b680050b7a06141a685e10bf621ac3ed80b711aa1a340da809d041256841a58921054d06d634e904282db06d405b85bd02da0b2c24c8bad239e0afc4348b7323c60b448e48b1d02ca34ba0b6c16d000a0b2c2bc8b8282db0e042de83a10bc2270411c85fb066e059443587db02da06ca0dac1b5030a114c2de849709322662229c0050af22b5a0dac185036a114a161c5b9151d06d60c285bd092e128208fc5dd0b1502de0c280050ada047c2de80b7058617842fd886b0fb606d2161cacf09322b920dac1b51722568c5bd41b599c225046228153180902de08f85bd0ada0b0c2f083a10bf621d440e95dd0ada16f42f085fb10d61f6cabe83a10472017c4348005070206cc0da8689027200cc45b80a1016e24bc5bf8b810f3a10fc3e98d0b270d0b0e2b68185058616f42b68478869b16f4567834d0fb621ac2ef85b50bed12862fd85dd09322c0224bc86b0fb6568c1f1c2cb156d047e2b68185023e0f8c2de85df0bf621a443591e323b61f6c250834d23ea4dbc24b95a3189912868ed91e3000a2b3c8fa936f092e301a1f1c11f096215b435183e288f30df42ef88fa87c715b40c282c30bc216f41f142c3800a16f455683a305620b0c95043e38bf621ac3ed83e288a7001412543e388a65982161c2c30aae1b6caba8a98869b568c572411f823e17d41a6424b85962ab208fc56d030a17fc43a881d10d61f6c43491db0496047cad18ae512c247d208fc5f50f2a35f42c483050ada06140bf84a10dd6047c8308479025611d423487ef1d66408c2a483e2894334bc34e905711061a3424c8af081e3017c078424b8ada06142ff886923b600141258acf23e6301a125c5f50f2a06147b880050496155c15888e2849717d43ca856d1afa1624182829504961284095847508d23acc8118419206611e42a444a1a9621cea08fc18507460df41dc8339025a027408f85bd2b463544596446b82c606ac98f424b830a00145688c15180602dc5be41c98b0613ac2f981790ac64d2434281a90ec64a34221824b2d5a1ef423581c906b6018a1c2c9f5145d05a6250816885cf0e141d182e70bad127e1e78a6c847b133451a4185830a0ebc2fa8274830b061411e448f8326146a0f1c27921bd061624781e30a1606146b184c107a106160f185bd0702562c0c281770bbe03d41d18a4b05c6009c04b849f033e0cdc2b684648a17123c0f185db0e5a16f46b1958b030a05dc09d84c101ea292c1718027012e127c0cf83370ada26ec2fb886910da476c3d6873d2a021d7c92886932d051306ac5818502ee0d2407a8a4b0c3e127a247c1e3000a1744902958b030a05dc09d85a301ea35b45258731004e0b8c04b8dbe82df0d740b742ab8dba265a121c5a11a99078e247824319ca0aac0f1856f0c550aae121817919ca123c0f1862b0b7a0b245d684c111b61ce416784b91639078e1218ce503c6123c51b82cb14cd090e24782ab0a16090cac28c7d0bbe1a42285c2ab0b2a16f424781e3000a292453381770692562c541957928421b8c0b1850b19cd0aae2ca848f0baa18ac2ef82ab18fa15d46d042ab876a16f400295850d962e0c43583870fb606cc0a4817706920684155856d0e720caa315cb912b0a31322eac3b50b2a16f424781e3053a299c541817705561ce42ba832a8b2b078c1db86e88adf0b24121cb7304862eb2247c1e30b2a177c46985df000a0a041da862b0baa05dc15587390c8e13e42ef80050ade5ad4ac388691702214424746478bbe0a7452b96b524c6123a315c00519ca29446d48b7a8bab001406e8a511a262dea2cac595119e0a022cac5b703c605dc2ca85b7000a17541648b810982236c39c82cf09722c4a2eac005059628b22cac15306760f6225cc34b2add0aae1a4886683c7358c14085bd070e48140bb83b30bb2078c1a482ab0ada17ec43587db036605240ce809d0c950aae1d982aa83c756446b184b903c62ed45fb82b118a9078e2de81e313ea0a0225ccd6305021266ad187db1049124e6b1828087a3562cac880df188e2f643238c4e8787564406e432b897e1b743c142ab82ee202c0d28ec7012e0b8428242758692146a0f1c5df2b22078c1d386df0f0e22a441f82b50656162c5c741e397ae2f545ec84bf092502fe26284b915f100162de82e5017e0aac336800481ff16f41d28d7a817f03fc16580be81ff126405f85bd03c603fc2838abc817f078c05f80ff2aa22abc1e1827515d5068e04e81a28443224444d91e323a216520f1c0bf03c619341108873068a0b2c2de838107421784172815f09ee0f442fd856d1c02)))) (q (q (ReplayFast.packedGroup 6 0x4bc1d482391b5e00b4110c9890aad00b68ed8cd523ea478c2ef85bd070e1264411968b039e0284019814b01d6092c016412f8bbe17ec43a881d10d2476c1109213025d08864c48ac0803715f42ef85bd092617ec43a881d2426006c2ef85bd0afa13142fb8869104e476cac8958b07a2088406f83fd087e129a162cbe923f631aa161cc030a0e306214fc29f15d638a4567429f99b6236c2838b0d0e721f2c56e424b893a03b407488090f4e14f438484e8845748a40058d632426588c575422197aa485462741b586a2055c4e641b1868a0f520d5c34511fd053e1b682fa827317942a141238ada163208fc0cb122903c66b186ae819306ac38940bf8aae2f3205bc0c9194902d618e863080eb06ac40840398eca08aa00dcd6317a6177c68e88a9107e310c08f899f0aea23dc623400b80ea061400d832b007216f405a8005001602dc5be8939024603ca05bc5e1098a17f443591eb24820882005c07500160614078801b065600e42de80b5000a2e845c48387098a15f40d8829f08a62ef205ac00517562dfc5598b990bc202d200dc0b70036061403a8ab10b7a02fc3f18b9a816f006c07885d1030a01d412580b703ca13ac2c181b50b7a177c2be85fb10d221ac8f189cb027102de00280750b7a0b0c4f984cf0bc217f443587db2d16052c0a7882310d2478c1c3936f022602da161c00b0036133c2fa84df01e20e544e1824b030a01d455a8ab90b0615f43469173256e4c22125c18500ea133c2b9886923b618e44d98ab4827328f49df8bb28037006c2de80750272324c5cd41398b7a006c2f084cf0bfa21ac3ed8869021e01d400289f3070e5a2c411814f029602de66b80b6803701d40c2800500162ac45568ab500362af41ca834924224bc454a82bb155501d603a81390586178452d85bd05e908862de857d049504e616185e1136a117a05ecf4b1fb501d603a809d00160d4c16185f50a360e742de838b05ce0d542b68149053d01d608782c3000a0b142de838b00ea117c59b813916ad01d616182c5021e03c427b80050bea0ba411081dd0f1a3fa403a856d017908861c585bd0bc2306441a83a904410ba616285f50d3a1e343499056858b002c16180f1000a0e542e9869d2a7e16f41c58465058e100c2de85e10afa0a7c2fd886d0f5a1a347ef82e905891196087845f0b7a324c609445f8afa02f2229c14906922102161c2c300160d4c2fa83bb8756146a161c1850bea1a74195878d1b0e0b0a195cd2700150b0e2ef8aa91b3a2a72078c0f1030a0b0c55b85bd13ed0b0e16184990bc216dc005857910ee21a44c4832b0aad0e961af94c285870614078800509322ab20d8c5e10aea132a078c18501e20b0c1d281b1030a03c416183a50b7a1ab21d2ca0d2b0a2c021a6c6df13ad0b0e2bc82c286570d24ae142c381e20cac002818509320b0a195c32b0b6e1344493432b81e2061400280bd0932280a17acc9314e10b0e5298ad10363178452d4015802a069a078c00b0692002c16180f1036215b400283a905ce025c1d58d590292058c4a082e129090b9e2de85e106aa06940a481652d3e250209cc6bb106a16ec2fc81391c610b0e0d88185058615f457842c38af206c2078c1b10aea03c214fc5e112de17ea125c3a90a2d06c600581b10bea08f63c694c4836308f40c285bd00160e54002824b0b7a0d2490892f10362262456341b193122a5c56181530361092e1ca85df06924bc42ab8d4b15a108f608780bc83b3196c39741b18e3a0cf434981b105e906d60028aad157a006c55a415582fe482a090c5df11e503c62bc857d18d9017e2c1923480170554078805f0b7a002c06f865080bf05540c285df0b7a002c06f8005155e04842da8ae3053e17f4570886910d6209c3ed88ef00be2b0456f80f701f61b744078ae7029a160c275880082db0ea43504155801606d42f080df074206f42de957d07021784332414d82e2292a097cd330aad039e04e95a08017061400580e70bbe04840a68c9914b62992090caaf15c6561450240e7801616f40738121059608f2073c5bd030a00142cf824b0bbe17f443588750fb620748e5966105ce05b205fcc93146902d6aaf857d0f5500e62de8005007202d44fc894910d61f6c8f58ce124822af205acaed10c22bfc05f857d077500e65568ad30d7e2b72005c0e7016a00e4005812f171a2dac31f8b8e825f178414f82b517a5039e05a80390016039c5b585bd03b22e3a073c0e7016a002c2be82b517a1039e22580b50072002c087812f0bc216f42fd886b0fb6001449a8b7b16d6208cb4583a5006636bc11c80e719bd04be0878039017b17842de85fb131202f205ac0b50016117c01c800b025d04e6019814b016e2242097c2950b7a178408780f1017a17f2078c4cf097e30e205ec86923c6535443587db0b7a0e2c4a0967d017a03c205ac00b016a00e2078c139016d02d62de85e10bf621ac3ed8869052a043c00280b5070e208cb458033029602de8f183a9039e153a05acc93180d00e600581850c52061400580b700722b0402fc1850b7100e60c28aaf0b7a043c2ef85fb10d61f6cb3e80b515c60a542fa832b0f2a1cf4573858302fe3e340788fce801706d400582cb0b7a324c352400b816e00e402f85bd0742178427b957d0bf608e4435887505961f6c40e95dd0015017e0c282c28073) (q (ReplayFast.packedGroup 6 0x1462f85cd0b96517ca328db3051a001462f85cd18962e5c06880c11e9d0f460028c5f0c1a172c62c85cd18960f7c89343cf8eca1d9c12443cb924a1a721cec1e9072e488c3ae93d681530014054438b800a130ca45434d800a007462d8005009230346b18bdb074e0ce600295c118bd0bee04e812b2ba90076165801c82031efc2278020803b0074080800513ea57ec6428bbd29ca0cec5868d41057e0bec40b4101800a00741d181011862261461a873d0bca54040b088a311521f6c3f4833915b6358c15f80be820300740808b85057e2f2c14982d1167504063c783a30bca0e2c5c4834d13d23374080438b87020e8ca8088a306b222a43f491eb0fb6179439e816129ea4aa419c86b3071627a466e8c1c87172b4c55684d708a2185a19cc38f0b920e8c19c434d8746540445487e90e7a30ac56e92a713be2f3c6948337067e297a19cc7c91a510beeb118bfe803b0bec002833900920d342c38d3529ca0e2c56c8c27183e18fc00e8bca87170014024834d0b0e34d400e86eb07160afc5e3438b8746540445185e50dba0e2c55f8bc52622171c21f8533208d0e2e1d1950111521fa4953838a869b001402494e5069a2b6415f8bcb073a0a4c3ab434d800a0124a72834c87170afc55f434d869a088439e83a307960e2c56a43cb941e34a21c5c5e515ae5594569434d87465404452925d0bca1cf415f8bc9178e2afc27285710b8619a4694849b0a81007600280490b0e053400e433986720df419d89f5071617b41a6839d9a82588c40b438b86760df491e8b02803b004c51280fb012e060400e4355813a54321a6c8ad0e1d0ce600294e500910bee17d8b8507461cf42f29501114a497419c8b8309ca15c42a08b8107fa2df219cc0050746540445487e9114e1ebc02485cf0b0e2e0436e833916fe135c97f8aad26de037c0a6880486732e042598b7c85f70ce41a688cf05f50d36002804909ae161c2b485d906fa0cec4fa923b175d0ce6002804929ca0e8c19c8ab90e7a540419d88a50f5a1f545584339821e0ce419d89f5175e18fc69e433993ea2e9a17dc9f517690bd62f68d9285d30ba44c58cf921e61d3c8dc42e98e2a217467c919b0eaa43d2140c47528c9085e0028dd08247350c0918217191210ac88f4217886e598a0e8c005181a1c7462b41cd800a1b646954185800a2e54a378a6a82ef00140e88c0d067a2d220b4c00514ba0cec535414b82962d9438d8b3882971c6438e8b3e8243001499741019856308cab28c2e81ff4e7c29485a108ea184a068cb970d7a312a05cc2092bd902ce00280d080cb1aec35c8b8c805b0014628400b8dbe0d52002c00b000a03fcaa885f51fb206c200dc76301920caa005c01b005a002c3b485f51211002e0168065020202e40c285db001616f40329691128617f443480b310d504062de806505ea294205cc2d5181d02ce41391db030a176c00585bd00ca5a444a182d50a763012049c2d510b5019603285750309019600d802d030a27d40c283cf00ca024c0c28cc710de20dc43491db001603fc40d86db1882474c2688c5308762d2a049c18513ea127a032c0ff0126002c69085bd030a331c43587db10465a2c0a5803310d217d405c847d01661e54005969101fe099c1cd83b10ba617d43be92670e420ae410a82ad020205dc4d484dd1f9642dc03281cd02d1040616a8ae081730614663886923b627d40c2873d0501024e05c85bd0bbe17ec43587db2b460e1c07f800b005a04041d181212542024c19c86db23a62d92080c0b90b7a177c2fd886b0fb6568c8f5922918b102e60c2852f017203fc2fa800b2d1e0e540058267245e1b34ac7951f00f24d940808732817306144fa8185005a16f42ef85fb10d61f6c17480b9042d0bd62668a56850348fc53240ff81fe0616005801b12a103fe01680ff00360bd42ed834d0502002cb48818507460e2c26a85bd05f635521c5c34d1ae616f41c5418580360d340c28a4085eb0d342de89a905ea29041c5c471148d0d5636e8bd4830b0bd407f834d030a5a44483828085eb16f408785df069a03fc14083cb0bfa21ac3ed82d505e90d361d3800b0036363210bc47d188903fe00d85df069a25441aa80ff13d6085c555434d86aa03fc26a85bd069a2c1a1aac35501fe366c50040ff81fe0d564a8800a81ff235c65e80ff12a247ec15a8a3486570e5c1a289af03560b749eb9321095d0bee04985fc85eb0e1c83442e99166299a173c67d06610b0e1ae967a817313942ba80b8838349fc764807703810a7e9e3927f049701dc09642398b261292115c6cd2821088606786cd073648da0dac01f0369007613383b1002622ec07b80fb05c60072049c38710d6366443a401b80165a6c00d82210016358c1158267060a16f41d882932c4647740498817042a084c264818128d208e496b82c3075257744f8882e847330dc9098c10845716f456f84cd15dd0886005969b003617d43ca86eb0899006e016801a8127177c2de86368037177c005801b1ac616f42be84cf0bee21a4435887523b647ac40e80930456588c2de829f0015024e2fa87950016099c04989dc825f174c29389570a45006e00d802dad36002a00dc01b0b7a15f4110857d0b7a177c2fd8875103a21ac8f592132452352c5ee401b8bbe002c2fa879512b616f4087857d003617ec434886b0fb6) (ReplayFast.packedGroup 6 0x13fc2bf41cd8f2207322dec5bd0b2616e415b84ae8bfb1b1c30e430f818e17f20f8c3971a4607c418782888d5f0d0c5aa40c18b92030435641bd871e1abc0de4723857e34f21e9c6df23ee4c448ef83d3114506f62f685c70d720e3c68781bc8e271b7436f8b2a8e1f1c2420e8f0e8e131bbc37e843308363bd237ec437086a25aa377cd491bd610e421191408ddb4144756939d20591ba62cc94088dc7544c4a6447788ee435a370d341245d1b2e917878e8d83173c64646a58d4a210c6458d308d5f17b492444a38d3a128a356c6b911fa53d2353c66104051a9642186a50856104c77a46a59dca107c88246a38bba54f234dd1bf236e1bf48c84691898a0afc2664689803a2d1c54d8b4116862c9421f84b70b8e211a338c5c913b119b61b9894a8cd3544c1f9920100c5199e2cd8f588c572154ab145718b9a53f4a9344a3848a415a223c269018a02bc22388ec891f024404b812b025220e42f543c59a5a03ca09cc1392a01090e2b884e50ee1070e1d18cf68383073c16882c709a905d6024878c82df44e418291b710fa10c42a493c71e5503f62a180f9857e167a066c0cd0b6e0afc26a40cd856a0b2c24940c781e203e4a7280c71ac6027404b8191032e066c2df83af1efe0efc0e2824308b9031ea7280c7019a1bac251834c819b53940b785dd076a03f44ea9599026604b40ba80cd09b105bea7280490f264182063d4e50c960ebc67281c1018e13643338135026603f42ee86eb228a3c1c20c8425222e45fc0258f76818f539407c804903860334063817502de3dfa0e1d4e501f2012409681c302df117467283af0f1a16240b783c48387192ca72812d01fa1bac2ee8ce5075e070407c81c307da16220e1c3af0092123c0e2891d03864f2c315930b2b89070e6a981c3084a106489541c3a2b610c48844179a2c61bfc8ad40f98c965394024866919ca128c0bc81c311ea1e4c2ee86eb01f203d427991a90bd6009c79588a1085e44e2334d4e50cd208f6024823c8cd35394078834c8ccf12ec263858c8ccb12ec2638c428ca35404627464ba9ca192a326c619262e184a325c64b1ac61132325c04908ca192c22f8e65114647ac90c8d390875192e15f853c8c8f31ac63395c1182518f602581348c7336cc46c41bd8d7206f231bc5070092142a184c2dd0612546200ac125002904e642b81388c6b45dc99e917a85071cf414146318e361c645c1462b8c465112300d2750c0118a64f08ab30d762bfa114d5b7045200340d7437186e20d4c34e8cf28c3f000c0d7837306c20004359828b28e10dc61d68361077d08a6adb95cb111e32b41148c94860f0dc401583068bff1c6428344918f221b64107c5d720c905a610780b302d1083e2fe80a9067e12bc19b820f0a9e0b642dc82b1a3f6127a107c2dd0922564464e8f31041e16e415893651a4a142a2fec0b30b25139e0248796839f131416584ca837b0e3ca7a84e71c62224401991e3039e06ec4d381bc8bf740cc7598419204517de48686350df61c0c8d845f58d721262029c277004e0a3429a80528be7033c243854d2d51178e048809d043115fe216881f10b215fa2f0d0430a6e40a22efc3b10e822112002c0051bf9177600295f68b7f00142df4049800a01222edc00511d5091600282448baf001461645d5800a376a2dec0051b5516ee00288d08b73001452645b7800a2dda2dac0051595167e0028c008b2b001463d4593800a29aa2c6c00518ed162e0028a7e8aff00142bf457d800a2a2a2bcc005161115d60028bf88ae7001462d456f800a2bd22b4c00515f9155e0028ae88a9f00145084543800a317a2a0c005189114f60028c3e8a7700145c34533800a3082291c00514b9146e0028c0c8a2f001461a450b800a28ea283c005177d13a60028aba89bb00145d444d5800a2e52268c005176d133e0028b3c899b001459844cb800a2c82264c005154d13160028b48898300145b344bf800a2d8a259c00516b512be0028a26894f001464044a1800a2d7a24fc005150d12760028a92893300145f64497800a2ff2249c00517b511f60028b0488f300146144471800a2c3a232c00518e5117e0028c6888a700146314451800a29da227c005182d11360028be6887700145cf4403875217b431e88a30fca33540dd873916a50f9e6b2816281ff172c2c3894d05c603fa149c15f0e52149a141c6dd07fa15dc25d840283db03dc21d41878506474c1f391d32c1a0a0c8e9818705262694a40835d01be082414692870696582498a8da50c4207b457691e118c110ee0b9933c85270a4c26d43e78cee25c434a43798f6205fc9d94283934a474c1bc828304120f9c12e96c925c50f9e05181252be90de68e989a50412099c1d883e701f6060413b82e106f20d5c9db89fa87cf028c06a95fd25fa57d41f381eb276e194c12e418784ce581491b40d1800a317c06881870b0a31720c3c00518be10ec57594bd17ba03442b68c410bca1cf490a88a5114e314c92e87af030d10ee6298c4109760ff4068856d07ab0ea436e873d0805034662080d118ba15dc06883d48807178c3c488a5114e49743d782390a810f5662986dd18ba1e3c39e83d1a3524cf48d740d1800a317c2f78c4107aa31643c7861507a215ec06843d198820f5462c857b000a317c3c786190bde18541e88c4087ab00144988c5e81a3))) (q (ReplayFast.packedGroup 6 0xedc36e94dd05a21fac45182bf066e0d6411091e12622037c07680e902ca07d41e08be916da0cbc00e43c18046490c58b422195622a7456180cf0442099c57b92232b522b420f6c1ed01e10e7e16583050c962e6c57780cf2d0e0afc5f082212c46485c1e08c6b102e20c460940f181e211441db80b281e30b2c21d804908ca0c14078844d1ac615bc1d095e90362113a078c0f1073e012423295e9089d03c622f804908ca0d141cb80f105ba33442b787e5254d0f3e1e991bb079e47121e9c3d30e8a1d448d743d3a37a1d1c8ce43cf8e9646b21bfc94524260dfc5be43cd8bda0ea48f191db29aa1e142f381650e72022406e43c38d7e11921e0c8a30fca38d21d7c3b124d90e0e1c183a30772205c2f689c910321f6cb1e85c92bd212aa1d3d27f002e00644f7438d8b4618521c3c54d2cfd02ee06c86d501763cfa1bdc3f52d9e0fca19ec1331cfa03ca12ad2010cc2095428e844307e902a605480f281730ec405c413b867a0e1c914889123b60eac44b884d069254bc1ae813b0b6a34b466a837b092d04eea97835d069233942e28497027613ec2ba43878ed2176c2dc433d89260e9caf442b190be15aa11ac2350269085e2fa859e81e70e34297833d0562085c2a785bb070e148c079849d075e142c1ca852307820f3425743af867a0ac4669438d867a0ac410b854f053a27b42918d2d0d0612721c3c33d056227b219ec1690b26350440b91db29ba127a158c795042e0ac42dc945d0a460cf414e854f0a461f5c3c683492b861f64ad1857d09d6160c1c38267197634dc98585c70b150e1e1c684ae867b153c1d58d1f0afa1e343eb85e70e7a0e542e984af114a22a4694833d0d1e1eb43f480df06921d7c3ad94d50a6e1c540b283870f010e36163850a870f14bc24f88e70dba11dc6ca90d48563085c158854e86f705fca4c421784ea164c1c08169042e070c39e83c284eb0ebc13a43798b9217e41e943719eba3d947af8f67032a15fc7aa432f89ae1ff436685f2865b16140cf43178b921ab2151c383071a1352148c3870702146a137c24f054d09b60b49010842f17a424f4185842e061211ec3b7003908563cb84a283fb2eec20640ff8dde1c2437e870f1de503060fe825a816b189cb724051896a4d92012c23d075a555ca5e80c10e7202d401285cd09ae014407f8321062e087406f837104da1f7c10a8d29058e2aa210acd29157903fe10a8025875a08f41a483bf06be0d7491c80b52aae52f40608739065e03fc554873b16463354451883b004903fea2e83ad047a555c07f80b5069248e40608739297a0efc1ae835f065e1a3c19e82c7157a2eac2f683a919aa171c45188a5114e1eb43d788810ebe15b42ea86dd087e12dc38b87a3094a1c1406f84e307f614c414882a30bde4c0205ac0b506920852136c3ad0cfe4cf41ab87b111160f3c1de8946843b0a8c13782a6842b0eb411e83bf06be48e402884d72aae030410e933d054a08543a18627102a1a5c2fb421d847a07b626b85cd2ac5014606083ad00a102d61d680c1016a0146104834724224e341af8ca12a8607b41ab92b700a102d606083ad04da0e4c13392390eae0c840c082a5043a0d5c05a426d81fe1c6c11e94bd01821ce4136833d0ce24ae444891db065909b611e80c10e7252f407f826d065b335491f875c84db1c6c1c488a3114a47ac3d68d890ed653bc58c421d875a0a943f393b281ff0d2411e83ad2aae52f4060873928ba48e41df835d06f60d7c3ab821d065e0cb45c48cd5114647ac6c4920925522dfc38a86310d6609b407f432d8e72335499d832c865f33341bc9542865b0b1c59f4235802a04ca10ecadd155a486444891db247e2b520ebc73d1865074e2e78048837f075c10e81d281830d2411a80c125e20d7ca6180df07620d7419781651ab60e5491c852128ba0cb43ac95ad037d1d663ac875d95420b1c55a47598dba1d6454a868f0e360cf487895bf21f51d6636e92191122476c163881b02fe2a92196c5d5065a2aa41638abc8bab2ecc5ac8b60846b0304978835f2986037c1d8835d065e05946ad839528ba08d456e832d185508d6a2e80c125e20d7c6ad92390a4208d454c82c7155908d6a2e80c125e20d7ca6180df07620d741978165247208d45c0832daa8e47ca11ac0c125e20d7ca6180df07620d7490c889123c6476ca4e40c187624bc41ae832d065e0a84060826d07fe35942f5812c818351741d892f106ba0cb41508393041226dc1ca837b0db61b542ea80c10eb2493411a4759a5e20d741ca839307621754a5e832f0c521b6c0b2931081830ec4196820901821cee33896a516b919c635d86b916310306a5e83b1065a08240608b230ce22a52060d4bd07620cb4104873b15522a7c0608aa08e7747d4451883b23d64aa4012cb5d004a2d822eac3b125e20d74196820907260e542ea873a846b08d4118823f21211756a2e83b125e20d7419682a1072608241ca86d5065e1a744db85d5127a08d426c8758846b43bc11a90748eb305fc118889489131cec2448fdf047e3f523abc3b12a051cee26084cb0d7e12ca398c2d10a851cb637987c48cdf19bc9d746f798ca1af45d046f38c76013c8f640bb817632e2363c3f11b6625ea34dc69b117a1bcc37b91b48c3b0b0416a8bd68a9718242a540398efa499c01c87a4874f0e8c1d384928aff) (q (ReplayFast.packedGroup 6 0x5bc133827104fe04b414f83c306da5af217cc04d0786268a0b7c5ef09ae090430385a70b46053c9a5829f2d2e302c143825d02dd053e00983df10fd014e02982f7029e012417c877329750be602981d3037e0bdc0a780490192135c1cd87630cda09040098cbb0516094c43f81551d92202a17bc0490192135c0e9839b0ec61b2433192670516181c336414f83a60124064839b09ae1b1c0df814f0bde09acac78301066a0b5a135c0130d2a102443f414f83a6012406484d700a606fc3b1866d029e16cc30a80490192135c1cd8773051e0a2c06282ff28b211220a7c0490192135c0e987630cda0e6c363801306d20604b4380010d660a2c17b951704a6563c399880708121c2ca3a40538092032426b87630b4216a42d680530a3a001a029c053037e0b5a029c053019201240e9839b06261c340df84d70ec64d2c17c873328b209ac0a742f989d60be219acec9033d09ae0e98c8d10c9053e9a5870d0b5a16840a7951f06ce09ac1d382f99d9214540cf426b8b5a16a42ac855b0669014e064804903a60e6c189870d0b5a16840df801309ae1d8c394890505f20c0417f872705160d9c134826b12d21abc34e887f074e101c03a8052862716840df804903a60a4e3b98614837f012406484d703a60e6c3b1860f0c06499c35986c30d920004141850f255e06fc399826705fe306a141c46f089202ac09641bf83a60e6c06480490c1e499c359800109ae46ac30180130ec606fc1b382690f9e19b4138850f255e4b7c09681c5021a01dc2fd41bf83a60e6c06480490c1e499c35980010d921b0c26b91ab0c061d8c0df80750506049c23782770a965b44189807e8507074c1cd80c90092183c93386b300021b0c30184d70ec60a2409682ff119a218c2d941bf802606fc144829f2562190a0dfc6b3000211bc28792af068a1cca0b7c69d002621fc9d8816f037e1c4a0b7c69d002621fc375816e84571bac78d8bf1208503d609583c90511032602480f501921e2c1e9819b0c31032606480f5013a012434e81d32ac64f1c149839b04561b1c009844f057e0e8c1688b2f05062caa227c6eb001619944c940c981ea024404b80c88877188400940c9819210ea226c6eb06f1111eaac8048887709dc512813086ff43c437d90dc86f30dfc1bc43fd84ee19d2149c22b01ea074c024839b0ef6161c04e80970122168430c836d025e0a4c29287250ee607ec0ac8d06845703d40248d350dc208aa1e0cd57026503d607a81d30782048c64692d5078203d416bc80d002503d609980f501f604d4064827681eb01242c380f5018a04d207ac0f50052043497a807707fa0f040a1843b05ae1a7221dc1d30782050c646958f0d290ff60e983c1028632341cd8781026a0a1c1ef825927260cc21efc34b0d3903d602480f5026a032c2ae43d380921e2c1e343c381960f0a1e0c3c102690f160f583c3a51234ea1e0c3c10736074c9bd87808783198409a80cf01960fd2091c12300250ee62638012873f1c0c37c90e086ff1c0c4b14379993640da1b6d3a90d4e0fd2162c1d30b9e02a2156c5a909e6257c0134251808601c4a5793c7273a17bc2c28251072e07a404f81312a4e0b7c013848f11f2111c2d4828f131a1dcc1744251881a188c02181fb04a218bc9e385ef00e24e74a57968706f2184c162836d055a188c317873505d10de62cd885512be05ca1b6c5cb09d602240c48524858b00ac943854d08ce4a32156c39b008607ec15687730e660a3c0448973027a23e2156c25105d10886009847b204507d61fe8012837b0b3416984ca827704ec2cf416d8d1a004a07fc0ff0025050e352801281d321fc00940bb87be004a011d4f31b45004e05d802300262b7ca72853c802702ec011801314c2042c61c4013804602ec087864b002603a46204013804602ec29e864b0026173cab18c3d0e7a008456f8c3929b64cf436e91e12076125481640138176008c3258adf0a7a12c426b8c39186e18fc21f816d19d62f4406f8013171503a62e4838f0176008c56f898f187247cc8f086dd114603b4074931113b21aec0fa40bba98a050c156878b29ca088405d81bd2d362e820dec1bd2d362ac20dec3a9097a06f2110c9ad18ca2bb41e28009182102ee13982210d7e02ec15a802517d10ab60a184532d3610ec69383c28287050c14bc3490775050e1a485cd0f16050ca729563052e043c01282ad17ca26fc579837918e10ab6a71873d2a02008445180b50f6a154415682c515ed0ab68f592090fde4a6480542978b9a050cab194e50f160d241d584f90e7a008405a87b524360a5c5038d751562489454e868f24722b0c2a89312852f1cf400483a91a5a34a452980e30c8d088637b86b90d762e62078c3430c65008e168802301e20b5450e41ed8e7a0372078c1ed004603c416a8a0681e3539407841ed8046494caff85ed07460ec416c820903da0dfc40b91e323b60ab40dd8cd506da48320f6c33b05962df2011c10f059607b4110839f00462e64391833f06762c5c16c8b7c80470e7c1108381074657fcb11881707720cdc168829700450e7e11082bf03da0b2c0878bdf16da1c8c19b833f06762c9c5e1809d065f0b740f488c119fa3442110c64b04420afc56142218c9607b457682cb15620e8c577871705a2037c4d28a9c83db0e7c0f682cb0702192c08783a301e2) (ReplayFast.packedGroup 6 0x4ff436581f884771a74064819b278e10d2064c69d029a17bc0c7819b032a107c21894f70192011421b8919083611d49fb96d7129e1d841fb854d09e2188c0fc84510f1d07e64958ff5162a0b5450a40c98336063c0a68431083e1a742f78195086a01c468a94af27764d2c206957f0c4627440648097083604a42478bf308c6224c0fc843883fb3fd458840c983361a7421a934b00e24eec29781b9066e48ac11d837103fa032221ac4352052410c180901888a7114c1e284072069114e80b82f92029114615c828c889f050481b4447a09a408c20390568193118c7fa80c9142d10e67fa892b162110de022837a886b10d41ba8407202510d68138307202d10cea7b84318b322154a578cbe885f3d947b083011ebd10b64ef8a1a8857011421383f2885310a42159119060245e2215c31305fe4492214d153221605048a344278b961b5a212c335060e4462211d08b21060c0483d4421873e410a20fc5ef0dd222fc147438d8b360e3220eca2508a9106e0a6819b0122025c0c78195083509fe371827e8837549c2d084d7264610647ba83148833135c30c95270b42173413f894d0ee6149ca8943b582da410a0a2c5ef028a53ea1b2c36514360aec520436585a60b0459241c5832a066c0c7814d028e17c40e283b528424faa0a3c5f1038a0d949f58097025211743748146882f17847dc414d8692053420ac0b301e505662f2873d038505361a48345031e066c19b814d098a08f402484c1098a56440ac84c8829b01241a48345033606540a6879105ee012424890572b7e10520acc9df1a82124439c881909d605620a6c417068a01240cd82f7029a1b642eb869d233105361a28049012e043c1a4814d0a0a08f4115851b0ae634b42ab441786920d141cf823d0ae5105629484eb273e3dea0acc85502b1004e2178012882710c40094407885a004a041c08300250ff625d801287c315ec00943d389a6004a1e4c42b00250f16214801287870f8400943a7886a004a1cfc57700250e76212801286ff108c00943758842004a1b6c41f00250cd620e80128627106c00943098832004a183c41700250c0620a801285ff104c00942fd8872004a17dc43700250be6219801285ef1a4c00942ad873e0dfa149c3750cd90a3e2c2862a84ff135c2b842438746090a138c351073909ae1628de2830b043c0c24269a8ca18e2114c21b045104e61d1813884ab0d141844125824a35fa030c0610cdd06d600c81b48457034453641d386c60c1a0c0c657258d05ce162966e82d70e3c0b541598b92272a0a7d3c72d2e048a0a2c5cb0bde022427591ed0d0a149493e800d04a905062138012827f12b42c884a8825f1cc426041018a9a050a07ac2d105960afc58840e5824203ca071c101198503862c3929c819303240728a96819303840718b2a80db1b742504053a50e595c7d885110e560fd44a99206803b0e6c3b1804903a6032426b8053025604a400e93c7081a17bc316807500da1854128828904d217aa036c04900a65b7c00ec0130d1a007406480490c1e014c04e9426803b014c00e80c9073601b4056c041025602440af815910f223e417d406d803a014c0c4804901920e6c094812b03a601b42d1860712be499c04e8091032a123c0ab813f05f60d9c133877680db012402981d30c2a01b400e80ad025e1dcc04e81950d3a0bca056c0c900a604acb43804909ae074c1cd8763003e0504056406d80a600740648129025601242f78041012206241568562803b0124064805303a600742f786150736135c094812b0ec6027404b80910d3a0ab43368563051e063c665401d80920324029839b03a600743be86150b42168c24781710122025c0d0896501e9007600e805300da012406486070256135c0e9839b0ec6025c0a2828f0ee601b404b8145196e0bea0a2c66d028a23e200ec0c900a60e6c09584470026027434e814f051a0a243b982672c9e1bac00e800b0d1a41420a7c1a103a60f243c08cb70f6504be064805302565a1c02484d703a60e6c3b18203051e1f3cab6866c80a704bc029814f26963b24a6d8330829f074c1cd80490192135c029814f034e255c16b414f825e014c02480c909ae074c1cd87630c1e180c933877d0d661b0c00082830b66143c95792df09ea05040ce412f8092161402485ef00a6032426b81d307361d8c0a784eb025e19b417b8729048205cc49682932a3d05ce00985610f6a21fa0a7c1d3009203241cd84d70d8e17bc0098763029e007c00c80751162189431688f10d2a21fa0a7c0490bde074c029839b0ec656440d381a5029e0be40be817314620604480812c829f01242f781d30c2a03241cd84d70d8e014c0099591034e069417c855b02c628c443f848d0d39014e02480c90026135c0e9839b0ec6014c3c0877d0d661b0c36486070c1e000414185b3029e1b1c0b781bf09e20ae4ac8822b033e156c0be887f04ee1a740968253078a19d2115c01305f2058c1a882fd0d3a21fc20383fc837f592c135416f828205140cf414f809203241cd81d300a61df43c084d70c1e1b24223872d02de090429482410026057c00e814f2d2e302c005868d045505be0e9839b00a61e0402480c90efa135c364872d04ce09c413f812d053e05bc9d480c7078505be30782d680a70124064801309ae074c1cd81bf00a617bc2f8860724ce))))) (q (q (q (ReplayFast.packedGroup 6 0x6f2028c0b90036162408780a92d3654bc1ca96b3024202d4028939303ee122409b819703224e34343874309da49cc109852b07da027a09bc10f015207dc0418737030a21c4239892b0995048600d952f06be0d740908209199a12040c889228243006c05c969b08bd02e600d85870b0a04dc1e3860f036a048405a87b5242202e41ae8191199a15441bc41218042006c2c2873d024106d600d85850242075400d81370b0a0484a9783932d6611320c2c10f2ca239f49bf8142826f0d2400d4121821e55640f240a586a602944bf411d9dda0bfc77e411ba23645241848f0a8227029c20e4101a06e104c80a40b984c2098c9d8854d010710e4041401f9df60bfc784401b8036007c05c835102020cbc4ca40b9803e006c0598587021e161406e80b902030d2c10495a1079619e433b956a81730b54160861d1a3e2f02052c26327620402041cea11d520c1c7514039859a0b5426a401b803e043c00d80390b0e1614052808302263abc1a28e9f017258943a4875300423aa44aa9392817332447578c8f021e037409d8255242e0e6405c82c916461c6458e4113814a0d14052810f0072006c00f813b0226183cb288e7d28864c6c1cb82550211044e08b811d0276043c7b88f45026e028c0ce81571992042205ccb451536492c5a54083803e029404180b9068a3a7a05cc23f044a08c47548e9d28663a6a052c0390b0a161c00d801f0ada02e405280831d5d029605280b9021e03744be843681730b4c052871d086d029616a8b348073043c05482910072160c06e82d3021e05a40ac84c48073043c0b480a90036007c01c8eaf201a020c0cc84bf2c0e133a01cc1d1059e12fc38e84ce8037006c08780a90b7a061413381210f220e6c3b9951e803711742c3801b0db2173c1cd830f04ce4b5ca8f89790ee60ec401c401b861e161c00d9641014a064c0c681d3036102962c281b12dd20f6a00fc10f032e06440cd801f0166161c2c280b903a60294089964102360e5c187891706d2485a08dc10f2c4a4d941ed4113821e0c3418582232da654641ad83970c8902e60598587003e04ec08780a50db202e4089922b1ed9044e08d8113207a3d041408d150d3a02da05cc14b059e216a05bd01f205e0c1c82940a5803e0c3c00f845d021e0e6c1d88916803f02cc05c801f0c1e066c0c8813b1ee20b5492188e8803f043c04a861f01724aac2c280dd0b0e066c0c88197060a11a454881b5003e029405380b703d20e6c3578d910b9e543c30285b30e2207520f4c1e908de11943fc91d483d3077c0f486d908ed06d60878a912556026c04a80272bea06d423a854d050e24447ba4477a0da024c08d8f6c88eb11bc1cd86cd0cd20a2c488896488df1b642324469833606449214465861a024c7b6811b207902e609d81910b0a4dac05c933d09710d969dc83e2861f043c16a836482775394187813b2d360b54160849282770c3c22f40bf827602fa22fc2c1059a16da187d4e505aa0c3cb4d81bd2aba0d74b04445d85a60b3416a8b1488a31b745a1444f886a013c409444d85a60b3434e8b1b02da07d4814443988724064184902888730e742099012886f0b541698b44883b11a4224441b8bde4a32083c109020e01ccb6043e3a7620cc21eac09d0d3905d60ba84de87a300341fb4371a032113c82142bda78e264409941c5a082408c1e282ff038a415a15bc371048e0af407983d1056e57a429942b7848e0dc41ea82b709310f5615e80f30ed2031c0c3856909660cfc1c142b7856e03c425943d18742031c2b442bd87a20af424c43d18ed2061c16784b286e3091c1db8595003a1052123c24705aa28ca144c3cd102d091e12382bf16dd091e063824715660a241a2838111bd0a260638ab3048e2dfc26e823d11ca277c2f7817f2b4e2e92123c33b067e2dfc0f78b1884773c748c0836d22b9047e16e83972d0e099c08f94130762091c144422f84762b941178ab713060aea117c22f059a283215dcaa3045e0b4c506422f845e2adc11d837115c908be00e822f15ca009456383d105762a8a1e8c01d045e260c5724371856a00945634355803a2c2c2bc86b30d722bec26b85f284770f8c117801d05aa2832117c2cb156e0afc56382d505a2283455181870af2135c1aa42198d3a0ff40fa816d228107e68fb84c8838b5a5c819418f873e063a0a6c0f30bde0a7453285f1140a05342b6818f83ea0ff41ea414d81e6299436e85ef053a1cf40a683fd028d053607985ef073e0a720a3c5ef07a2181c31a4145869203260a6818f0336065406493eb028e071470e40c98d3a03240a6818f03360654182816d1ad63e6c82181f9028a0e7c55282d115cd07e60b681f915ca0b4455141f98a0213fc829882d203107ce42a94f6837307b401040c98d3a08ec022814d033606540f986e90856106cb6b819b031e032411d93c7032a05340f986e90856106c06e80e3037248ac22680c9126507ce11d80450336246410c84db2dae0dc423a85a103f20a3446c93fd03e608ba0fcccf103f1086611d804502322464064814d03360654048841b025623841fa9287051a24ac21386230cc216a427785eb083a02bc10c964f1fea08f458a43718476246402284db2dae11d41b8854d086d0dc60cd814d0476136c2e6861508ea0114b6b891907d60dc41178437851a07e21b8c511068a) (q (ReplayFast.packedGroup 6 0x1f6c40c8d41068e150a0e5c6590046060c7ed81cb0176095c32b86530caa17bc31d81db08fa007c22d86b90d7a111411a822b008e058c2c2818b165108d6617801d170508ae23482f106123a320edc18303af095c31181da8307072c22582570c46075ca1d8183045608d2175c60d0fa108ae329825713f625c426c86531ade195c32a86250c4618ec93e944702265884b68819e8307095c22581d705d650ec0e580bb0cae194c32a86b90d7a136431d8bb918fe060c115822e85d750ec311801d046b279493e41d7839602ec225824d0cae194c32a81d70d7a08d4024801d19da080c31d8b9106b60d7c1ab82bf054a2dca11ac44b0396075c35e86b90176196432b86530caa136431d8bb918fe32d44b880cb018a0bac1aa822b889618fc0c38bfa83af095c32b8653090e13620e5c24d04ae008c32986550c46086c0eb80490ef2072c115860f0812091a115c257187611f20e5c6230c4e1d0c00e80bb0896195c22d86bd0d6e072c115811b1e9a59dc446422b8caa194c02487790c46183c20483570dea469c180916a8397195432980490ef2196432b86230dea08ac0e58fdb0c1e10241ab908f0602421a0e5c6730092188c32081cb04161fb48fe82370f361c1c11a860f08120d5c8d2856522d108d67e4926b003d08ae311840906ae08d20ebc6570ca60d1c3c78489021e1ae4115878f049a0cdc34586f5057e114c22681d706fa1cf445c8476889b1a2c9a1844c88a7189431186e708a62ffa244c2572d2e0e2a243c2470c1e0e2a23ed14306123c12222ce7706123d221a8cea506124092123c3511dee0c0478842359da60c2485741e5a1120c2476141db862204ca092c09d01a73a841b690128047008c32984b10cae034c24387011699034e06983b903b604941fe83b90596310a0edc70100460ee432c86570ca619541398fe120b2193c80d4125848e2e32069c0d307fa0ee4092858d09620d1c04e8585046904961fe83b918ea188c31381da81a70ff41dc83d314f60f4c1fe86530cae12c407985cd12da008c32a80f30962184c3b486230c4e1decab19395150607943a187190e7a45bc17f913a80470ff41e986550046034c07982111511034e1dc80d3024a01242ca412581a6008c1fe83b90caa084463c40d380460ff425886590cae194c32a8623090e5aa4069821118760d5c246824f024a0a9c2318bf480470ff41e9802301e6034e02484a680470ff41dc83d3060a12c432b86530caa188c23e8a65091225b448890e7090e16c42228a89245e05cc06990b90046295c01f927d15061c7400f44899502173c64682cb146511f61fe83b90962195c329865509121de423e448989121e3c3298655003a080c1af835707fa120416582bf16e11236380847a89130ff4329865501a200741018b8f06be0d5c24083fd056a2f5223ecc7912da185a23dc47b05fe0db4773447ba20e0f2477b4479842a183c21a4477818e2c3223ac36104050de61bc8c790d7a2eca237cd3f0a3e188c186801724f9040616981011d420f14754410185f60402234cfa705e2451a232c30922c1117e18483c922891176789917705f60f241b6919722464e6c8a84101a0320f2408044538e7a11368db91c3016a1ed2223c0e9275210720eec1dd17262c541cf906a83bb111c226906b05ee0774841837f1d79113635e8b40888f1af460243e387c60bfc1b68eee87c73bfc1e4910e803f007c8a38f0906124462199c33307c502be1a282dd015e11541b3835f291206249bb4439a2fa0f2478c4437878a104c7824431a24644241bf8ee888571dcca51441d883a10ac1ba839d1e2110ae77b82fd229d107678c919506fe45621f5ceab20360c2481543db9d66408c1e5c30920650e2e7939167061244da1c1c3831e223b9c2038f1887070e0c89082fd22510e0e209801323290de635d86b917450dc61b88ef71e220c04773437186a244841bf910686a3004c184914e869b0adc894434191c20b8c215432f968e2d045a28b15133a2cd2191cfdb2d0a00f4770401f803e442c1b68eea803f0f2400f430f873a3a92186c62507d61122185c3fd0772310a032c06501a10b4e0808ea4859345d48a187f71f8d0b1675383751d45074675481d11d4d0ac62ef810c850351944708134815302a42c2817f068a10c40d2420d888e183422983708153083405442778b2e166416442158502085480c82ff205108561e2833520250836162821505a60c2c4f682df03de02741588741124a0834066827704e10ac60bf82c5042a165c2cc82b086170b143c642d3858a16743c682cf93da16fc0d881c0842b0d041a1821485930c8c2b040f181e202ce1d982c9016603ccac4834c8593031c05440f18746129c23e95e9070611e419f80f1094103be024854329ea224441380ef005908b61168d4085830124079411f823e16fa15bc40706024562148c0f309be0e2c8014281a04a4054183903684ab0ca417442259e1a0c248a5422388ce147a109c35b272107de15b854083d33a841808efe83ab3c842038eee83a73ba42038f1a83a3101c75041bd8d3a10d20dacea306023a820c2c145007e385209bc021194e1d3c3a6904282430d5c1fb40b981665a6c09d845f059a06f43eb84e880a3006c05c969b00a206f41a9812102fe4e32028c01b06920144010810f0e7a13e2090c45f0412) (ReplayFast.packedGroup 6 0x33ec0e382030f1d015e00d865904b2043c26f84db0b9a195c329805580d604ec97c9281091500ee9a1878f04060d6c9184039875a0efc9a19230806b1b043c740318062196432b821b268608043fd86f50aaa407464f8fe28063188c0ff801b0cb2096420686570ca60b3480d902b2db23f8200dc01b0ca600d41268ff680371954329803520b200e410d86410caa194c32c8257003600d4a2380bd049a00ec02a80570062016c1f4882123fa345c339806280b7086c32a86530cb2095c126801b007200ec01a9447017a0154281805b1f9a06647ca405b8072140c10d86410caa194c32c8257003600d4a2380bd049a00ec02a8057010a016c84681991f4502163f691fd046e018e82d8d012089016e01886411185015e75f8e991e4a3c4401e8d0120b608dc3fd92650aaa230c1f440558c82004c75f8ed11e4a00f427e83e9104247f41004035807600e412682570cb2086c01a8e9b1d3a327c8ff8200806b015401a865900ae03647f440578076045c02b821b005d015601c801b0c4a015400986f525de411a02ac03904ae196432a864104363a6c7538eaf09fa00f464f87f5105205d201dc039003650ec01d80131eca006c02d943b049a3d6c37a805480b750ec3298f6880ab006c01d80392876196468080d721c63df47c88279040900ee01c801b2876093412b86590ca61954311864104363a0473f8e831d0a00f464f87ed0fea47f4414927d017a01541f48319111213f473d80d7012500e600d86570ca6189480d86f525de4072017c02f1be632aa00dc0390cae006c12b8edf0ca6196401d9107043641dc0178cab0fda47f44dc9343221100e6329865704ae006c01c8ee70dea4d0c774403986fe016c32b803500361edc01a86530caa02140318049072a0e6c01c80f2810b1e3402dc01b04ae195c777910f0ca6195c00d91370036196432b907f0ca6195c00d803b043600bc65587ed23fa34344dc829521c644e201dc24d2146093437a93432149006e126865300760c2400d90ad0dea4d0c857401ba68600ec02d81490062086c0c187b906a6006c0424183829200ec18486590ca6195410d85550306459484286c503323ea20c1cc9f0dea421a0a4c03b0612004c12682570cb2194c10d82472152420464f87ed23fa26e49a191508077095c32c86530caa190410d81491d723bec77b803d193e1fd4414803b1de613f40bac0bd07d100ee0cc803a829300ec1268257060205d40a481991d9905d63f6803b04ae1964329821b02ea327c0cc8f1082eb095c75f86f526863b020a4c21b00d20c0401d91fd1a1a222414a809384ae438c0cc8f128077093412b86590ca6195410d81490076024c0f28efb1daa3c9465592eb0fda47f46868889052a438c79441499d163a247438e8f00d200f465587ed23fa3434444829521c63a42049c1490a0600d412b86590ca63ae477b82f104f2024c0f341498a0600ec12682570cb2190410d80bd07d2208441591fd0f521b1475a80691a1a222414a90e31d8102f601a80938896052426d405980d2101201ac24d04ae008c32c86570ca6086c7ed832300b2072c65587ed23fa02f410d86570046095c12686591fb6024c0cc80590caa007c1918653039632ac3f691fd02ea1fd441483091f4e140c18c81d7017200d20bacee1214244044dc8d0d0306445a02cc093033219640118fdb04ae195c32a938500b23b8488c8fa51f8a01444c3405981260fec0cc856d0cb2008c7ed86530caa188c10d805923120b240ba8faa80b3008c1268093270a076c02c865904ae195c1918fdb043632ac3fa840f00a2021201ac149006a03ca02cc05b00b23f020edc0930332196401182571fb6195410d8f091d1a05d474b40938cb2008c12b865706463f6c12686530caa190410d81db0456024c11a8f051e0232ac27e87f510520fa40a4803501e61bd478394811cf908d611581db002642c48ba8cab0fda47f44dc9177290208047c3422b83b6445477090a119561fb43fa91fd081e26e488b9481291a3e0a0edc1db22223b841bf910083b7076c0098309227d076e77883011e01075e32c80231fb6086c12b86570646194c0e58cab0fea20a4320803507d1072e23e9114836f117c88b40bd9dc23bc476580bd1a1a060e14a90e282eb140c24140d98c1e05d206bd43b049a4d0c15340638092018c27040bb8ab2536a049cf09002645e203cc09314b100d60a4844b049a095c01186590ca6086c26d8fdb017609cc4fd897704161fb48fe803500f24d0c05e40798c4a188cb4b927d0bde005c22485490c2500d60118257049a052405d86c10b96112c0a484db0caa195c12b862312e2035493e801f043619640118fdb04e6082c3f691fd049a194c05e90e300f20e5c1098a59006a024a05ec0bd1de23b2ca028f06817b0c2422f89b9214d02ee32c844b09b602ec32b86530caa188c05e80d719da080c1ad835f06ae0a9454840d788b6112c26d8cf501ae036422240d7862249f406b8110817b3c1423e9697062249f431d8f8901ae045c05e8a3682930d0c05d83c304ae008c32c86570ca6195410d81831fb6072c0248149036e175c29481d708fa08ac35c851683af01249c2878d08b106de8c4801f0dea227c8c641498caa194c32b802304ae060c32c8fdb039605240eb8049066e11f400f845708b61ae428b82ef036e))) (q (ReplayFast.packedGroup 6 0x320c29280e90d320d5c34d8175015a073a0b5c0e503460b3a0b0c04901c9056e0bf8583126e0692057d4b7015e0d140b586d8815f02bc2c29378815f16140bf8432811702a4a7b817f05be16142f78345126e158c2d485ab0152558c6ac815b015e159c39f808b02c2027426d818328ba1e3a0c1c5fd02e5058616e96ab19de1e3c0b982b904d502be1a282dd264233341958027291e0464057415982fe16142f78345126e158c2d685a90ace10cc0ad808b05be0c0c9b681ab068a1bac0ac8327064a01bc2f188f9077e2a420acd24f19de0d9c3c786b105b505461c78d891132220441e8891104e1ae42e3843f096e1b742f4950b0e0a0c1c25240eb82c229540c181b51412058452a80eb067e287c16c82bf148903ae0da8a0902c229542f6838107420edc46280f3038605644a2822d0e720a7440b91e323b60f3453e85c307b211840a880a10f9603ac5224161836e298c0b088cf14f9058607981b5141206dc0b08a62836f06d450480f3036e0a746969559150106de07981b7033229f20dbc0f32ab22a041c48349299e225c426889123b60eac27b82e5036a282427d829d0b0a05fc6ac81a519aa010439c83e6830751745314175ac2e006c12d416b8b9e53da0b0c289242500260048175147900260b0829d030656444ff800901e628dcac889ff075217b42e0816b1122476c3c28739075616140bf83491aca221a0b5d24102d5060e0b0829d030656444ff41998b0217bc0bf83492d5e4d1ca5781a48307100c079416182c228bc0c1816ba8ba28b20b0c161036a27fa0b0d53711521fa445187db036e28f40b083a30e7a17940cc88b50b9206ec0b58d28836f066451685e52a6e228c0da89ff10e628dc27282430b8633fc3d1849b146906d6a7280f283330e140c1c0f302ea28f469694e513fd05d6aac80f2829316142194117a1ee433418390d8816709d4059406b86ba1dda031c06b224e018c78b4107817203ca030c05d0c1e018206bd13108ca3c8205ec47b0395024e2e693b4811f024c34e406980d2023c33b809380361a52047c69d00d34ef480d904f060e40aa021c40d0c464f1c0958043292207ec12882df0b0a0e34247406180c201a48ac82ff22f901a61e28307228501868949107066a445202ec05d056e0d341ba910680bb44848ca8307229d00be89c916d06123caa011d01b060240aa00dc0230cae194c017801b049e4d2c0e593430dea00f202bc351202900f60db8f0680371964011802f1fb6006c32b86530caa188c10d805721be44548c490b3007a51043f691fd00ba10341888f8906ae018202ec01b004600bc329805721be19548c486591fb6086c32b9115007a51043f691fd2166450c0348d0d11120172030c0611e0e43840478013231e34048bb40858dea451202bc21b0c82195432986570046006c01786591fb609e402b87ed23fa188c12c840d06ae279c37a91451a1a42d202bc05703c25ae4863405d852a438c8c3405b844a447202bc03d0416078ca208279231100d637a916d2182426c89c89671f2500be017803500ad00ee37a91a922da0c0489c4035a68600c637a9060805f00c402e80f309b600bc127801b0cb2195c32986550c1e024c02d803b0caa194c32b8659003600c4017824f00ba136c079860f012600d402dc0f3007202149a1805b0c3603cc51a8a2b13fe063c7c584f907c218ec51b409380620174079860f09b6015c017824f0036195c329865504e61aec04980bd042200e404293431f16293a05ec273049e00ee01d80f2812703cc1f0839f09f218ec546878b007700ec548405d813a00ba02bc623005e103401886530caa015402b91651a120c048d0860f2381015e3298657003600c4017824f0c46103402a8057013a0f1c307803926860aac8cf9163060244ca02bc6550ca600c4017824f00aa015c3bc86c10076027454840578ca6195c00d8031005e188c206805500ae434c865830121d2183c87c40578ca600bc127878f00ae42fc14a829921c646fa02bc6530cae1964017824f0c46103410d90bf226e459c84c80931a19015604e80f2805f195c32980d726960fac018805701e6194c32c84d92d52035c9a586570caa086c02a80bd22163bac83e805d005d02f602486590cae02f428382790f1a41fa05ec01b0cb2195435d871b0e3213447d8853a80ab00c402b80f30ca6196426c96a90896012406b934b0036195c32a86410436041c08b8055029202f475d414984f217fc0a4411781ae036408b4149a4ae327a08bd34b0291015e02b860f01ae4d2c32b811702930f2c75941178ada1f0a02bc0d72696195c02b40bd86124202042c039017900c632b8031022e052408784df1ffa4d2c03580848293045c018824f1ff9045e018810f09be195c311860f022e093c2068ff31fde0c047f641178c1e045c7f98e9d00263fb208bc60f2696015a083c0130ada015418084fd1d725a9c76c405780ae3a9c3e18309204d015e0da801306fe404a02ac05700a9035e00d8623124902f62e681070156028c2454093807a32ba042ceb307961f0a035c1e906fe004c887405780ae3bac1808efa80c70c248ab405786fe004c8854055a24a454c1848f14806307fc00d86590cae194c018805703fe09647b8810f09be136c2e6805480af188c00d865904b2103408784df0cae183c02b842e80b7) (q (ReplayFast.packedGroup 6 0x3ca01fc02b007e0cdc05c80f3004a02cc27482a31172135201fc06700da1aec01f905c80db02cc05c82c10d6602bc26084c900da5adc8fa40af8ca602e416080af2c3603e436840afa5ba474a015c0b901e6035405782590056039407d8287050a07ac0968a2505c20f5a07dc0b905824e84a2980f98d561202072c3bb01aa24fc05c82c10f2603cc057825901ca0a1c0f58135025a5764a1d85dd005d03961dd80cc815f035435980670d1602cc05c80f301ca24ec09a812d096203e40579239099a15140fc40f981be02cc26480b90582130435984c5255222448f182f481cb035403383bb039e02cc26484c5074202e416084c10d6603cc6c78e310fca02c409680df1b3e1282057c0af01ab0dac1dd80b901e6139c32c86950cee00c6018905c817f02e41608216815f02e4160944880cf02e4160878d00cd02b633d8c3a815302e416080f301a202a41a582d1098102a605c80f301520b040688517070202cc23884a723f60cec46f80be815302e416080f301a202a41658636815302e416080f301a204bc1a180b301720b0423884a701e603e48f082d114bd022e9af8089808a18f2026c25904c20134ab3405f8cba0fe2024c305036101061a4878e802f005c024803f83860eec057401780920c1402f803f02fe17bc2c2860d002e05a449b8d5929f632fc020808b01c9021e17b814a802f012402f860d0b0a0c1401f817f034a05540cf83450d3a005cb10808724fa1d0466c40878b0a067c2f78cbf01d216a4450846a802f16140bf804900be06941a480a9068a02b419b819f02aa17bca72803f09d60224b5786f30c761ce43a095d924fa005c233878f08ea0baa00bc017060a03540ac80870452045a054c0490b0a17bc0bf9527015202240d196ae815316142f7952702fe03ec0cf879f015103ee024805f0c1a16142f78305007e05fc0b4808b012e24dc6ac8cbf01cb16a423540a982fe041c2c280490bde549c01f81a5033e03a41a28349015a588493e87410f1e353c101801d112501260bf80e5020e01242f78585296e549ca7b81f308660cb43cf80a90e8258840db404982fe041c07d8048820f066434e404982da03940248305007e1a8c8dd80e7059e175a07dc05f01ca1364a628305007e05fc275858302d65ab41f685d1101611cc41996a90381039607294b7020d039602f817f01ca137c2c294f703e60cb40d2827701521d04b10927c81cb017c0bf814909bd02b61908e5480ef0bf4009913080d7075478b405f80d65424056806b007e05fc0728153020e04d409980a300ee160c02f82e302aa03ec2df4077826a04cc05180b302b6016c61d80770562083a0add37b00964d7c1fb83570d35054e035816081cb01ac0b08169015a01ac072884102be09b404e81772155039603580e500d602b40a98305013a0b3a0a9c169082a056c0e640ada98a01ae0bf80ad0b0a070c0a980af0756071c048809d004a01aca9741c7815a161408341c3869206d6273841482a702b42c28153015f139c0574153836a02b42c1817f0386072c0e381528397070c056969b036a160c0bf81cb038f4d2c0a1934d07ed070e056969b036a160c0bf81c3038e072e677825f066233a42a98142838f4d2c0a1854d04c5070e05681b502a64d2c0a1865d06ae17da0a9c5850166160c2b6817f19de0cc439c855302860f742a6821f097e13242678cd50e3a228c42581530a1106d634e817f03330d2c00d807505ce1a520c2d363033902b60bf80ad0ace061403a80fe830b05fc20f8185013a03cc0b480ad02fe159c01f807507a609f20c2c17f015a159c0c2819902d2041c0488025279e4e320ccc795030b05fc20f40ad82fe02b449b816986960512056c17f269602b41988349051e1e520acc79f07ea0c3428f4117885a27f2056c74124fa02b4188833c815b05fcab1932d033e02a4b1040758d3a006c3da403f822e00fcaac819900e900fe056803f0f1d01d608b8585060a05fc0ac86d8807f01d408b85850bde02b40bf85cf0ee61dd430984db036a070c0c28169007e563c2068cbe830b0114334403f89e601d408b858502d238e401f81631ab20d2c0c241c3822e16140bf819f02aa346434e93e52c42563c0dbd27d01d106d608b80ad00ea16142f785cf0c26136c3b9817f09d60224a7d87210e4a1d043dd94af269609240d284430d3e0c7410e86ea80eb045c2c285ef015a05fca938075011253ec0d1c1990e821eeca578183a4fa04b40bac78f003a59da03ac117015a05a436c878b022e16142f79527000e05a436c85cf015a1dd40bf880b003a54fcac7920328b20c1403a86e502ea03a49a58311054e118c7fa8b2505962c420bac17f1016025c06481631ab105a608b8585060a05fc0accd1902b23d1a08bc0ad020e012408b86d928ba1e4208bc04902fe160c3c8945d004a0d249c681a5096a178a057c169052102b605780e5015a0d2c1a480c9068a02bc02486d92b7e12d42c18245233a3c8435181c106fe099c8b0875724f902b605780ad01ca0124a6286d9060a0b7416781ef013a24b42ee86eb019a00bc1cb838680b70f8c02d40ad815e02b49a5810702fe160ca7d85a50ace1cfca62816b00924c64a92811701d2056e04e8176815b160c27580af02fe0cc45d8873f0e82056ca7d85970b4a05840728e9502d64c64a92872f03b2) (ReplayFast.packedGroup 6 0x7407f86b300a603340d3805d29a2001c0b9405d81d24a1c00b831f047a0772029c0e50ec61e7c9f28957009e144c0fe836101ce05642d980ab014e04b2021c00b01d24a1c02181a7034a34fc9f294a1083a014c39d825510f5014e005805d0349010e00580e9250e03fc021826900a6039c0328447083a22841f7804b276e0c7c367812d12161aac1ad82a5018e34ea032c269025e14b494386b3051a21c4062830d00ca0334289851f05260d8412040658d660176132828c80a7010c029800b01d209a40e085a1025e111c20e815d0096528c0f8949e80a7002c074804304d207042d0928701fe1acc146812710e2012c062866103d6055c0c5807f06420f3a021c00b01d24a1c36a841d0e7608cc00b8043069e1e3a021c00b0daa107411e834900c9005606782028017002c0218155021a078408c8053001602740a2805d002a078408686db0126079436d817108a107961d292f08127043436d809d028a017400a8093075e4fe2049c00b013a051402e80910086055493f81e1021a1b6c0f28201019e07ec049893b0bed07ee048804302aa49fc00581e100ba043436d805303ca080404e81fb2aa21c4a0f2d37b0bed014e0f0809d028a017400580910086055493f85970b4208f407b8053062a0ffcb2441e180ba025c04881e11ef635b49af40cf83ca0c4c06741e5a18e0c0486740d181a207920fdc39f168d078600580910086055493f81e103cb405c81382ff2069078602181550016024493f80d0821b0f5400580910086055493f810d013a051402e8015001603ec048804302aa49fc04b86eb06ae4cf41d88d65100a0fd40fc40f783f203ea02ec00b0262017407b80910086055493f86eb07aa043408cc8ad073e05b437d9172821b043408c917706ea451208cc2f9066a4542086d19722b60c4c8bf405d8086024408f800b0262043404b811903c2009402e4171855a0bb411890928233010c2d08097012204640abc2e303d504660488043023e002c098810d013a051404b811928fe25640ab8161003a0e64a3041198016010c0aa809d028a08f4012830b023200749fc869d05da0cba08cc00b02c1017617181e502c1002e04e869d013a051402180e7078e04ac04b811901fa055408f85a30b42002c05f927500ba07ecb55820b2922572424781712c91082e34c80f5003a242c1cb868883f703f41d882a924da1b4a02ec65b016a0f3a005c09d028a010c07383c70256025c08c80fd0122055493f85a30b2e168402e83f500a607ec1ab823d08aa4a6c005905106ea05e202ec05d0dfe45848ce8301226103d607a8b15056a2c92102c0bf1875080e86890db05fe4322100c2012222440c19a911e8403080489f830722e5080617f83c52299024e118823f08450016049800483ff0bac00241fd8ef20012030c061000907ee1a0800483f311e400241f7841a00120a3c147000907ceb6f800483df10cc00241eb884e00120f4c41b00090386070800483cf107c00241e5883200120f1d50f0009078613f800483b70e3400241d986f600120ebc72d00090756147800483a7199c00241cf8dd200120e6c64d0009072e3bd8004838f1edc00241c3840600120e0d4bb000906f63088004836f5b0400241b5ada200120d1d5570009066667d8004830f4e540024177aac600120b5d4b700090586991800482bf5394002415ba65a00120aac5ef0009054e302800482a3180c002414b8b0200120a4c587000905062c28004825f172c002411f8be2001208bc78b000903f626b800481f7186400240f98c2a0012079c613000903c6306800481df182c00240eb8c120012073c607000903962e7800481ab173400240cf82824312021c0052a4e02740a280970086035480080cf2009035600280432a4e027406a902701ca1dec81a828105fe405a072c1bd12323dec82286ff2085035600280432a4e027406a80e5037a24647bd902b0dfe40a2072c0050256025c04e814506ea06f447089191ef64a1c1fa85cb1fbe24ac146866100a608c4682905281ab00143bd828101a3034481283012029034618981412025010e9ce80052a4e025c04e809100861dec30982810419010e002811902564ef49a5840d17e602fc021846312560a340fe40cf86ea0c047ff8f77200d03360d0819f013a051205fc893003a246a05cc6a9050502ce345929b07060bf437881d2815f00142e686770c0102a605480af1e160f1478f40af88260f248c140a9a25e3bb417d911a80fb0cd41ce8f0a80e300142d283770b5e16ac2ce820705d61852036c3d3077203aa033c681007f49f4016c0710495001614b800500ce02e4079827301520b0401680f102a207dc067806c805b02e407980a9005a00fc036c271023d019e05980b9058203cc00b823d0aae15cc28d83a9067100160e08005017203cc07380cc807f02e407980b1019e00fa002c00500ab19f4047403f862e1502002c69d000a02e402a402b87564762002c69d000a0d1c0154005807e033401f80b9058203f4015803f066e019c059806d0d664aa444891db000a124c8fb8556800b02cc002807c80db06d405c80f300da5aa4129869080db01b482e82bf017d01b605980b901e6124c2ab80ef0a8100fe0158067017203cc160806d0d3a094c01f96a9030d00fe05c80f3058200fc31b80af05960342057c0b9004a)))) (q (q (ReplayFast.packedGroup 6 0xfc01480d90081000e00e8001025a008c07e8d3f07ea003c006800310c623c4ab9862d00620364047804180ca02f40654031ace2480c0144003800203f41fa800d000634fc01180130f8e00c40d383df000e008a018c12f02a21434072401d8046019c00e869d000d00769a18067000204b407e80410542097494380310cbe0072020c067000204b407e90e3003a00c494383f5015634ea018c0e900be0364020402381064d0c01180fd017e023c04140238106023401880d901061a2c07e806107e2011c04080230dda1bd4815402380461bd480e8301208d008e0119044808f0dc437a8046807700ec8b391370602468a046c001273a50ec0964083818a02340418067192d031607e806107e210d4046808301fa01841f880d900ca0314020c0411e3244a41849158818b036407e806107e2023448f8068811b020c07e801520ad020e07e806107e2017c00a80bf003a00fc37c80c4803b03f49db801d0119017e02f86ff00d20e0c06c80670105017e37f80cb01b2017c94d40cb8df246fa032c0bd23690186030806520ae1be41ab806100ca02f431191bf0a6a00fc062d139060e45b205ec6ff0dea46da032c623011d01861ab862301fa036400a803f017a023c94d80610dea1bfc0328301225502f694e88e1005102ce05f927480cf000403340ab823e0974b668262814f359c1ba8d5e807f000401f406b8002052c14f80d90105004e0aa812f09d60392000c00102a20384095815500265a5c07380628027000407381510025000600080eb01e20384095806b00c601de33d808e80d703ac078801381c204ac0358077233a104c89340018002044c316801301b2023c070812b00f7415c07b8eb28027044c316812b01c2004c04780e88027076c089862d0c4a03f409580a701c223c4204807b2afe1ed40094047815610c418080c480030004070812b011e19ec16b80d907b5010637f80d68003011c00080e1025602cc07c816f01d24d2c05e801709ea3b24a6d819f034a14546a781c3008102f631384ed09e206fa059c0e102560364059862f030e020a059c14102920364070812b09ea006493f8083a06602f4183839d1ddd011e02380fd019d011e07e80bf01c204ac02384090105011e07e801501f200042d685ab01c204ac0da80828003039400086b301ca043407c836106d206b4070812b024e03f4059801d0346070cb3b80db008e14940d380cb011e1a741a1958e819706bc074934b17e60974adb80f4816706b407e80cb01b61e3c1b0837305160384095802519821bac05992b100021bd472640cb800206a409580fd0196011c314819f02ca29a41bc410d81ca03646be40f78826408a072c1ff0b66081c07c40e181fa21c4a32928700964dec312812f022603940a8850d01c2081c2d940e186c20dcc070895c81cb03f4072812b021a04ac02580fd28aa039422388711d5203dc37a8357232d03de1bf902881cb21c431281130c464dec943946524fa1f1c0aa816b09d607fc1b0837301c30a2cb3b400781fa052400340bd9e420c2489840b9837a0af407d9041038a40cc28c836d066a4194759905700ea57346bb8020805b123401e86f501790056016801501b202e407280bf019e1fdc10a40b9802a0364016806d029206446d982d3202a4e141a84043808602e41e282ff22b902e68858335225902a615e814281330af410a4043a30210948a3402d808601b4016801501b2026446382150ca61ed4047867d2b9a0cc204cd02506a23a9480a839d01c240da021c0cf005a005406c80e5042900b600a80d9040a005468080d9005a13e43e393c72d2e1cf4054402d8282005604c8015022e246c04780b9005a1034091402d89b602e400a81171236023c36a8c3b081a010c01640b9802a045c48d808f0daa026407b89830059005604c8015011e02e433d80d0802b046404c84db01ee00540a74119813202fc0678119081a07e208cc0cf017e026407483110305026694394a1275219749bd88c70232067c0ab8137028a00b4067831f0131055e08b83bd12161b520a2c4db026f36cc0978161039e10aa08cd4a1118e069a05cc0cf09b5010e188934b1a0604b2016c0d901ce1acc34e811909b602fc0038001017249f420481ff00f600b42758043034a0d3c0ba41198d3a036446384db017e103421a401383a2004c17e8413038d004e82180132031043616282fd073a409a072c0892751033e05f808e819b4d741e040c586123c4a055d1510862004c77c409385aa0afc500407f86a60512032c1790df21bd48ac405f880e1be4899405d89862b8a029c0d5035a48ca00ac17701ca035402e817702b60054029814101f6048c0ca818903aa4db40a082f2802b05dc06a80e500ba00540a080fb02b6019403f936d026d0056032807f028206840bb80d502b6017c072805d0126005410087550851024e2af82e880ff05dc06a815b00be05040a2825703ed019603281770282035407286d50cba056c157945f00fe0e4c485407f82aa0732032c14102ee0354072812300bb194c48d869480a7013c9454043828205f4b1080cc800f002c0749287000e0d2c1314029883a4a6c37f86f522b60dfc78d40078086349c021800b01d2007407f8007088e107400788a10096013c32e8d1b025a069c18f86d30d56057c18d82a50051001e00580e90086) (q (ReplayFast.packedGroup 6 0x49cc4574025800200140048197031a04d409981b701464bd49c64005875a068c004800501b25312002c005004a001e1fe83d3000d0016013800906920014ad0955d041206445d84005804e00240a48017000a00ac46586d8805700241828027029200ac1c881ab138d00ae81b80872079009e1d6808f0d3a4d0c33e92312ab9007e9e3843a800f007c00b80070539007e00b801f0539002600b8027001613e4015803902be54bc1c98009056a28040c78a468073057c013807f075a0efc1af800b005648e4004947f002e0f1c27c8117009a084c15280432c320d5c01c80c0809b009c005802b00fe48e4004947f002e0f1c27c811700160824021c2c713fa28a46968a188057005c013800b00fe4f1c02183ad077e0d7c994804d00560824227809e8057005c013800b00fe010c1d6813b00564cf48f4404d811e4d0c33e956080875a6c00b8027278e002c27c815f0dd60424021839f204e3d940fa829b059a2dc2021c39f208d009e0218017069206941e3802701ce03fc20893b10055009e0268349034e517402781a5027a058c289817b004e54bc1b1800300a6136c0e5404d808603a400b93b106924e34208802a8087010c1a480550055010e33c8017069254bc0d381a507260ca49c7945d0099010639e88ac806b1e3c07c401f822e2a2400f945d14ad007e696815f1415001e003801f13da295a00fc15f1a4e282c6968a88800f14bc000801f006a03ec1e394b903360af434e80070285007ea2e8117003e30ac0638ad5249630940a48002803f000400f8199026204cc058800b013a213c0a482bb1a5a31fa00fc0010a5e057c1a480251a76000c15e814900821b6402b801f07aa010a031c00109b5015e38e871b18fd00d600080b8803f007c9af8062803300d400c40298052015a033c1410371012e06e80458096008201bc14100625a5c0804007826a001c0224035806a0db417d9028803340941879036801b006400683f707e6189c233803680cb047c442404b9af23ef2023cfb31f720cd47da402388ce0392002c061008e06440b2814908160c140af817b00ca054c07784f90046349c002804b28c9001603380052c320fca033c11104322a0c09c8a648047018403280ef02a605ec0c9815f060a0524023840b0322153403380050046012e025846d07ee25743138102804713e40af81111446087c1948022800b586497c81052a260012033c06109f20524023840b03220fc405a80238e7a008a032c40b0322004a011c02323063c7c1b6915e80c705b411d4061808e06440a4813500bf012c1fb862725be5194099830500e6257423f8153000f4dec00340478816085201acea9066a3a8a009c047002600d41b68f20808f46148a5839d1e1900d619a8012805b1a7410a402981a60bfc01a400f8002050400780cd0292022c01481250d39003e0a4800f012e00b40a080010131003e00081410152052400080892a26003a022c00101120fda020d52f02920504000828101120fdc05a82c303220ffc09a403f82920004044802daa2600b2014c14100520f1417f902905fe050401483d5006b0f24751400f8e02003a016c035000200b42fb81332902050c000802d0bee0224090402d806a00049a1808f0cf6022c0164035800200d40c085f7008a048201ac1410002024404e869d0bee4f4410a400f801e00d4755836d2071003e007902a8077054c04581350112143423f8f76806f13d407240359d56003c01a902b06fe411201ac0d920b9003e00783dd00ee0e0c01a80d91e4e104c06c91b4806b01dc00784370871003e007816d007e00ec9a58035008242f41138031269642f406a8d6f000646541d3917d08ce00dc82d80471d9213e429c8fd0808f35bc29781550b66156c7e882370ffe4ccc65887471f5e4f948d94041806a003c0b6803f1ade5a5c942800d26be07a4233815a806b05b403b9128801f05b401f8d6f20361f1c0aa803503b2003c006927d11e2188c1f8851d03ad00fe7258df50cae0f9201dc16d1dce3c6432b867b007610041fa403b8cf6195c6598d6f2d2e4a149a58311001a3b4474183f703d2119c2368f051cf20454716937301423c8c10d8d46806f035423380ba806b11bc3cf402fa4fe00bc2044031828205240c3927f005f188c1e8402980020af2011c07d1dfa0bec8a4401da27a45c41848f2c802b046c08e83c906da4432003c623011e001a009d16105f63bfa001c00b0002004c09a8015000603fc9a1937b003a117437d800120690076000801d00460dfc78386f51e09008e0008085228500761d383131df21bd477b4015825e0354a3240138026000400581228027000405680d0800700040798155057900060008003002e0a7a003c3570081000e011800301fa004c7bd80068027000c00980d90015004e009801500760524011401581fa02fc04782208027004c00180fd016601a2009c003025200549a18012802b1acc01184f70002043c02f8f511f1e44c4050827b08b600dc32488030185004e0018129017a023c0ef867d0069000e00080fd025a00740018013002a036401486f5005d00a607e801d000600040968013002a00a404780bf01b20e2a00ac063002a011a014c001025a004c001802901d1004e011800101fa00fc14f89750c5a218c0094029800601ac0114003803a000c31186570cba) (ReplayFast.packedGroup 5 0x594083816d0841001e0b2800703490036001815503d9002e4c080588013005c06e4003800600060a4800b001a0024000813500be0092004c0090016003400780d900210026007800d00160024008c40b0031003e002814101ba1cf403a80208013136c00780110011003e00980050282000406e8011001a002c0a4869d011e01d400d862f0cfa003c39e801c801f054407595cf001d004e008800b02920014009805b00ea022c033401188160032007c01100450036083800b001a0364007803100f5003e00680d90013002c0048eb2801b0054005c1910015002682b839d2065001e0038017278d001e003830500160024002800d01ce03c426d801701ba007c20b80e303f2029c00781690341007e0048017000a0374005807501c5003e23385b304465522006c00b03ce003403a801e801b0014004800b03ce038c06e400b8012057c0038141029203640a980ef060a4f1c00582150d3a023c04d80950c5e4e0c0069281259e4b02006c00902824f1c00380d90016085434e824f00ea4d0c1538005028203744cd846300a20ff4523400b82824f1c004800701b2066c0a48181258e4d0402393c70302001406e800b016a0082005c53f0d690026005809d0d3a00fc0a08001000e0af40fc4007800e002408f89b08013003c0388009000e00a401380d5005a00bc0a4819b02a200ac01b93f700de0dbc006402b805201d401540378cd64fa43888052805f0014014800901ba4f1c82690330a6e3ef2016c029278e0014004804a80574f1c1104027801e002426d400f800a00a400480dd01f6052400788e100da4f1c10a80751335003e07d8149000a00a400480dd000e4f1c00792c7016a0112007c0d5278e074c2429457001e0854057826e801f4f1c0164007800e0026005800f00024102003c00700120014064869d1bcd0026003802902921a7401393b90011009e003869d032e052400280c900520d9416183312d565b4c317862327ae1ccc96381e3004d001e0038029828207ba003c34b0666041c003834b034210d49f282f2800f07cc00340278292001403c80b6800f041c0a48007001302d49638220800f012c002c349078e0d240048149002e0364013854d005e00140c880190e3e023a002c0170012052406c8027005e001427c8029258e02d40034029802e00240a4834901b2009c01781850031009e00480d9002e00949e3800901b200940c88017000a13e410a8075000f001c4cd4025805201dc0804015806e0062002c34900120004182800f000a052400b83c71982009404e80a5026600ec6ab807513b600f40208014804b009400480010d3a01849c6819d000a))) (q (ReplayFast.packedGroup 4 0xd4004800f00221d8c0d4800d0026037c0038009076647ba009c00307fa0e8c1db80150026037421e81e8801f002400680030022003c1658a34801f000c00883b70ffa295c4fa81c901b9002600880090006282c15f8a47059628d416895ff14410026006800f00060044a6e88ab103a229c44086dd07fa00240b687050d6653449098a028013004400183b7031e0022006c0170019003e003800100220edc06a8034801b000c00c829d0bca1b741fe81f50022537445387af094a11042c7801511460edc0af800d08960e041ac801b001e08ba00dc38129ba228c3ed80ed059629a4b3081b302ce00cc1594019800600440af829d14162a0c00c85e70006228c3ed95a30596295c0248a348033000c15f8a46802b07d4a6e86dd114e1ebc09f40118006001400b829d0e7a179453286dd247e063c45288a7140a49743d7806502ca0042009c3fd0d4100461fe81f50472151a007c5e5048500361d4800307462812003c00500060034003815501ba047c2d2800f059627d44ff8a030362024a007c2d5001b000c08f800702aa000406e814d15c6017439e86dd073e051a003c0030022205c007814d075200042ec8d41066e003466a88a90fd2001c0dd401180060554a9580dc801f0b540018155021603741d480010bb2194445487e90376) (q (ReplayFast.packedGroup 2 0x2b8c82181f500ee01d48aa4003800e000a005c0170019000e000800b076a0e7c00b800280171a749a1807500ee023c33e800b073e000c0bf85668017008410d9047204e3fcc36f873d0015001e08580068007000c27c400d80060372004c2d5000f00140048063000e00040e64009800e000400883b701aa) (ReplayFast.packedGroup 0 0x15f000a000439e800a8003005c0028003001a0024000816d073e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38369 : (runProg 6 (evenMask 217) (s38369,get4 s38369 0) p38369).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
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
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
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
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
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
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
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
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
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
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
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
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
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
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h24 h56 h60 h63 h64 h76 h78 h80 h88 h91 h100 h103 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s38369 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3505,(R (R Z7435 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R Z957 u27 27),Z4770,(R Z957 u27 27),(R Z957 u27 27)⟩,⟨Z1788,Z5579,Z1788,Z1788⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6566 u64 64),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z141,Z3829,Z7532,Z141⟩,⟨Z1131,Z4874,Z1131,Z1131⟩,⟨Z1969,(R Z5830 u103 103),Z1969,Z1969⟩,⟨(R u113 Z2613 113),Z6735,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z343,Z4248,Z7733,Z343⟩,⟨Z1349,(R Z5285 u103 103),Z1349,Z1349⟩,⟨Z2152,Z6114,Z2152,Z2152⟩,⟨(R u56 (R u24 Z2856 24) 56),Z6856,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨(R u91 Z550 91),Z4447,Z7805,(R u91 Z550 91)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5435 u103 103),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨Z2269,Z6350,Z2269,Z2269⟩,⟨Z3209,Z7100,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3632,(R (R Z7451 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z992,(R Z4791 u103 103),Z992,Z992⟩,⟨Z1826,Z5620,Z1826,Z1826⟩,⟨(R u49 Z2505 49),(R Z6598 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3881,Z7589,(R u1 Z195 1)⟩,⟨Z1193,(R Z5200 u103 103),Z1193,Z1193⟩,⟨Z1995,Z5994,Z1995,Z1995⟩,⟨Z2681,(R (R Z6783 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨(R u24 Z369 24),Z4295,Z7749,(R u24 Z369 24)⟩,⟨(R u91 Z1395 91),Z5322,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2182,Z6194,Z2182,Z2182⟩,⟨Z2978,(R Z6873 u64 64),Z2978,Z2978⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4528,Z7824,(R (R u76 Z614 76) u80 80)⟩,⟨(R u29 Z1556 29),(R Z5471 u100 100),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2318 109),Z6416,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3321,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3680,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u65 Z63 65)⟩,⟨(R u24 Z1008 24),Z4815,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u45 Z1886 45),(R Z5715 u100 100),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2522,Z6636,Z2522,Z2522⟩⟩,⟨⟨(R u14 Z267 14),(R Z4010 u100 100),(R Z7629 u64 64),(R u14 Z267 14)⟩,⟨(R u56 (R u24 Z1211 24) 56),Z5224,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨Z2039,(R Z6026 u64 64),Z2039,Z2039⟩,⟨Z2768,Z6802,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z441 65),Z4336,Z7770,(R u65 Z441 65)⟩,⟨(R u91 Z1440 91),Z5364,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨Z2210,Z6244,Z2210,Z2210⟩,⟨(R u91 Z3045 91),(R (R Z6943 u16 16) u80 80),(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4567 u100 100),(R Z7847 u64 64),(R Z771 u80 80)⟩,⟨(R Z1654 u88 88),Z5510,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u45 Z2335 45),(R Z6448 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3372,Z7324,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3738,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u1 Z100 1)⟩,⟨(R Z1040 u88 88),(R Z4849 u100 100),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1947,(R (R Z5753 u100 100) u103 103),Z1947,Z1947⟩,⟨(R u113 Z2556 113),Z6690,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z308,Z4200,Z7708,Z308⟩,⟨(R u93 (R u91 Z1292 91) 93),Z5259,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨(R (R Z2082 u100 100) u120 120),Z6070,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u56 Z2797 56),Z6840,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z505,Z4388,(R Z7786 u64 64),Z505⟩,⟨(R u93 Z1487 93),(R Z5395 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2236,(R (R Z6316 u16 16) u80 80),Z2236,Z2236⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7073 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z905,(R Z4631 u103 103),Z905,Z905⟩,⟨Z1725,(R (R Z5543 u100 100) u103 103),Z1725,Z1725⟩,⟨(R u45 Z2386 45),(R Z6532 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3458,(R (R Z7406 u16 16) u80 80),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3555,(R (R Z7439 u16 16) u80 80),(R u1 Z16 1)⟩,⟨(R u91 Z967 91),Z4775,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1812 u100 100) u103 103),Z5601,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2472,Z6574,Z2472,Z2472⟩⟩,⟨⟨Z164,Z3861,Z7536,Z164⟩,⟨(R Z1142 u88 88),(R Z4881 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1974,Z5958,Z1974,Z1974⟩,⟨(R u113 Z2617 113),Z6751,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z350 u103 103),Z4257,Z7737,(R Z350 u103 103)⟩,⟨Z1355,Z5293,Z1355,Z1355⟩,⟨Z2160,Z6134,Z2160,Z2160⟩,⟨(R u49 Z2907 49),Z6860,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u76 Z593 76),Z4452,Z7809,(R u76 Z593 76)⟩,⟨(R u29 Z1507 29),Z5441,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2289 u100 100) u124 124),Z6368,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7147,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨Z35,Z3639,(R (R Z7455 u16 16) u80 80),Z35⟩,⟨(R u24 Z996 24),Z4797,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1830,(R Z5627 u103 103),Z1830,Z1830⟩,⟨(R u113 Z2509 113),Z6606,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3885,Z7598,(R u65 Z232 65)⟩,⟨(R Z1198 u88 88),Z5206,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2000,Z6002,Z2000,Z2000⟩,⟨(R u113 Z2713 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z386,Z4313,Z7754,Z386⟩,⟨(R u91 Z1406 91),Z5331,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨Z2186,Z6202,Z2186,Z2186⟩,⟨Z2991,Z6878,Z2991,Z2991⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4536,(R Z7829 u64 64),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5476,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u109 Z2322 109),Z6424,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3328,Z7260,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3706,(R (R Z7471 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z1019,Z4819,Z1019,Z1019⟩,⟨(R Z1920 u103 103),Z5720,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2528 49),Z6654,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z283,(R Z4019 u103 103),Z7690,Z283⟩,⟨(R u24 Z1215 24),Z5229,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u56 Z2044 56),Z6036,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2778,Z6809,Z2778,Z2778⟩⟩,⟨⟨Z459,Z4350,Z7774,Z459⟩,⟨(R u91 (R u76 Z1445 76) 91),Z5368,(R u91 (R u76 Z1445 76) 91),(R u91 (R u76 Z1445 76) 91)⟩,⟨Z2217,Z6262,Z2217,Z2217⟩,⟨(R u60 Z3056 60),Z7001,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z776,(R Z4583 u100 100),Z776,Z776⟩,⟨(R (R Z1658 u80 80) u88 88),Z5514,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6500,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3385,Z7374,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3758,Z7490,(R u1 Z104 1)⟩,⟨(R u93 Z1076 93),Z4853,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1954,(R (R Z5763 u100 100) u103 103),Z1954,Z1954⟩,⟨(R u49 Z2578 49),(R Z6698 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z315,(R Z4215 u100 100),Z7713,Z315⟩,⟨Z1321,Z5263,Z1321,Z1321⟩,⟨Z2107,Z6082,Z2107,Z2107⟩,⟨(R (R Z2836 u103 103) u120 120),Z6844,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z533 u12 12) u27 27),Z4400,Z7791,(R (R Z533 u12 12) u27 27)⟩,⟨(R u93 Z1491 93),Z5418,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2240,(R (R Z6324 u16 16) u80 80),Z2240,Z2240⟩,⟨Z3158,(R (R Z7077 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨Z920,Z4652,Z920,Z920⟩,⟨Z1737,(R Z5549 u100 100),Z1737,Z1737⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6540,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3465,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u65 Z21 65)⟩,⟨Z972,Z4779,Z972,Z972⟩,⟨(R Z1817 u103 103),(R Z5608 u100 100),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2482,Z6582,Z2482,Z2482⟩⟩,⟨⟨(R u76 Z172 76),Z3873,Z7552,(R u76 Z172 76)⟩,⟨Z1146,Z4892,Z1146,Z1146⟩,⟨Z1982,(R (R Z5972 u16 16) u80 80),Z1982,Z1982⟩,⟨(R u56 Z2647 56),Z6760,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z354,Z4263,Z7741,Z354⟩,⟨Z1359,Z5313,Z1359,Z1359⟩,⟨Z2170,Z6146,Z2170,Z2170⟩,⟨(R u113 Z2933 113),Z6864,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z600 76),(R Z4514 u100 100),(R Z7814 u64 64),(R u76 Z600 76)⟩,⟨(R u93 Z1527 93),Z5457,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2303 45),Z6390,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R Z3313 u124 124) u127 127),Z7168,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3645,(R (R Z7459 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u24 Z1000 24),(R Z4803 u100 100),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1834,Z5638,Z1834,Z1834⟩,⟨(R u113 Z2513 113),Z6614,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z247,Z3983,Z7605,Z247⟩,⟨(R u24 Z1203 24),(R Z5212 u100 100),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2030,Z6010,Z2030,Z2030⟩,⟨Z2731,(R (R Z6791 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4318,(R Z7758 u64 64),(R (R Z403 u80 80) u88 88)⟩,⟨(R u91 Z1410 91),Z5335,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨Z2191,Z6212,Z2191,Z2191⟩,⟨(R Z2995 u124 124),Z6887,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z4556 u100 100),Z7833,(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 (R u91 Z1590 91) 93),(R Z5483 u103 103),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u109 Z2326 109),Z6432,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3337,(R (R Z7293 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3716,(R (R Z7475 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z1029,Z4827,Z1029,Z1029⟩,⟨Z1936,(R Z5727 u103 103),Z1936,Z1936⟩,⟨(R u49 Z2532 49),Z6662,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z292,Z4029,Z7698,Z292⟩,⟨(R u56 (R u24 Z1219 24) 56),(R Z5237 u100 100),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2048,Z6050,Z2048,Z2048⟩,⟨(R Z2782 u120 120),Z6813,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u14 Z477 14),Z4370,Z7778,(R u14 Z477 14)⟩,⟨(R u76 Z1453 76),(R Z5375 u100 100),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨Z2222,Z6284,Z2222,Z2222⟩,⟨(R u60 Z3066 60),(R Z7026 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4599,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5532 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2360 109),Z6510,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3422,Z7383,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3762,(R Z7500 u64 64),(R u65 Z118 65)⟩,⟨Z1091,(R (R Z4860 u100 100) u103 103),Z1091,Z1091⟩,⟨Z1961,(R Z5777 u100 100),Z1961,Z1961⟩,⟨(R u49 Z2589 49),(R Z6710 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z321,(R Z4224 u103 103),Z7719,Z321⟩,⟨Z1327,(R Z5270 u100 100),Z1327,Z1327⟩,⟨(R u109 Z2121 109),Z6090,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u56 Z2841 56),Z6848,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u91 (R u76 Z541 76) 91),Z4414,(R Z7796 u64 64),(R u91 (R u76 Z541 76) 91)⟩,⟨(R u93 Z1495 93),(R Z5423 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u60 Z2245 60),(R (R Z6334 u16 16) u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z3183 u61 61),(R (R (R Z7081 u16 16) u64 64) u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z926,Z4667,Z926,Z926⟩,⟨(R Z1759 u100 100),(R Z5560 u103 103),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u109 Z2412 109),Z6548,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3491,(R (R Z7415 u16 16) u80 80),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3615,(R (R Z7447 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z985,Z4786,Z985,Z985⟩,⟨Z1822,(R Z5615 u100 100),Z1822,Z1822⟩,⟨(R Z2486 u80 80),Z6590,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z179,Z3877,(R Z7560 u64 64),Z179⟩,⟨(R u24 Z1155 24),Z5195,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1989,Z5986,Z1989,Z1989⟩,⟨(R (R Z2677 u100 100) u120 120),Z6774,(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩⟩,⟨⟨Z360,(R Z4274 u100 100),Z7745,Z360⟩,⟨(R u91 Z1391 91),Z5318,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2176,Z6158,Z2176,Z2176⟩,⟨(R u60 Z2958 60),Z6869,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u76 Z607 76),Z4520,Z7820,(R u76 Z607 76)⟩,⟨(R u93 Z1533 93),(R Z5464 u100 100),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2314 109),Z6406,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3317,(R (R Z7192 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3671,(R (R Z7463 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z1004,Z4807,Z1004,Z1004⟩,⟨Z1838,(R (R Z5709 u100 100) u103 103),Z1838,Z1838⟩,⟨(R u113 Z2517 113),Z6622,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u14 Z261 14),Z3992,Z7612,(R u14 Z261 14)⟩,⟨(R u24 Z1207 24),Z5216,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2035,Z6018,Z2035,Z2035⟩,⟨(R u56 Z2748 56),Z6797,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4329 u100 100),(R Z7765 u64 64),(R u1 Z408 1)⟩,⟨Z1424,Z5345,Z1424,Z1424⟩,⟨Z2199,Z6224,Z2199,Z2199⟩,⟨Z2999,(R (R Z6938 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z724,(R (R Z4560 u100 100) u103 103),Z7840,Z724⟩,⟨(R (R Z1629 u16 16) u64 64),Z5492,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2331 45),Z6440,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3352,(R (R Z7301 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3726,(R (R Z7480 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R Z1036 u88 88),Z4831,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1942,Z5736,Z1942,Z1942⟩,⟨(R u113 Z2552 113),(R Z6672 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z297 u78 78),Z4043,(R Z7704 u64 64),(R Z297 u78 78)⟩,⟨Z1254,Z5241,Z1254,Z1254⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),Z6062,(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨(R Z2786 u120 120),Z6830,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u76 Z489 76),Z4380,Z7782,(R u76 Z489 76)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5383,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨Z2229,(R (R Z6306 u16 16) u80 80),Z2229,Z2229⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7068 u16 16) u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4616,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5536,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2382,Z6520,Z2382,Z2382⟩,⟨Z3451,(R (R Z7402 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3774,Z7524,(R u65 Z128 65)⟩,⟨(R u24 Z1108 24),(R Z4866 u100 100),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1965,(R Z5794 u103 103),Z1965,Z1965⟩,⟨(R u113 Z2603 113),Z6726,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z331,Z4232,(R Z7726 u64 64),Z331⟩,⟨Z1337,(R Z5277 u103 103),Z1337,Z1337⟩,⟨Z2145,(R Z6098 u64 64),Z2145,Z2145⟩,⟨(R u56 (R u24 Z2847 24) 56),Z6852,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R u76 Z545 76),(R Z4439 u103 103),Z7800,(R u76 Z545 76)⟩,⟨(R u93 Z1499 93),Z5429,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u60 Z2254 60),(R (R Z6342 u16 16) u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3205,Z7088,Z3205,Z3205⟩⟩,⟨⟨Z932,Z4703,Z932,Z932⟩,⟨Z1763,Z5567,Z1763,Z1763⟩,⟨(R Z2457 u16 16),Z6558,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3498,(R (R Z7419 u16 16) u80 80),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3506,(R (R Z7436 u16 16) u80 80),(R u1 Z8 1)⟩,⟨Z959,Z4771,Z959,Z959⟩,⟨Z1789,(R Z5598 u100 100),Z1789,Z1789⟩,⟨Z2466,(R Z6568 u64 64),Z2466,Z2466⟩⟩,⟨⟨Z160,Z3830,Z7533,Z160⟩,⟨Z1138,(R Z4876 u103 103),Z1138,Z1138⟩,⟨Z1971,Z5845,Z1971,Z1971⟩,⟨(R u113 Z2614 113),Z6743,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z347,Z4253,Z7734,Z347⟩,⟨Z1352,(R Z5286 u103 103),Z1352,Z1352⟩,⟨Z2156,Z6118,Z2156,Z2156⟩,⟨(R u56 (R u24 Z2859 24) 56),Z6857,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨Z551,Z4448,Z7806,Z551⟩,⟨(R u29 Z1504 29),Z5436,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u76 Z2272 76),Z6358,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7129,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3633,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u65 Z30 65)⟩,⟨Z993,Z4792,Z993,Z993⟩,⟨Z1827,Z5623,Z1827,Z1827⟩,⟨(R u113 Z2506 113),(R Z6600 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3882,Z7592,(R u65 Z221 65)⟩,⟨(R Z1195 u88 88),Z5201,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1996,Z5996,Z1996,Z1996⟩,⟨(R u49 Z2682 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u24 Z372 24),Z4296,Z7750,(R u24 Z372 24)⟩,⟨(R u91 Z1396 91),Z5325,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨Z2183,Z6196,Z2183,Z2183⟩,⟨Z2979,Z6874,Z2979,Z2979⟩⟩,⟨⟨(R u76 Z615 76),Z4532,(R Z7826 u64 64),(R u76 Z615 76)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5473 u103 103),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2319 109),Z6418,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3323,Z7210,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3682,(R (R Z7468 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z1009,(R Z4816 u100 100),Z1009,Z1009⟩,⟨(R u109 Z1905 109),(R Z5717 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2524 49),Z6640,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z270,(R Z4012 u100 100),(R Z7631 u64 64),Z270⟩,⟨(R u24 Z1212 24),(R Z5225 u100 100),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u56 Z2040 56),(R Z6028 u64 64),(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨Z2769,Z6803,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z446 65),(R Z4339 u103 103),Z7771,(R u65 Z446 65)⟩,⟨(R u91 Z1441 91),(R Z5365 u103 103),(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨Z2212,Z6254,Z2212,Z2212⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z6944 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4568 u100 100),(R Z7851 u64 64),(R Z772 u80 80)⟩,⟨(R Z1655 u80 80),(R Z5511 u100 100),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6494,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3373,Z7344,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3739,(R (R Z7486 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R Z1041 u88 88),Z4850,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1948,(R Z5756 u100 100),Z1948,Z1948⟩,⟨(R u113 Z2557 113),Z6692,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z309,Z4204,Z7709,Z309⟩,⟨(R u93 (R u91 Z1293 91) 93),(R Z5260 u103 103),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2083,Z6074,Z2083,Z2083⟩,⟨(R u63 Z2807 63),Z6841,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4390 u103 103),Z7787,(R Z510 u78 78)⟩,⟨(R u93 Z1488 93),Z5398,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2237,(R (R Z6318 u16 16) u80 80),Z2237,Z2237⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7074 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z906,(R Z4632 u103 103),Z906,Z906⟩,⟨Z1734,(R Z5544 u100 100),Z1734,Z1734⟩,⟨(R u45 Z2393 45),Z6534,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3460,(R (R Z7407 u16 16) u80 80),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3566,(R (R Z7440 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z968,(R Z4776 u103 103),Z968,Z968⟩,⟨(R (R Z1813 u100 100) u103 103),Z5602,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2473,Z6576,Z2473,Z2473⟩⟩,⟨⟨(R Z165 u12 12),Z3864,Z7546,(R Z165 u12 12)⟩,⟨(R Z1143 u88 88),Z4884,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1975,Z5960,Z1975,Z1975⟩,⟨Z2628,Z6755,Z2628,Z2628⟩⟩,⟨⟨(R Z351 u103 103),Z4258,Z7738,(R Z351 u103 103)⟩,⟨Z1356,Z5296,Z1356,Z1356⟩,⟨Z2162,Z6136,Z2162,Z2162⟩,⟨(R u113 Z2921 113),Z6861,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z594 76),Z4462,(R Z7811 u64 64),(R u76 Z594 76)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5454 u100 100),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2297 45),Z6378,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3306,Z7154,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3641,(R (R Z7456 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z997,Z4799,Z997,Z997⟩,⟨Z1831,(R Z5630 u103 103),Z1831,Z1831⟩,⟨(R u113 Z2510 113),Z6608,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3886,Z7599,(R u65 Z233 65)⟩,⟨(R Z1199 u88 88),Z5208,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2001,Z6004,Z2001,Z2001⟩,⟨(R u113 Z2714 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z392,Z4314,Z7755,Z392⟩,⟨(R u91 Z1407 91),(R Z5332 u103 103),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨Z2187,Z6204,Z2187,Z2187⟩,⟨Z2992,(R Z6880 u64 64),Z2992,Z2992⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4545,Z7830,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 (R u91 Z1580 91) 93),Z5479,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u109 Z2323 109),Z6426,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3331,Z7267,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3708,(R (R Z7472 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z1023,Z4820,Z1023,Z1023⟩,⟨Z1924,Z5723,Z1924,Z1924⟩,⟨(R u49 Z2529 49),Z6656,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z285,(R Z4020 u103 103),Z7692,Z285⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5230,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2045,Z6038,Z2045,Z2045⟩,⟨Z2779,Z6810,Z2779,Z2779⟩⟩,⟨⟨(R u14 Z465 14),Z4352,(R Z7775 u64 64),(R u14 Z465 14)⟩,⟨(R u91 (R u76 Z1447 76) 91),Z5371,(R u91 (R u76 Z1447 76) 91),(R u91 (R u76 Z1447 76) 91)⟩,⟨Z2219,Z6264,Z2219,Z2219⟩,⟨(R u60 Z3060 60),Z7011,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4584 u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1659,Z5515,Z1659,Z1659⟩,⟨(R u109 Z2356 109),Z6502,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3386,(R Z7376 u64 64),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3759,Z7494,(R u65 Z115 65)⟩,⟨(R u93 Z1077 93),Z4854,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1956,(R (R Z5766 u100 100) u103 103),Z1956,Z1956⟩,⟨(R u49 Z2579 49),(R Z6700 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z317,(R Z4216 u100 100),Z7715,Z317⟩,⟨Z1322,Z5266,Z1322,Z1322⟩,⟨(R u109 Z2110 109),Z6084,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6845,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R (R Z536 u12 12) u27 27),Z4401,Z7792,(R (R Z536 u12 12) u27 27)⟩,⟨(R u93 Z1492 93),Z5420,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2241,(R (R Z6326 u16 16) u80 80),Z2241,Z2241⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7078 u16 16) u80 80),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z921,Z4655,Z921,Z921⟩,⟨Z1755,Z5552,Z1755,Z1755⟩,⟨(R u45 Z2397 45),Z6542,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3467,(R (R Z7412 u16 16) u80 80),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,(R (R Z7444 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R u91 Z979 91),Z4782,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1819,(R (R Z5609 u100 100) u103 103),Z1819,Z1819⟩,⟨(R Z2483 u80 80),Z6584,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z173,Z3874,Z7553,Z173⟩,⟨(R Z1147 u88 88),Z4896,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1983,Z5974,Z1983,Z1983⟩,⟨(R u60 Z2648 60),Z6766,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u24 Z356 24),Z4264,Z7742,(R u24 Z356 24)⟩,⟨(R u91 Z1388 91),Z5314,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2171,Z6148,Z2171,Z2171⟩,⟨Z2942,Z6865,Z2942,Z2942⟩⟩,⟨⟨(R u76 Z601 76),(R Z4515 u100 100),(R Z7816 u64 64),(R u76 Z601 76)⟩,⟨(R u93 Z1528 93),Z5458,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2306 45),Z6394,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3314 u120 120) u127 127),(R Z7169 u64 64),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3649,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u1 Z40 1)⟩,⟨(R u24 Z1001 24),Z4804,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1835,Z5641,Z1835,Z1835⟩,⟨(R u113 Z2514 113),Z6616,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u14 Z249 14),Z3986,Z7607,(R u14 Z249 14)⟩,⟨(R u24 Z1204 24),Z5213,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2031,Z6012,Z2031,Z2031⟩,⟨Z2734,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4320,Z7759,(R (R Z404 u80 80) u88 88)⟩,⟨(R u91 Z1411 91),Z5338,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨Z2193,Z6216,Z2193,Z2193⟩,⟨(R Z2996 u124 124),Z6894,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z4557 u100 100) u103 103),Z7834,(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 (R u91 Z1591 91) 93),(R Z5486 u103 103),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u109 Z2328 109),Z6434,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3339,(R (R Z7298 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z87,Z3718,(R (R Z7476 u16 16) u80 80),Z87⟩,⟨Z1030,(R Z4828 u100 100),Z1030,Z1030⟩,⟨Z1937,(R Z5730 u103 103),Z1937,Z1937⟩,⟨(R u113 Z2549 113),Z6664,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z294 u78 78),Z4031,Z7700,(R Z294 u78 78)⟩,⟨(R u56 (R u24 Z1220 24) 56),Z5238,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨(R u56 Z2049 56),Z6052,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R Z2783 u120 120),Z6814,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u14 Z478 14),Z4372,Z7779,(R u14 Z478 14)⟩,⟨(R u76 Z1456 76),(R Z5376 u100 100),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨Z2223,(R (R Z6294 u16 16) u80 80),Z2223,Z2223⟩,⟨(R u60 Z3067 60),(R Z7030 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4602,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5533,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2361 109),Z6512,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3424,(R (R Z7398 u16 16) u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3763,Z7516,(R u65 Z125 65)⟩,⟨Z1095,(R Z4861 u100 100),Z1095,Z1095⟩,⟨Z1962,(R Z5781 u100 100),Z1962,Z1962⟩,⟨(R u49 Z2590 49),(R Z6712 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z323,Z4227,Z7720,Z323⟩,⟨Z1329,(R Z5271 u100 100),Z1329,Z1329⟩,⟨(R u109 Z2122 109),Z6092,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u56 Z2843 56),Z6849,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u76 Z542 76),(R Z4431 u100 100),Z7797,(R u76 Z542 76)⟩,⟨(R u93 Z1496 93),Z5424,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2247,(R (R Z6336 u16 16) u80 80),Z2247,Z2247⟩,⟨Z3195,Z7082,Z3195,Z3195⟩⟩,⟨⟨Z927,Z4675,Z927,Z927⟩,⟨(R Z1760 u100 100),(R Z5561 u103 103),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u109 Z2421 109),Z6550,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3493,(R (R Z7416 u16 16) u80 80),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3618,(R (R Z7448 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z989,Z4788,Z989,Z989⟩,⟨Z1823,(R Z5617 u103 103),Z1823,Z1823⟩,⟨(R Z2487 u80 80),Z6592,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R u76 Z181 76),Z3878,(R Z7563 u64 64),(R u76 Z181 76)⟩,⟨(R u24 Z1158 24),Z5197,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1990,Z5988,Z1990,Z1990⟩,⟨(R (R Z2678 u100 100) u124 124),(R (R Z6779 u16 16) u80 80),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨(R u24 Z363 24),(R Z4276 u100 100),Z7746,(R u24 Z363 24)⟩,⟨(R u91 Z1392 91),(R Z5319 u103 103),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2177,Z6162,Z2177,Z2177⟩,⟨(R u60 Z2959 60),Z6870,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u76 Z611 76),(R Z4521 u103 103),Z7821,(R u76 Z611 76)⟩,⟨(R u93 Z1535 93),(R (R Z5465 u100 100) u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2315 109),Z6410,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3318,(R (R Z7196 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3672,(R (R Z7464 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z1005,Z4808,Z1005,Z1005⟩,⟨Z1843,(R Z5710 u100 100),Z1843,Z1843⟩,⟨(R u113 Z2518 113),Z6624,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u14 Z262 14),Z4006,Z7614,(R u14 Z262 14)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5217,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u56 Z2036 56),Z6020,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u56 Z2749 56),Z6799,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4330 u100 100),Z7766,(R u1 Z420 1)⟩,⟨(R u60 Z1426 60),Z5346,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2203,(R Z6232 u64 64),Z2203,Z2203⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z6939 u16 16) u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z4563 u100 100),(R Z7841 u64 64),(R (R Z747 u13 13) u16 16)⟩,⟨Z1639,Z5494,Z1639,Z1639⟩,⟨(R u45 Z2332 45),Z6442,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3353,(R (R Z7305 u16 16) u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3733,(R (R Z7481 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R Z1037 u88 88),Z4832,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1943,Z5738,Z1943,Z1943⟩,⟨(R u113 Z2553 113),Z6674,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z298 u78 78),Z4190,Z7705,(R Z298 u78 78)⟩,⟨(R Z1278 u27 27),Z5242,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),Z6064,(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,⟨Z2787,Z6833,Z2787,Z2787⟩⟩,⟨⟨(R u76 Z499 76),(R Z4382 u100 100),Z7783,(R u76 Z499 76)⟩,⟨(R u93 Z1484 93),Z5385,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2230,(R (R Z6310 u16 16) u80 80),Z2230,Z2230⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7069 u16 16) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z883,(R Z4623 u103 103),Z883,Z883⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5537,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2383 45),Z6522,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3452,(R (R Z7403 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3823,Z7525,(R u65 Z129 65)⟩,⟨(R u24 Z1111 24),(R Z4868 u103 103),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1966,Z5809,Z1966,Z1966⟩,⟨(R u113 Z2604 113),Z6731,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z332,Z4235,Z7727,Z332⟩,⟨Z1342,Z5278,Z1342,Z1342⟩,⟨Z2146,Z6106,Z2146,Z2146⟩,⟨(R u56 (R u24 Z2850 24) 56),Z6853,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨(R u91 (R u76 Z546 76) 91),(R Z4440 u103 103),Z7801,(R u91 (R u76 Z546 76) 91)⟩,⟨Z1500,Z5432,Z1500,Z1500⟩,⟨(R u60 Z2256 60),(R (R Z6344 u16 16) u80 80),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3206,Z7089,Z3206,Z3206⟩⟩,⟨⟨Z933,Z4704,Z933,Z933⟩,⟨Z1765,Z5570,Z1765,Z1765⟩,⟨(R (R Z2458 u16 16) u64 64),Z6560,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3500,(R (R Z7421 u16 16) u80 80),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3521,(R (R Z7437 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R Z960 u27 27),Z4773,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1791,Z5599,Z1791,Z1791⟩,⟨Z2467,Z6570,Z2467,Z2467⟩⟩,⟨⟨(R Z162 u12 12),Z3854,Z7534,(R Z162 u12 12)⟩,⟨Z1139,(R Z4877 u103 103),Z1139,Z1139⟩,⟨Z1972,Z5855,Z1972,Z1972⟩,⟨(R u113 Z2615 113),Z6745,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z348 u103 103),Z4254,Z7735,(R Z348 u103 103)⟩,⟨Z1353,(R Z5287 u103 103),Z1353,Z1353⟩,⟨Z2157,Z6126,Z2157,Z2157⟩,⟨(R (R u56 Z2861 56) u64 64),Z6858,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u91 Z555 91),Z4449,(R Z7807 u64 64),(R u91 Z555 91)⟩,⟨(R u29 Z1505 29),Z5437,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u76 Z2275 76),Z6362,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7130,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3635,(R (R Z7453 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R u24 Z994 24),Z4793,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1828,(R Z5625 u103 103),Z1828,Z1828⟩,⟨(R u113 Z2507 113),Z6602,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3883,Z7593,(R u65 Z226 65)⟩,⟨(R Z1196 u88 88),Z5202,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1998,Z5998,Z1998,Z1998⟩,⟨(R u49 Z2694 49),(R (R Z6785 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z380,Z4306,Z7751,Z380⟩,⟨(R u91 Z1401 91),Z5329,(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨Z2184,Z6198,Z2184,Z2184⟩,⟨Z2989,Z6875,Z2989,Z2989⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4534,Z7827,(R (R u76 Z616 76) u80 80)⟩,⟨(R u29 Z1567 29),Z5474,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2320 109),Z6420,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3325,Z7249,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3684,(R (R Z7469 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z1017,Z4817,Z1017,Z1017⟩,⟨(R u109 Z1906 109),Z5718,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2525 49),Z6644,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z276,Z4013,Z7688,Z276⟩,⟨(R u24 Z1213 24),(R Z5227 u103 103),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2041,Z6030,Z2041,Z2041⟩,⟨Z2770,(R Z6805 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z447 65),(R Z4340 u103 103),Z7772,(R u65 Z447 65)⟩,⟨(R u91 (R u76 Z1442 76) 91),Z5366,(R u91 (R u76 Z1442 76) 91),(R u91 (R u76 Z1442 76) 91)⟩,⟨Z2214,Z6256,Z2214,Z2214⟩,⟨(R u60 Z3054 60),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4571 u100 100),(R Z7852 u64 64),(R Z773 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5512,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u45 Z2337 45),Z6496,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3375,Z7354,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3741,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u1 Z102 1)⟩,⟨Z1065,(R Z4851 u103 103),Z1065,Z1065⟩,⟨Z1950,(R Z5759 u100 100),Z1950,Z1950⟩,⟨(R u113 Z2558 113),Z6694,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z310,Z4211,Z7710,Z310⟩,⟨Z1307,Z5261,Z1307,Z1307⟩,⟨(R u45 Z2084 45),Z6078,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6842,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z512,(R Z4391 u103 103),Z7788,Z512⟩,⟨(R u93 Z1489 93),Z5401,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2238,(R (R Z6320 u16 16) u80 80),Z2238,Z2238⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7075 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z907,(R Z4643 u103 103),Z907,Z907⟩,⟨Z1735,(R Z5545 u100 100),Z1735,Z1735⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6536,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3462,(R (R Z7408 u16 16) u80 80),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3570,(R (R Z7441 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u91 Z970 91),Z4777,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5603,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2475,Z6578,Z2475,Z2475⟩⟩,⟨⟨(R Z166 u12 12),Z3866,Z7547,(R Z166 u12 12)⟩,⟨(R Z1144 u88 88),Z4887,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1976,Z5962,Z1976,Z1976⟩,⟨(R u60 (R u56 Z2645 56) 60),Z6756,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R Z352 u103 103),Z4261,Z7739,(R Z352 u103 103)⟩,⟨Z1357,Z5301,Z1357,Z1357⟩,⟨Z2164,Z6138,Z2164,Z2164⟩,⟨(R u113 Z2927 113),(R Z6862 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z595 76),Z4464,Z7812,(R u76 Z595 76)⟩,⟨(R u29 Z1509 29),Z5455,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2298 45),Z6382,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R Z7157 u64 64),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3642,(R (R Z7457 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z998,Z4800,Z998,Z998⟩,⟨Z1832,Z5633,Z1832,Z1832⟩,⟨(R u113 Z2511 113),Z6610,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3918,Z7600,(R u65 Z239 65)⟩,⟨Z1200,Z5209,Z1200,Z1200⟩,⟨Z2002,Z6006,Z2002,Z2002⟩,⟨(R u113 Z2719 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4316,Z7756,(R (R Z400 u80 80) u88 88)⟩,⟨(R u91 Z1408 91),Z5333,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨Z2188,Z6208,Z2188,Z2188⟩,⟨(R Z2993 u124 124),(R Z6883 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4553 u100 100),(R Z7831 u64 64),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1581 93),(R Z5481 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2324 109),Z6428,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3333,(R Z7271 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3710,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u65 Z69 65)⟩,⟨Z1024,Z4821,Z1024,Z1024⟩,⟨Z1931,(R Z5725 u103 103),Z1931,Z1931⟩,⟨(R u49 Z2530 49),Z6658,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z286,Z4023,(R Z7696 u64 64),Z286⟩,⟨(R u56 (R u24 Z1217 24) 56),Z5233,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨(R u56 Z2046 56),(R (R Z6042 u16 16) u80 80),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z2780,Z6811,Z2780,Z2780⟩⟩,⟨⟨(R u14 Z466 14),Z4362,Z7776,(R u14 Z466 14)⟩,⟨Z1450,(R Z5373 u100 100),Z1450,Z1450⟩,⟨Z2220,Z6270,Z2220,Z2220⟩,⟨(R u60 Z3061 60),Z7014,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4591 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5516,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2357 109),Z6504,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3412,Z7378,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3760,Z7495,(R u65 Z116 65)⟩,⟨(R u93 Z1082 93),Z4857,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1957,(R Z5768 u100 100),Z1957,Z1957⟩,⟨(R u49 Z2587 49),Z6704,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z318,Z4219,Z7716,Z318⟩,⟨Z1323,(R Z5268 u100 100),Z1323,Z1323⟩,⟨(R u109 Z2115 109),Z6086,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6846,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R (R Z537 u12 12) u27 27),Z4403,(R Z7793 u64 64),(R (R Z537 u12 12) u27 27)⟩,⟨(R u93 Z1493 93),(R Z5421 u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2242,(R (R Z6328 u16 16) u80 80),Z2242,Z2242⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7079 u16 16) u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z922,Z4656,Z922,Z922⟩,⟨Z1756,Z5554,Z1756,Z1756⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6544,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3488,(R (R Z7413 u16 16) u80 80),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,(R (R Z7445 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R u91 Z980 91),Z4784,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1820,(R Z5610 u100 100),Z1820,Z1820⟩,⟨(R Z2484 u80 80),Z6586,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u76 Z175 76),Z3875,Z7554,(R u76 Z175 76)⟩,⟨Z1148,Z5193,Z1148,Z1148⟩,⟨Z1984,Z5978,Z1984,Z1984⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z6770,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z357,Z4270,Z7743,Z357⟩,⟨(R u91 Z1389 91),Z5316,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2172,Z6154,Z2172,Z2172⟩,⟨Z2946,Z6866,Z2946,Z2946⟩⟩,⟨⟨(R u76 Z605 76),(R Z4516 u100 100),Z7818,(R u76 Z605 76)⟩,⟨(R u93 Z1530 93),Z5459,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R Z6398 u64 64),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z7183,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3651,(R (R Z7461 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R u24 Z1002 24),(R Z4805 u103 103),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1836,Z5645,Z1836,Z1836⟩,⟨(R u113 Z2515 113),Z6618,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u14 Z255 14),Z3989,Z7608,(R u14 Z255 14)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R Z5214 u103 103),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2032,Z6014,Z2032,Z2032⟩,⟨(R u56 Z2736 56),Z6793,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4325,Z7760,(R (R Z405 u80 80) u88 88)⟩,⟨(R u91 Z1412 91),Z5341,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨Z2197,Z6218,Z2197,Z2197⟩,⟨Z2997,(R (R Z6932 u16 16) u80 80),Z2997,Z2997⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z4558 u100 100) u103 103),(R Z7836 u64 64),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1593 93),Z5488,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2329,Z6436,Z2329,Z2329⟩,⟨Z3341,(R (R Z7299 u16 16) u80 80),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z88,Z3719,(R (R Z7477 u16 16) u80 80),Z88⟩,⟨Z1031,Z4829,Z1031,Z1031⟩,⟨Z1940,Z5732,Z1940,Z1940⟩,⟨(R u113 Z2550 113),Z6666,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z295 u78 78),Z4032,Z7701,(R Z295 u78 78)⟩,⟨(R u56 (R u24 Z1221 24) 56),(R Z5239 u103 103),(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨(R u56 Z2050 56),Z6058,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R Z2784 u120 120),Z6815,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z483 u12 12),Z4378,Z7780,(R Z483 u12 12)⟩,⟨(R u29 Z1468 29),(R Z5377 u100 100),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2224,(R (R Z6298 u16 16) u80 80),Z2224,Z2224⟩,⟨(R u60 Z3068 60),(R (R Z7038 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4604,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5534 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2363 109),Z6516,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3425,(R (R Z7400 u16 16) u80 80),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3764,Z7517,(R u65 Z126 65)⟩,⟨(R u24 Z1098 24),(R Z4862 u100 100),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1963,(R Z5790 u103 103),Z1963,Z1963⟩,⟨(R u49 Z2591 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z328,Z4228,Z7721,Z328⟩,⟨Z1333,(R Z5272 u100 100),Z1333,Z1333⟩,⟨Z2133,Z6094,Z2133,Z2133⟩,⟨(R u56 (R u24 Z2844 24) 56),Z6850,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R u76 Z543 76),(R Z4432 u100 100),Z7798,(R u76 Z543 76)⟩,⟨(R u93 Z1497 93),Z5425,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u60 Z2248 60),(R (R Z6338 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3197,Z7085,Z3197,Z3197⟩⟩,⟨⟨Z930,Z4676,Z930,Z930⟩,⟨(R Z1761 u100 100),(R Z5564 u103 103),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2435,Z6552,Z2435,Z2435⟩,⟨Z3495,(R (R Z7417 u16 16) u80 80),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3619,(R (R Z7449 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R u24 Z990 24),(R Z4789 u100 100),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1824,Z5618,Z1824,Z1824⟩,⟨(R u49 Z2490 49),Z6594,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u76 Z184 76),Z3879,(R Z7565 u64 64),(R u76 Z184 76)⟩,⟨Z1164,(R Z5198 u100 100),Z1164,Z1164⟩,⟨Z1993,Z5990,Z1993,Z1993⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R Z6780 u16 16) u80 80),(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u24 Z365 24),Z4277,(R Z7747 u64 64),(R u24 Z365 24)⟩,⟨(R u91 Z1393 91),Z5320,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2179,Z6182,Z2179,Z2179⟩,⟨(R u60 Z2962 60),Z6871,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z4523 u103 103),(R Z7822 u64 64),(R (R u76 Z612 76) u80 80)⟩,⟨Z1553,(R Z5466 u100 100),Z1553,Z1553⟩,⟨(R u109 Z2316 109),Z6412,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3319,(R (R Z7199 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3675,(R (R Z7465 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R u24 Z1006 24),Z4811,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1871,(R Z5711 u100 100),Z1871,Z1871⟩,⟨(R u113 Z2519 113),Z6630,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u14 Z264 14),Z4007,Z7618,(R u14 Z264 14)⟩,⟨(R u24 Z1209 24),Z5220,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2037,Z6022,Z2037,Z2037⟩,⟨(R u56 Z2750 56),Z6800,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4332 u100 100),(R Z7768 u64 64),(R u65 Z434 65)⟩,⟨(R u60 Z1428 60),Z5347,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2205,Z6238,Z2205,Z2205⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z6940 u16 16) u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z4564 u100 100),(R Z7842 u64 64),(R (R Z748 u13 13) u16 16)⟩,⟨Z1645,Z5497,Z1645,Z1645⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6444,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3357,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3735,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u1 Z92 1)⟩,⟨(R Z1038 u88 88),Z4833,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1945,Z5741,Z1945,Z1945⟩,⟨(R u113 Z2554 113),Z6676,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z299 u78 78),Z4196,Z7706,(R Z299 u78 78)⟩,⟨(R u93 (R u91 Z1281 91) 93),Z5245,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨(R (R Z2080 u103 103) u120 120),Z6066,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u63 (R u56 Z2795 56) 63),Z6834,(R u63 (R u56 Z2795 56) 63),(R u63 (R u56 Z2795 56) 63)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4384 u100 100),Z7784,(R u76 Z500 76)⟩,⟨(R u93 Z1485 93),Z5388,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2232,(R (R Z6312 u16 16) u80 80),Z2232,Z2232⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7071 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z894,(R Z4627 u103 103),Z894,Z894⟩,⟨Z1712,Z5540,Z1712,Z1712⟩,⟨(R u45 Z2384 45),Z6524,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3455,(R (R Z7404 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3826,Z7528,(R u65 Z130 65)⟩,⟨Z1114,Z4869,Z1114,Z1114⟩,⟨Z1967,(R Z5817 u103 103),Z1967,Z1967⟩,⟨(R u113 Z2605 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z334,Z4236,Z7730,Z334⟩,⟨Z1347,Z5280,Z1347,Z1347⟩,⟨Z2150,(R (R Z6110 u16 16) u80 80),Z2150,Z2150⟩,⟨(R u56 Z2852 56),Z6854,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u76 Z547 76),Z4442,Z7803,(R u76 Z547 76)⟩,⟨(R u29 Z1501 29),(R Z5433 u100 100),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u60 Z2259 60),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3207,Z7091,Z3207,Z3207⟩⟩,⟨⟨Z934,Z4768,Z934,Z934⟩,⟨Z1770,Z5572,Z1770,Z1770⟩,⟨(R (R Z2459 u16 16) u64 64),Z6562,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3501,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3547,(R (R Z7438 u16 16) u80 80),(R u1 Z14 1)⟩,⟨(R Z962 u27 27),(R Z4774 u100 100),(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z1811,(R Z5600 u103 103),Z1811,Z1811⟩,⟨Z2469,Z6572,Z2469,Z2469⟩⟩,⟨⟨(R Z163 u12 12),Z3860,Z7535,(R Z163 u12 12)⟩,⟨Z1140,(R Z4878 u103 103),Z1140,Z1140⟩,⟨Z1973,Z5954,Z1973,Z1973⟩,⟨(R u113 Z2616 113),Z6750,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z349 u103 103),Z4256,Z7736,(R Z349 u103 103)⟩,⟨Z1354,(R Z5290 u103 103),Z1354,Z1354⟩,⟨Z2159,Z6130,Z2159,Z2159⟩,⟨(R u49 Z2895 49),Z6859,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z556,Z4451,Z7808,Z556⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5438,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u76 Z2281 76),Z6366,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7145,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3637,(R (R Z7454 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R u24 Z995 24),Z4794,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1829,(R Z5626 u103 103),Z1829,Z1829⟩,⟨(R u113 Z2508 113),Z6604,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3884,Z7597,(R u65 Z227 65)⟩,⟨(R Z1197 u88 88),Z5203,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1999,Z6000,Z1999,Z1999⟩,⟨(R u113 Z2708 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z383,Z4308,(R Z7753 u64 64),Z383⟩,⟨(R u91 Z1404 91),(R Z5330 u100 100),(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨Z2185,Z6200,Z2185,Z2185⟩,⟨Z2990,(R Z6877 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4535,Z7828,(R (R u76 Z617 76) u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5475,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 Z2321 109),Z6422,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3327,Z7257,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3688,(R (R Z7470 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z1018,(R Z4818 u103 103),Z1018,Z1018⟩,⟨(R u109 Z1917 109),Z5719,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2526 49),Z6648,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z277,Z4015,Z7689,Z277⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5228,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R u56 Z2042 56),Z6034,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2777,Z6807,Z2777,Z2777⟩⟩,⟨⟨Z455,Z4348,Z7773,Z455⟩,⟨(R u91 Z1444 91),Z5367,(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨Z2215,Z6258,Z2215,Z2215⟩,⟨(R u60 Z3055 60),Z6951,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4572 u100 100),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5513 u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6498,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3378,Z7372,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3756,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u1 Z103 1)⟩,⟨(R u93 Z1070 93),Z4852,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1951,(R (R Z5762 u100 100) u103 103),Z1951,Z1951⟩,⟨Z2575,Z6696,Z2575,Z2575⟩⟩,⟨⟨Z314,Z4212,Z7712,Z314⟩,⟨Z1310,Z5262,Z1310,Z1310⟩,⟨(R u45 Z2096 45),Z6080,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R (R Z2835 u120 120) u127 127),Z6843,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z525,(R Z4392 u103 103),(R Z7790 u64 64),Z525⟩,⟨(R u93 Z1490 93),Z5410,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2239,(R (R Z6322 u16 16) u80 80),Z2239,Z2239⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7076 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z908,Z4651,Z908,Z908⟩,⟨Z1736,(R Z5546 u100 100),Z1736,Z1736⟩,⟨(R u45 Z2395 45),Z6538,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3464,(R (R Z7409 u16 16) u80 80),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R (R Z7442 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u91 Z971 91),Z4778,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1815 u100 100),Z5606,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2478,Z6580,Z2478,Z2478⟩⟩,⟨⟨(R Z167 u12 12),Z3868,Z7548,(R Z167 u12 12)⟩,⟨(R Z1145 u88 88),Z4889,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1978,(R (R Z5970 u16 16) u80 80),Z1978,Z1978⟩,⟨(R u60 (R u56 Z2646 56) 60),Z6759,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z353,Z4262,(R Z7740 u64 64),Z353⟩,⟨Z1358,Z5305,Z1358,Z1358⟩,⟨Z2165,Z6142,Z2165,Z2165⟩,⟨(R u113 Z2928 113),Z6863,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4513 u100 100),Z7813,(R u76 Z599 76)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5456 u103 103),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 Z2299 45),Z6386,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R Z7162 u64 64),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3644,(R (R Z7458 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z999,Z4802,Z999,Z999⟩,⟨Z1833,Z5636,Z1833,Z1833⟩,⟨(R u113 Z2512 113),Z6612,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z244,(R Z3934 u100 100),Z7601,Z244⟩,⟨(R u24 Z1202 24),Z5211,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2003,Z6008,Z2003,Z2003⟩,⟨(R u113 Z2726 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z402 u88 88),Z4317,Z7757,(R Z402 u88 88)⟩,⟨(R u91 Z1409 91),Z5334,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨Z2189,Z6210,Z2189,Z2189⟩,⟨(R Z2994 u124 124),(R (R Z6886 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z4555 u100 100),(R Z7832 u64 64),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1582 93),(R Z5482 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2325 109),Z6430,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3335,Z7278,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3715,(R (R Z7474 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z1025,Z4824,Z1025,Z1025⟩,⟨Z1934,(R Z5726 u103 103),Z1934,Z1934⟩,⟨(R u49 Z2531 49),Z6660,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z289,Z4025,Z7697,Z289⟩,⟨(R u24 Z1218 24),Z5236,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u56 Z2047 56),Z6046,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z2781 u120 120),Z6812,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u14 Z476 14),Z4364,Z7777,(R u14 Z476 14)⟩,⟨(R u76 Z1451 76),(R (R Z5374 u100 100) u103 103),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨Z2221,Z6278,Z2221,Z2221⟩,⟨(R u60 Z3062 60),Z7017,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4595,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5519,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2358 109),Z6508,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3417,(R Z7382 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3761,Z7498,(R u65 Z117 65)⟩,⟨(R u93 Z1083 93),(R Z4859 u100 100),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1960,(R Z5772 u100 100),Z1960,Z1960⟩,⟨(R u49 Z2588 49),(R Z6708 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z320,(R Z4223 u103 103),Z7718,Z320⟩,⟨Z1325,(R (R Z5269 u100 100) u103 103),Z1325,Z1325⟩,⟨(R u109 Z2116 109),Z6088,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6847 u64 64),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u76 Z539 76),Z4404,Z7794,(R u76 Z539 76)⟩,⟨(R u93 Z1494 93),Z5422,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2243,(R (R Z6330 u16 16) u80 80),Z2243,Z2243⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7080 u16 16) u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z923,Z4666,Z923,Z923⟩,⟨Z1758,Z5557,Z1758,Z1758⟩,⟨(R u109 Z2409 109),Z6546,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3489,(R (R Z7414 u16 16) u80 80),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3614,(R (R Z7446 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R u91 Z982 91),Z4785,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1821,(R Z5612 u100 100),Z1821,Z1821⟩,⟨(R Z2485 u80 80),Z6588,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u76 Z178 76),Z3876,(R Z7556 u64 64),(R u76 Z178 76)⟩,⟨(R u24 Z1154 24),Z5194,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1987,Z5980,Z1987,Z1987⟩,⟨(R (R Z2676 u120 120) u124 124),Z6771,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4273 u100 100),Z7744,(R u24 Z359 24)⟩,⟨(R u91 Z1390 91),(R Z5317 u100 100),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2174,Z6156,Z2174,Z2174⟩,⟨Z2952,(R Z6868 u64 64),Z2952,Z2952⟩⟩,⟨⟨(R u76 Z606 76),Z4519,Z7819,(R u76 Z606 76)⟩,⟨(R u93 Z1531 93),Z5462,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2313 109),(R Z6400 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3316 u120 120) u124 124),(R (R Z7188 u16 16) u80 80),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3656,(R (R Z7462 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z1003,Z4806,Z1003,Z1003⟩,⟨Z1837,(R Z5708 u100 100),Z1837,Z1837⟩,⟨(R u113 Z2516 113),Z6620,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u14 Z256 14),Z3990,(R Z7611 u64 64),(R u14 Z256 14)⟩,⟨(R u24 Z1206 24),Z5215,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u56 Z2033 56),Z6016,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u56 Z2737 56),Z6795,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z406,Z4326,(R Z7762 u64 64),Z406⟩,⟨Z1413,(R Z5342 u100 100),Z1413,Z1413⟩,⟨Z2198,Z6222,Z2198,Z2198⟩,⟨(R Z2998 u124 124),(R (R Z6936 u16 16) u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R (R Z4559 u100 100) u103 103),(R Z7839 u64 64),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1606,Z5489,Z1606,Z1606⟩,⟨(R u45 Z2330 45),Z6438,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3351,(R (R Z7300 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3722,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u1 Z89 1)⟩,⟨Z1035,(R Z4830 u103 103),Z1035,Z1035⟩,⟨Z1941,Z5733,Z1941,Z1941⟩,⟨(R u113 Z2551 113),Z6668,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z296,Z4042,Z7703,Z296⟩,⟨(R u24 Z1222 24),Z5240,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z2071,Z6060,Z2071,Z2071⟩,⟨Z2785,(R Z6817 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R u76 Z488 76),Z4379,(R Z7781 u64 64),(R u76 Z488 76)⟩,⟨(R u29 Z1473 29),(R Z5380 u100 100),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2225,(R (R Z6300 u16 16) u80 80),Z2225,Z2225⟩,⟨(R u60 Z3072 60),Z7054,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4615,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5535,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2381 u78 78),Z6518,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3427,(R (R Z7401 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,Z7522,(R u65 Z127 65)⟩,⟨(R u24 Z1107 24),(R Z4863 u100 100),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1964,(R Z5791 u103 103),Z1964,Z1964⟩,⟨(R u113 Z2602 113),Z6723,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z329,Z4231,(R Z7722 u64 64),Z329⟩,⟨Z1335,(R Z5275 u100 100),Z1335,Z1335⟩,⟨Z2136,Z6096,Z2136,Z2136⟩,⟨(R u56 Z2846 56),Z6851,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u91 (R u76 Z544 76) 91),Z4436,Z7799,(R u91 (R u76 Z544 76) 91)⟩,⟨(R u93 Z1498 93),Z5426,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u60 Z2250 60),(R (R Z6340 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3198,Z7086,Z3198,Z3198⟩⟩,⟨⟨Z931,Z4687,Z931,Z931⟩,⟨(R Z1762 u100 100),Z5566,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2456 u64 64),Z6554,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3496,(R (R Z7418 u16 16) u80 80),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3620,(R (R Z7450 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z991,Z4790,Z991,Z991⟩,⟨Z1825,Z5619,Z1825,Z1825⟩,⟨(R u49 Z2494 49),Z6596,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z190 u100 100),Z3880,Z7582,(R Z190 u100 100)⟩,⟨Z1167,Z5199,Z1167,Z1167⟩,⟨Z1994,Z5992,Z1994,Z1994⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R Z6782 u16 16) u80 80),(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z366,Z4280,Z7748,Z366⟩,⟨(R u91 Z1394 91),Z5321,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2180,Z6184,Z2180,Z2180⟩,⟨Z2965,Z6872,Z2965,Z2965⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R Z4524 u103 103),Z7823,(R (R u76 Z613 76) u80 80)⟩,⟨(R u29 Z1555 29),(R Z5468 u100 100),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2317 109),Z6414,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3320,(R (R Z7200 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3677,(R (R Z7466 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R u24 Z1007 24),Z4813,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u45 Z1873 45),(R Z5712 u100 100),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2521 113),Z6632,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u14 Z265 14),Z4008,(R Z7626 u64 64),(R u14 Z265 14)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5222,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u56 Z2038 56),Z6024,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z2754,Z6801,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z440 65),Z4334,Z7769,(R u65 Z440 65)⟩,⟨(R u60 Z1431 60),Z5350,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2209,Z6242,Z2209,Z2209⟩,⟨(R u91 Z3041 91),(R (R Z6941 u16 16) u80 80),(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨(R Z750 u13 13),(R Z4565 u100 100),(R Z7845 u64 64),(R Z750 u13 13)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5501,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u45 Z2334 45),(R Z6446 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3359,Z7323,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3737,(R (R Z7484 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z1039,Z4836,Z1039,Z1039⟩,⟨Z1946,Z5745,Z1946,Z1946⟩,⟨(R u113 Z2555 113),Z6680,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z300,Z4198,Z7707,Z300⟩,⟨(R u93 Z1286 93),(R Z5258 u100 100),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),Z6068,(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨(R u63 (R u56 Z2796 56) 63),Z6839,(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨(R u76 Z501 76),Z4386,Z7785,(R u76 Z501 76)⟩,⟨(R u93 Z1486 93),(R Z5392 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2235,(R (R Z6314 u16 16) u80 80),Z2235,Z2235⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7072 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z904,(R Z4628 u103 103),Z904,Z904⟩,⟨Z1723,(R Z5542 u100 100),Z1723,Z1723⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6528,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3456,(R (R Z7405 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z139,Z3827,(R Z7530 u64 64),Z139⟩,⟨Z1128,Z4871,Z1128,Z1128⟩,⟨Z1968,(R Z5821 u103 103),Z1968,Z1968⟩,⟨(R u113 Z2612 113),Z6734,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z340,Z4247,(R Z7731 u64 64),Z340⟩,⟨Z1348,Z5283,Z1348,Z1348⟩,⟨Z2151,(R (R Z6112 u16 16) u80 80),Z2151,Z2151⟩,⟨(R u56 (R u24 Z2853 24) 56),(R Z6855 u64 64),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R u91 (R u76 Z548 76) 91),Z4444,Z7804,(R u91 (R u76 Z548 76) 91)⟩,⟨(R u29 Z1502 29),Z5434,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2264 u12 12),(R (R (R Z6348 u16 16) u64 64) u80 80),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3208,Z7093,Z3208,Z3208⟩⟩,⟨⟨Z936,Z4769,Z936,Z936⟩,⟨Z1787,Z5575,Z1787,Z1787⟩,⟨(R (R Z2460 u16 16) u64 64),Z6564,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3503,(R (R Z7434 u16 16) u80 80),Z3503,Z3503⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38369 ok38369)
