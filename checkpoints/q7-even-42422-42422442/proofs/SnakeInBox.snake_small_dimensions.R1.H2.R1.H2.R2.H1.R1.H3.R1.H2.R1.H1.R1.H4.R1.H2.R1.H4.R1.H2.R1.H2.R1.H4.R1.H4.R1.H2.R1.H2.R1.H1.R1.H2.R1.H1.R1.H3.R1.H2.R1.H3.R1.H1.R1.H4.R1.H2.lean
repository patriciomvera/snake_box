import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s30745 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 107212987547678) (lf 155659) (lf 155659)) (node (lf 1433647) (lf 1008893184392675358) (lf 1433647) (lf 1433647)) (node (lf 53331750395977) (lf 15570526312) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303419363565) (lf 7305658340891777351716) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 13490069641) (lf 107215269249088) (lf 13490069641) (lf 13490069641)) (node (lf 4362543157) (lf 8855247898978539700270) (lf 4362543157) (lf 4362543157)) (node (lf 5973401685) (lf 6789140484234552836104) (lf 5973401685) (lf 5973401685)) (node (lf 141304224653501) (lf 134152767569976) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 79724123619464) (lf 1080987066810892384) (lf 79724123619464) (lf 79724123619464)) (node (lf 106115624304824) (lf 900825483825446976) (lf 106115624304824) (lf 106115624304824)) (node (lf 1843297) (lf 7231862344203410636812) (lf 1843297) (lf 1843297)) (node (lf 3506485) (lf 9076897063737167347768) (lf 3506485) (lf 3506485))) (node (node (lf 8191210140077751713934) (lf 954842291477528592) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 119310502125765) (lf 1135039055815114838) (lf 119310502125765) (lf 119310502125765)) (node (lf 925801) (lf 82473304375316) (lf 925801) (lf 925801)) (node (lf 3457393) (lf 9076843038133824847960) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1089541) (lf 783720904101576748) (lf 1089541) (lf 1089541)) (node (lf 1466419) (lf 783720898934194220) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 1130537659237564472) (lf 5839167571) (lf 5839167571)) (node (lf 8389566549) (lf 135250937036836) (lf 8389566549) (lf 8389566549))) (node (node (lf 3020005381) (lf 918844288233209928) (lf 3020005381) (lf 3020005381)) (node (lf 1548443) (lf 8855355985369596788782) (lf 1548443) (lf 1548443)) (node (lf 761931) (lf 118756383326216) (lf 761931) (lf 761931)) (node (lf 141304157569248) (lf 14496235600) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 12147925125) (lf 8264852992934283558928) (lf 12147925125) (lf 12147925125)) (node (lf 97926681079912863791333380) (lf 1135012667535769664) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 9002839847275296391180) (lf 1876163) (lf 1876163)) (node (lf 3342661) (lf 8560262135479863541828) (lf 3342661) (lf 3342661))) (node (node (lf 1400995) (lf 7527046288075924013086) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 137998105182220) (lf 1663051) (lf 1663051)) (node (lf 59930564993069) (lf 828743700665794580) (lf 59930564993069) (lf 59930564993069)) (lf 3539325))) (node (node (node (lf 11074183301) (lf 864786790463569966) (lf 11074183301) (lf 11074183301)) (node (lf 93091568025198314593337380) (lf 8265006130714777223212) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762089264516544363790356) (lf 972886381565771846) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1135041811574325428) (lf 8781541981979301953572) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 25840603766799) (lf 954875284275494988) (lf 25840603766799) (lf 25840603766799)) (node (lf 532541) (lf 7822284277342989189172) (lf 532541) (lf 532541)) (node (lf 2056395) (lf 9002893888271801679880) (lf 2056395) (lf 2056395)) (node (lf 3326217) (lf 135255500439656) (lf 3326217) (lf 3326217))) (node (node (lf 10671546515) (lf 783705505234534416) (lf 10671546515) (lf 10671546515)) (node (lf 56630687948871) (lf 1008916274136858696) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852630117) (lf 9002983962463372509196) (lf 7852630117) (lf 7852630117)) (node (lf 3211601) (lf 8707836089169320017990) (lf 3211601) (lf 3211601))) (node (node (lf 2617548809) (lf 7084360459103108497438) (lf 2617548809) (lf 2617548809)) (node (lf 112713566560397) (lf 1130511268542185492) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127590573) (lf 9002983966861419020308) (lf 139104127590573) (lf 139104127590573)) (lf 864780748316999696))) (node (node (node (lf 10134610055) (lf 954862087988478004) (lf 10134610055) (lf 10134610055)) (node (lf 12416606375) (lf 1008900880974069804) (lf 12416606375) (lf 12416606375)) (node (lf 9003002018649834291348) (lf 1130533263338471512) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1693418338862825528) (lf 17181229094) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 783713206245908618) (lf 131948912164899) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 4362592303) (lf 954862082686828596) (lf 4362592303) (lf 4362592303)) (node (lf 16980386013) (lf 8560262102494514708488) (lf 16980386013) (lf 16980386013)) (node (lf 3359007) (lf 8560181064089500958776) (lf 3359007) (lf 3359007))) (node (node (lf 118759605059720) (lf 864770298527350800) (lf 118759605059720) (lf 118759605059720)) (node (lf 48933703852103) (lf 1135019264605601868) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047274535) (lf 9002749776382260445198) (lf 7047274535) (lf 7047274535)) (node (lf 3440987) (lf 1108004263508508752) (lf 3440987) (lf 3440987))) (node (node (lf 11745452171) (lf 9298023791147809767454) (lf 11745452171) (lf 11745452171)) (node (lf 61028197523471) (lf 1130512369261789222) (lf 61028197523471) (lf 61028197523471)) (node (lf 131957436268774) (lf 134150485868566) (lf 131957436268774) (lf 131957436268774)) (lf 1135014318145765392)))) (node (node (node (node (lf 1204357) (lf 89620801568798) (lf 1204357) (lf 1204357)) (node (lf 11142328850567594852366) (lf 8265096195010743402526) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 53331750395921) (lf 15973179502) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507124990184) (lf 9002758795676143108132) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 9597722763) (lf 105564055715904) (lf 9597722763) (lf 9597722763)) (node (lf 12953526453) (lf 7822284274044454305838) (lf 12953526453) (lf 12953526453)) (node (lf 53332287332425) (lf 9002749773083725561864) (lf 53332287332425) (lf 53332287332425)) (node (lf 9445872513900345000124) (lf 13153992772) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1543675923) (lf 1135030259721961539) (lf 1543675923) (lf 1543675923)) (node (lf 140750441906360) (lf 8855337980866691924032) (lf 140750441906360) (lf 140750441906360)) (node (lf 141302345474265) (lf 9076536751577721241612) (lf 141302345474265) (lf 141302345474265)) (node (lf 3473723) (lf 7969885260326791331908) (lf 3473723) (lf 3473723))) (node (node (lf 4362330129) (lf 1134986279256702992) (lf 4362330129) (lf 4362330129)) (node (lf 119310502125705) (lf 1130511267736879112) (lf 119310502125705) (lf 119310502125705)) (node (lf 132506789388489) (lf 7231862348601457147924) (lf 132506789388489) (lf 132506789388489)) (node (lf 3408249) (lf 9076897081329353392216) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1409392645) (lf 900814488306475052) (lf 1409392645) (lf 1409392645)) (node (lf 1466515) (lf 7527082324569524437036) (lf 1466515) (lf 1466515)) (node (lf 16309182611) (lf 1130512371275055172) (lf 16309182611) (lf 16309182611)) (node (lf 64328208916533) (lf 7969822192339821985828) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 112711552835723) (lf 954873085252239432) (lf 112711552835723) (lf 112711552835723)) (node (lf 1564827) (lf 1008901980485697582) (lf 1564827) (lf 1564827)) (node (lf 1827037) (lf 134149546344456) (lf 1827037) (lf 1827037)) (node (lf 141303352131776) (lf 16375513168) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1237015) (lf 7084324422609508073488) (lf 1237015) (lf 1237015)) (node (lf 112713432342661) (lf 9298113881832055013440) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892547) (lf 891789697402585100) (lf 1892547) (lf 1892547)) (node (lf 3260743) (lf 8781695121958818873412) (lf 3260743) (lf 3260743))) (node (node (lf 99517413499013) (lf 8264916051025648255006) (lf 99517413499013) (lf 99517413499013)) (node (lf 13758980235) (lf 747682759824424974) (lf 13758980235) (lf 13758980235)) (node (lf 59930162339885) (lf 8560172037099036901396) (lf 59930162339885) (lf 59930162339885)) (lf 3441023))) (node (node (node (lf 1543577607) (lf 954858784151855150) (lf 1543577607) (lf 1543577607)) (node (lf 103916265447589) (lf 900814488709169196) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762974726248130400518164) (lf 1071965573368102982) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577872102) (lf 8781695104366632828964) (lf 16577872102) (lf 16577872102))) (node (node (lf 81604190059559036492267526) (lf 1008918473160097859) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8389107765) (lf 9298023803242437673012) (lf 8389107765) (lf 8389107765)) (node (lf 6510321749) (lf 7969885227341442498568) (lf 6510321749) (lf 6510321749)) (node (lf 3260687) (lf 135255768875116) (lf 3260687) (lf 3260687))) (node (node (lf 14563860629) (lf 9297942718657935556624) (lf 14563860629) (lf 14563860629)) (node (lf 98531217785703672605851654) (lf 9298167929425630068808) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906709733) (lf 1153055654421626892) (lf 15906709733) (lf 15906709733)) (node (lf 3391829) (lf 8707908146763358076998) (lf 3391829) (lf 3391829))) (node (node (lf 7046750217) (lf 7822230222052832739358) (lf 7046750217) (lf 7046750217)) (node (lf 130306960629901) (lf 891797948437413910) (lf 130306960629901) (lf 130306960629901)) (node (lf 8855504637150434525356) (lf 6789140491931134230550) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 918841536031588368))) (node (node (node (lf 13355901063) (lf 1008913530995081268) (lf 13355901063) (lf 13355901063)) (node (lf 16577405095) (lf 8265096202707324796972) (lf 16577405095) (lf 16577405095)) (node (lf 65426915254295) (lf 1130534363923857512) (lf 65426915254295) (lf 65426915254295)) (node (lf 2072827) (lf 8707691956389057855526) (lf 2072827) (lf 2072827))) (node (node (lf 1140973581) (lf 138551552344142) (lf 1140973581) (lf 1140973581)) (node (lf 516127) (lf 1135006070466002996) (lf 516127) (lf 516127)) (node (lf 1826911) (lf 9003056017858387312648) (lf 1826911) (lf 1826911)) (node (lf 3375401) (lf 1098979471933440056) (lf 3375401) (lf 3375401))) (node (node (lf 1269899) (lf 8855301925681393827856) (lf 1269899) (lf 1269899)) (node (lf 48933166964745) (lf 1080980466318344270) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040927463) (lf 118756785979406) (lf 16040927463) (lf 16040927463)) (node (lf 3318163) (lf 1099005860212703312) (lf 3318163) (lf 3318163))) (node (node (lf 11068316684945203691532) (lf 900806792664645662) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 100949364644900102929432590) (lf 1044926383417786406) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 131407344877742) (lf 891795194960723990) (lf 131407344877742) (lf 131407344877742)) (lf 783713201077731358)))) (node (node (node (node (lf 1204359) (lf 1008913529518686238) (lf 1204359) (lf 1204359)) (node (lf 131403384938639) (lf 1080950779504410654) (lf 131403384938639) (lf 131403384938639)) (node (lf 62127843385361) (lf 16510050422) (lf 62127843385361) (lf 62127843385361)) (node (lf 7986913395) (lf 107763145932836) (lf 7986913395) (lf 7986913395))) (node (node (lf 13624270987) (lf 1008911876090257472) (lf 13624270987) (lf 13624270987)) (node (lf 516157) (lf 9298023799943902789678) (lf 516157) (lf 516157)) (node (lf 12691792317210438565960) (lf 8560036922513145774088) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 210014640652350) (lf 17181474884) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 7748434236364146507923) (lf 6346391609265000529936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 680003) (lf 918839882871832640) (lf 680003) (lf 680003)) (node (lf 140752589668572) (lf 9395896332) (lf 140752589668572) (lf 140752589668572)) (node (lf 3408193) (lf 9076689904751377694788) (lf 3408193) (lf 3408193))) (node (node (lf 794689) (lf 1080943082923016208) (lf 794689) (lf 794689)) (node (lf 128106595131529) (lf 1130531058946473992) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108541542600) (lf 9002749779680795328532) (lf 128108541542600) (lf 128108541542600)) (node (lf 3187075) (lf 9076897090125446414440) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630814725) (lf 107213927071788) (lf 4630814725) (lf 4630814725)) (node (lf 31339638579221) (lf 8264952087519248678956) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135158341) (lf 1130522266879852612) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664461525) (lf 9002839860469435924516) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 112711552835717) (lf 1008916280780783688) (lf 112711552835717) (lf 112711552835717)) (node (lf 2056371) (lf 9298113871936450363438) (lf 2056371) (lf 2056371)) (node (lf 1810587) (lf 8560117987306438590472) (lf 1810587) (lf 1810587)) (node (lf 3260675) (lf 129756868477016) (lf 3260675) (lf 3260675))) (node (node (lf 10256777031044682629126) (lf 774698306516647952) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 117111747289221) (lf 8855446067257749012544) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925283) (lf 972854491232206860) (lf 1925283) (lf 1925283)) (node (lf 3440973) (lf 972886377069412422) (lf 3440973) (lf 3440973))) (node (node (lf 1026915284114751620) (lf 7084333437505344225310) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928820162629) (lf 1130512367651176462) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127639725) (lf 9002902902068126203924) (lf 139104127639725) (lf 139104127639725)) (lf 734173610343907344))) (node (node (node (lf 2617368583) (lf 1008913530592428078) (lf 2617368583) (lf 2617368583)) (node (lf 134702591025301) (lf 9298059827641410191404) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311307415701) (lf 127553751547984) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986815065) (lf 1153055656032239652) (lf 7986815065) (lf 7986815065))) (node (node (lf 96216999387275) (lf 1135019264605519939) (lf 96216999387275) (lf 96216999387275)) (node (lf 12953559221) (lf 8855337974269622157364) (lf 12953559221) (lf 12953559221)) (node (lf 6241820749) (lf 9076689871766028861448) (lf 6241820749) (lf 6241820749)) (node (lf 3211543) (lf 17181818990) (lf 3211543) (lf 3211543))) (node (node (lf 12416360585) (lf 810727102998806544) (lf 12416360585) (lf 12416360585)) (node (lf 1035937878814244998) (lf 1008918473160114252) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443613413) (lf 6051207674188580175886) (lf 16443613413) (lf 16443613413)) (node (lf 3359063) (lf 1153049061244076102) (lf 3359063) (lf 3359063))) (node (node (lf 7046897673) (lf 9297969747952281223198) (lf 7046897673) (lf 7046897673)) (node (lf 1062970472097464460) (lf 11007123492) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1957999) (lf 8560027923010472411158) (lf 1957999) (lf 1957999)) (lf 79170609111056))) (node (node (node (lf 4899086345) (lf 900825489529700416) (lf 4899086345) (lf 4899086345)) (node (lf 16577257623) (lf 1080958476085805100) (lf 16577257623) (lf 16577257623)) (node (lf 103367511432038939215151174) (lf 1130538762373087342) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1711436585663037532) (lf 9076770953051996094502) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 5435957263) (lf 1080980466318344259) (lf 5435957263) (lf 5435957263)) (node (lf 1564847) (lf 9298113875234985246772) (lf 1564847) (lf 1564847)) (node (lf 6510338079) (lf 1153051256106614792) (lf 6510338079) (lf 6510338079)) (node (lf 3457325) (lf 9002983986652628320312) (lf 3457325) (lf 3457325))) (node (node (lf 1302559) (lf 900799096083251216) (lf 1302559) (lf 1302559)) (node (lf 44535120437257) (lf 138546787303502) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577847527) (lf 7969885230639977381902) (lf 16577847527) (lf 16577847527)) (node (lf 3473761) (lf 1099009158747635792) (lf 3473761) (lf 3473761))) (node (node (lf 130303739125925) (lf 918821190637289502) (lf 130303739125925) (lf 130303739125925)) (node (lf 62127843434573) (lf 13154607172) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856913489) (lf 972859988790345750) (lf 62129856913489) (lf 62129856913489)) (lf 864780749256523806)))) (node (node (node (node (lf 1335435) (lf 1134993975837745182) (lf 1335435) (lf 1335435)) (node (lf 1071952929991475342) (lf 9298239963929923944478) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 101553901283135817486237712) (lf 1130511270958104632) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16577880243) (lf 127554355527716) (lf 16577880243) (lf 16577880243))) (node (node (lf 5167489035) (lf 1080971125838446656) (lf 5167489035) (lf 5167489035)) (node (lf 1414164371881738282) (lf 918829986730311726) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 15101272265) (lf 101164197019656) (lf 15101272265) (lf 15101272265)) (node (lf 141304224686305) (lf 129755660517446) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 5704687637) (lf 7526983229984559317008) (lf 5704687637) (lf 5704687637)) (node (lf 1728707) (lf 954868679756595264) (lf 1728707) (lf 1728707)) (node (lf 106994141370981130044981282) (lf 134149814779916) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195205) (lf 1062957271447371844) (lf 3195205) (lf 3195205))) (node (node (lf 352291) (lf 9298239956233342550032) (lf 352291) (lf 352291)) (node (lf 1044945627757707400) (lf 1130538755527983112) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040960235) (lf 118757188632596) (lf 16040960235) (lf 16040960235)) (node (lf 3416479) (lf 1153056760509939822) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221568645) (lf 1080971124496269356) (lf 13221568645) (lf 13221568645)) (node (lf 64325255864357) (lf 7527136367765052981292) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327403610133) (lf 1130537660042870852) (lf 64327403610133) (lf 64327403610133)) (node (lf 1135041812513980628) (lf 7969876235535350530084) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 918828891648401546) (lf 112161125417036) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 9224227824150015983770) (lf 9298167915131978907694) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1826971) (lf 882780299124572168) (lf 1826971) (lf 1826971)) (node (lf 3514795) (lf 17181638744) (lf 3514795) (lf 3514795))) (node (node (lf 1237139) (lf 6641611572038928285712) (lf 1237139) (lf 1237139)) (node (lf 8412670170696942895236) (lf 7822338331533634011208) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8929278100447367282850) (lf 1107962482066587660) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408207) (lf 1098987168514834502) (lf 3408207) (lf 3408207))) (node (node (lf 11745419399) (lf 783713202352799774) (lf 11745419399) (lf 11745419399)) (node (lf 100344827939109294114947140) (lf 1130534357884059662) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104396091597) (lf 1071938082557263892) (lf 139104396091597) (lf 139104396091597)) (lf 878296495001272336))) (node (node (node (lf 9597689991) (lf 864790095440904244) (lf 9597689991) (lf 9597689991)) (node (lf 9002857885867424759956) (lf 8265060173910305767468) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8117540287063797563540) (lf 138005084799056) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7852597305) (lf 127554489745446) (lf 7852597305) (lf 7852597305))) (node (node (lf 96217938911371) (lf 5772001347) (lf 96217938911371) (lf 96217938911371)) (node (lf 16980091061) (lf 918833285802065972) (lf 16980091061) (lf 16980091061)) (node (lf 761933) (lf 1062924286098538504) (lf 761933) (lf 761933)) (node (lf 3440925) (lf 882806687403638840) (lf 3440925) (lf 3440925))) (node (node (lf 101165137297544) (lf 8855247882485865283600) (lf 101165137297544) (lf 101165137297544)) (node (lf 44535120453701) (lf 8265096220299510841420) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547813) (lf 7305649321597894688782) (lf 16443547813) (lf 16443547813)) (node (lf 3178841) (lf 1044953867785797712) (lf 3178841) (lf 3178841))) (node (node (lf 3154485291) (lf 7822284265248361283614) (lf 3154485291) (lf 3154485291)) (node (lf 61028331806791) (lf 140754334023716) (lf 61028331806791) (lf 61028331806791)) (node (lf 7449927759) (lf 9076536757075279380502) (lf 7449927759) (lf 7449927759)) (lf 1008913528579162128))) (node (node (node (lf 13490004103) (lf 918839882200670272) (lf 13490004103) (lf 13490004103)) (node (lf 1107986675349635222) (lf 9298239971626505338924) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 103367511432038389123694614) (lf 8707493781512778776584) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 14020088509751603462204) (lf 118759604551736) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 5435957257) (lf 123151745466435) (lf 5435957257) (lf 5435957257)) (node (lf 4362592313) (lf 8855446060660679245876) (lf 4362592313) (lf 4362592313)) (node (lf 778319) (lf 6051207673089068548108) (lf 778319) (lf 778319)) (node (lf 3522863) (lf 9076843020541638803512) (lf 3522863) (lf 3522863))) (node (node (lf 855771350710796430) (lf 7822338300747308433424) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 57730333810761) (lf 9298167936022699835476) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577781927) (lf 1044913185855504398) (lf 16577781927) (lf 16577781927)) (node (lf 3309923) (lf 140753863868496) (lf 3309923) (lf 3309923))) (node (node (lf 1062952877763674276) (lf 8855355976573503766558) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535523123217) (lf 1269840) (lf 44535523123217) (lf 44535523123217)) (node (lf 1657386792662171728) (lf 9076843001849941131286) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 918821190502998046))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 954852741804097566) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 61026049777679) (lf 1080950779504345118) (lf 61026049777679) (lf 61026049777679)) (node (lf 62127843418185) (lf 16846225512) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303419363561) (lf 7969741127546529169444) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 900799099506311300) (lf 954868685058244672) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4362543157) (lf 7379562416274619760686) (lf 4362543157) (lf 4362543157)) (node (lf 53332287348809) (lf 7305649318299359805448) (lf 53332287348809) (lf 53332287348809)) (node (lf 139104664527037) (lf 135252279214136) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 9731948684) (lf 1080987063388209219) (lf 9731948684) (lf 9731948684)) (node (lf 1153027620231151800) (lf 7822320312737077985344) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6510288977) (lf 7305649320498383061004) (lf 6510288977) (lf 6510288977)) (node (lf 3522869) (lf 1153055657374416952) (lf 3522869) (lf 3522869))) (node (node (lf 253969) (lf 79170609201168) (lf 253969) (lf 253969)) (node (lf 128106595147973) (lf 9298240000213807661152) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584161865) (lf 675621313334919188) (lf 7584161865) (lf 7584161865)) (node (lf 3482023) (lf 1153049062452035672) (lf 3482023) (lf 3482023)))) (node (node (node (lf 872488965) (lf 810742501865848876) (lf 872488965) (lf 872488965)) (node (lf 1482931) (lf 8264925065921484406828) (lf 1482931) (lf 1482931)) (node (lf 7718232147) (lf 1130538758749208632) (lf 7718232147) (lf 7718232147)) (node (lf 8389566517) (lf 17181212708) (lf 8389566517) (lf 8389566517))) (node (node (lf 5167751181) (lf 109962102161480) (lf 5167751181) (lf 5167751181)) (node (lf 2056381) (lf 9298077843139431333934) (lf 2056381) (lf 2056381)) (node (lf 778315) (lf 127552476479496) (lf 778315) (lf 778315)) (node (lf 141304157569216) (lf 15570108496) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 14295408773) (lf 8855148803294062952464) (lf 14295408773) (lf 14295408773)) (node (lf 97926681115941660810297348) (lf 954868679890862144) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876131) (lf 7305793435686459179020) (lf 1876131) (lf 1876131)) (node (lf 3162439) (lf 8707836088069808390212) (lf 3162439) (lf 3162439))) (node (node (lf 1466531) (lf 774706002561171486) (lf 1466531) (lf 1466531)) (node (lf 5302231115) (lf 1130531059214909452) (lf 5302231115) (lf 5302231115)) (node (lf 68727060930637) (lf 9002839851673342902292) (lf 68727060930637) (lf 68727060930637)) (lf 3359103))) (node (node (node (lf 13221666949) (lf 878307492130979886) (lf 13221666949) (lf 13221666949)) (node (lf 93091568025198314593222676) (lf 8855301941074556616748) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974726248130400632852) (lf 1130522267014070342) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 9002902910864219226148) (lf 2023543) (lf 2023543))) (node (node (lf 43432789811215) (lf 112155958018115) (lf 43432789811215) (lf 43432789811215)) (node (lf 8389140541) (lf 864790090273521716) (lf 8389140541) (lf 8389140541)) (node (lf 1663131) (lf 9076680864566774104072) (lf 1663131) (lf 1663131)) (node (lf 3358987) (lf 17181769832) (lf 3358987) (lf 3358987))) (node (node (lf 10671546503) (lf 7822203192758487072784) (lf 10671546503) (lf 10671546503)) (node (lf 47834057990151) (lf 1080973869248528456) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315693637) (lf 9076770938758344933388) (lf 7315693637) (lf 7315693637)) (node (lf 3244369) (lf 8781623065464292442182) (lf 3244369) (lf 3244369))) (node (node (lf 7046750245) (lf 7379508364282998194206) (lf 7046750245) (lf 7046750245)) (node (lf 130305886871693) (lf 1130531059751780372) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127393965) (lf 9076770943156391444500) (lf 139104127393965) (lf 139104127393965)) (lf 864770297789153296))) (node (node (node (lf 11208351879) (lf 954870335466537012) (lf 11208351879) (lf 11208351879)) (node (lf 12416606359) (lf 1080958476085739564) (lf 12416606359) (lf 12416606359)) (node (lf 48934106587207) (lf 1130537661385048152) (lf 48934106587207) (lf 48934106587207)) (node (lf 1693418338862694456) (lf 7305739406784581795878) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 783713206245908614) (lf 131948912164931) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 532543) (lf 98961818501172) (lf 532543) (lf 532543)) (node (lf 14832804045) (lf 8707836055084459556872) (lf 14832804045) (lf 14832804045)) (node (lf 3408159) (lf 972878680488017976) (lf 3408159) (lf 3408159))) (node (node (lf 118759605043336) (lf 7822284257551779889168) (lf 118759605043336) (lf 118759605043336)) (node (lf 57729796874311) (lf 8855446073854818779212) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927751) (lf 9076536752677232869390) (lf 7449927751) (lf 7449927751)) (node (lf 3473755) (lf 140751984590928) (lf 3473755) (lf 3473755))) (node (node (lf 15772016811) (lf 7527172388865490616350) (lf 15772016811) (lf 15772016811)) (node (lf 100949364644900102929465414) (lf 91269867634726) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1080995317913796782) (lf 17181098006) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 774708756708950046)))) (node (node (node (node (lf 1335429) (lf 86867190505502) (lf 1335429) (lf 1335429)) (node (lf 11142328850567594819598) (lf 8855392005370522796062) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 62127843418129) (lf 16846274670) (lf 62127843418129) (lf 62127843418129)) (node (lf 140753663541484) (lf 9076545771971115532324) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11476770955) (lf 105558888177728) (lf 11476770955) (lf 11476770955)) (node (lf 1515701) (lf 864786791738638382) (lf 1515701) (lf 1515701)) (node (lf 6510288981) (lf 1153011673687425032) (lf 6510288981) (lf 6510288981)) (node (lf 9445872513899808129212) (lf 118760409858116) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10134659219) (lf 1135030264486920288) (lf 10134659219) (lf 10134659219)) (node (lf 565315) (lf 9298059838636526469184) (lf 565315) (lf 565315)) (node (lf 1153045214564942040) (lf 91268860657676) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522875) (lf 8560181070686570725444) (lf 3522875) (lf 3522875))) (node (node (lf 6510092319) (lf 8855391997673941401616) (lf 6510092319) (lf 6510092319)) (node (lf 128106595147913) (lf 1130512367248523272) (lf 128106595147913) (lf 128106595147913)) (node (lf 1080992019110461640) (lf 7305649324896429572116) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3424633) (lf 1153055659521900632) (lf 3424633) (lf 3424633)))) (node (node (node (lf 2483134469) (lf 900827139401121836) (lf 2483134469) (lf 2483134469)) (node (lf 1990835) (lf 810742496161595436) (lf 1990835) (lf 1990835)) (node (lf 1089987672217763986) (lf 107762542051396) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 139104664576213) (lf 8560118002699601379364) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 95117487743109) (lf 109956934729795) (lf 95117487743109) (lf 95117487743109)) (node (lf 2056383) (lf 954858784286212142) (lf 2056383) (lf 2056383)) (node (lf 1810643) (lf 17180983304) (lf 1810643) (lf 1810643)) (node (lf 1157563658807279808) (lf 16509747280) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 47830836371475) (lf 7527046280379342618640) (lf 47830836371475) (lf 47830836371475)) (node (lf 125908377215173) (lf 1008911876090413120) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892515) (lf 7969885229540465754124) (lf 1892515) (lf 1892515)) (node (lf 3342663) (lf 9003056050843736145988) (lf 3342663) (lf 3342663))) (node (node (lf 125906229502117) (lf 8855211861385427648542) (lf 125906229502117) (lf 125906229502117)) (node (lf 1053954476615417994) (lf 10403037198) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68726792233005) (lf 891794095449096212) (lf 68726792233005) (lf 68726792233005)) (lf 3473791))) (node (node (node (lf 2617319431) (lf 95663283527726) (lf 2617319431) (lf 2617319431)) (node (lf 103916265447573) (lf 7822320301741961707564) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311307530437) (lf 1130534361642156102) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986913385) (lf 9003056033251550101540) (lf 7986913385) (lf 7986913385))) (node (node (lf 81605370651179753903570950) (lf 1008918479804039244) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 499757) (lf 7527172400960118521908) (lf 499757) (lf 499757)) (node (lf 6510321741) (lf 8560181037701221892104) (lf 6510321741) (lf 6510321741)) (node (lf 3195157) (lf 17181802604) (lf 3195157) (lf 3195157))) (node (node (lf 12416376969) (lf 7084360451406527102992) (lf 12416376969) (lf 12416376969)) (node (lf 98531217821732469624815622) (lf 9298239987019668127816) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443580645) (lf 6051198666989325418510) (lf 16443580645) (lf 16443580645)) (node (lf 3424597) (lf 8781695123058330501190) (lf 3424597) (lf 3424597))) (node (node (lf 3825508361) (lf 810734800117071902) (lf 3825508361) (lf 3825508361)) (node (lf 1062970472097464516) (lf 85222218137622) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9298240007368015970476) (lf 7231862349700968775702) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 107212048023568))) (node (node (node (lf 13356032135) (lf 1135006073083625524) (lf 13356032135) (lf 13356032135)) (node (lf 16577405079) (lf 8855392013067104190508) (lf 16577405079) (lf 16577405079)) (node (lf 65426781003847) (lf 1130537662458789992) (lf 65426781003847) (lf 65426781003847)) (node (lf 2056435) (lf 9002839861568947552294) (lf 2056435) (lf 2056435))) (node (node (lf 44531361898509) (lf 116554004594755) (lf 44531361898509) (lf 44531361898509)) (node (lf 1581247) (lf 954862082821095476) (lf 1581247) (lf 1581247)) (node (lf 6510338135) (lf 9076842994153359736840) (lf 6510338135) (lf 6510338135)) (node (lf 3408169) (lf 1107986671322398776) (lf 3408169) (lf 3408169))) (node (node (lf 172045) (lf 9298023783451228373008) (lf 172045) (lf 172045)) (node (lf 57729259986953) (lf 1135023662652096590) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 130851414065166) (lf 16577798375) (lf 16577798375)) (node (lf 3375457) (lf 1108013059601662032) (lf 3375457) (lf 3375457))) (node (node (lf 11068532865973856059428) (lf 8265042151815214858270) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 100949364644899552838074382) (lf 1130537658029604902) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1974385) (lf 7969885235038023893014) (lf 1974385) (lf 1974385)) (lf 810737553727979550)))) (node (node (node (node (lf 1335431) (lf 1080953531370700830) (lf 1335431) (lf 1335431)) (node (lf 131404458745999) (lf 1134993975838162974) (lf 131404458745999) (lf 131404458745999)) (node (lf 62128917192721) (lf 16846340214) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577896691) (lf 108862657576996) (lf 16577896691) (lf 16577896691))) (node (node (lf 7453250302387237781643) (lf 1008913531800387648) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 516147) (lf 900815588220796974) (lf 516147) (lf 516147)) (node (lf 123709622493385) (lf 8707610875103090622472) (lf 123709622493385) (lf 123709622493385)) (node (lf 210014640521278) (lf 13288210502) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1220629) (lf 6420178585559972954128) (lf 1220629) (lf 1220629)) (node (lf 1614019) (lf 8265060184905422045248) (lf 1614019) (lf 1614019)) (node (lf 140752589668568) (lf 118756651761676) (lf 140752589668568) (lf 140752589668568)) (node (lf 3522881) (lf 1153030369411907652) (lf 3522881) (lf 3522881))) (node (node (lf 6510092305) (lf 1134986279256768528) (lf 6510092305) (lf 6510092305)) (node (lf 128107668906121) (lf 1130533257969762312) (lf 128107668906121) (lf 128107668906121)) (node (lf 131957033582792) (lf 9076536755975767752724) (lf 131957033582792) (lf 131957033582792)) (node (lf 3219847) (lf 1153055660595642472) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9463472261) (lf 94563771899948) (lf 9463472261) (lf 9463472261)) (node (lf 29140480991253) (lf 8855247897879028072492) (lf 29140480991253) (lf 29140480991253)) (node (lf 46734814781461) (lf 1044942876092203076) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664461493) (lf 9076626836764408348708) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 774698310208405636) (lf 1080973874818842696) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1400987) (lf 1008901980485763118) (lf 1400987) (lf 1400987)) (node (lf 1827027) (lf 8707691939896383438856) (lf 1827027) (lf 1827027)) (node (lf 3293443) (lf 130856380121176) (lf 3293443) (lf 3293443))) (node (node (lf 1252047976952643590) (lf 8264916043329066860560) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 8412670172896167502018) (lf 9298167925027583557696) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990851) (lf 1044912086343876620) (lf 1990851) (lf 1990851)) (node (lf 3457357) (lf 1044943972181082182) (lf 3457357) (lf 3457357))) (node (node (lf 1026919682161262724) (lf 7379481342685233922078) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535388872717) (lf 85221681266702) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091621) (lf 972858889278717972) (lf 139104396091621) (lf 139104396091621)) (lf 711647910458277904))) (node (node (node (lf 4764852231) (lf 1080959575597277230) (lf 4764852231) (lf 4764852231)) (node (lf 134702322458773) (lf 918828887218683948) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704738771093) (lf 138004279394384) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986815033) (lf 101166210285606) (lf 7986815033) (lf 7986815033))) (node (node (lf 87420906365063) (lf 1135019269370642508) (lf 87420906365063) (lf 87420906365063)) (node (lf 12953559213) (lf 9298059832039456702516) (lf 12953559213) (lf 12953559213)) (node (lf 8389369941) (lf 1153030365385375752) (lf 8389369941) (lf 8389369941)) (node (lf 3277079) (lf 17181868148) (lf 3277079) (lf 3277079))) (node (node (lf 14563844233) (lf 7822230214356251344912) (lf 14563844233) (lf 14563844233)) (node (lf 1035937878814244998) (lf 1080976068271784012) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906676933) (lf 90169483231246) (lf 15906676933) (lf 15906676933)) (node (lf 3408215) (lf 9076870049835984470086) (lf 3408215) (lf 3408215))) (node (node (lf 1333122668064718884) (lf 7379562407478526738462) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 8707854107422429315212) (lf 16845668388) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584211023) (lf 8707601875600417259542) (lf 7584211023) (lf 7584211023)) (lf 107212048089104))) (node (node (node (lf 9740205138888510980100) (lf 900825483422752832) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 855785096216887446) (lf 1135001672419557420) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 103366625961301253300994070) (lf 1130538762775740532) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1711436585663037500) (lf 9003056034351061729318) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1140957193) (lf 1135023665269669972) (lf 1140957193) (lf 1140957193)) (node (lf 1564831) (lf 1008905279020646452) (lf 1564831) (lf 1564831)) (node (lf 6376054863) (lf 6051171644292049518604) (lf 6376054863) (lf 6376054863)) (node (lf 3506477) (lf 9076770962947600744504) (lf 3506477) (lf 3506477))) (node (node (lf 2080563215) (lf 8265042144118633463824) (lf 2080563215) (lf 2080563215)) (node (lf 57730333745221) (lf 1080987063388209230) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911047) (lf 8560181040999756775438) (lf 16040911047) (lf 16040911047)) (node (lf 3490145) (lf 1108016358136594512) (lf 3490145) (lf 3490145))) (node (node (lf 130304812884133) (lf 7822338308443889827870) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535523155985) (lf 16845930564) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129722695761) (lf 1044917583902015510) (lf 62129722695761) (lf 62129722695761)) (lf 864777994370547742)))) (node (node (node (node (lf 1597579) (lf 1134996726899245086) (lf 1597579) (lf 1597579)) (node (lf 1071961176664260750) (lf 7084333445201925619756) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 101553901350691461298454544) (lf 138001057972280) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007157) (lf 129753378816036) (lf 2007157) (lf 2007157))) (node (node (lf 3020038157) (lf 1135012670153392192) (lf 3020038157) (lf 3020038157)) (node (lf 1564861) (lf 7822338317239982850094) (lf 1564861) (lf 1564861)) (node (lf 123159866671304) (lf 107761266884616) (lf 123159866671304) (lf 123159866671304)) (node (lf 141304224686273) (lf 130855172161606) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 10182981059645083369476) (lf 711647911196475408) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1613893) (lf 105558888267840) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 17181016076) (lf 1892581) (lf 1892581)) (node (lf 3227973) (lf 1098986069003206724) (lf 3227973) (lf 3227973))) (node (node (lf 417827) (lf 6641602572536254922782) (lf 417827) (lf 417827)) (node (lf 8560262138234951729288) (lf 10403020812) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726091) (lf 130851816718356) (lf 15906726091) (lf 15906726091)) (node (lf 3441021) (lf 1153056760912593012) (lf 3441021) (lf 3441021)))) (node (node (node (lf 10000375941) (lf 1135001675037114412) (lf 10000375941) (lf 10000375941)) (node (lf 64325255864341) (lf 864785691690139692) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327672045589) (lf 1130538759554515012) (lf 64327672045589) (lf 64327672045589)) (node (lf 1135041812513980596) (lf 8560172045895129923620) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 918828891447050372) (lf 112155421147203) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1548349) (lf 7379562419573154644020) (lf 1548349) (lf 1548349)) (node (lf 1728715) (lf 7969876220142187741192) (lf 1728715) (lf 1728715)) (node (lf 3547567) (lf 129757942218856) (lf 3547567) (lf 3547567))) (node (node (lf 10671546503) (lf 7084333429808762830864) (lf 10671546503) (lf 10671546503)) (node (lf 8412670172895966150788) (lf 8265060189303468556360) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 140746884251660) (lf 1876069) (lf 1876069)) (node (lf 3457359) (lf 1107994367903793222) (lf 3457359) (lf 3457359))) (node (node (lf 15503581351) (lf 8264925058224903012382) (lf 15503581351) (lf 15503581351)) (node (lf 100344237589254090412032012) (lf 1130494775867523092) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104396091565) (lf 1098959680724140052) (lf 139104396091565) (lf 139104396091565)) (lf 810737552788455440))) (node (node (node (lf 10134560903) (lf 900818892459933748) (lf 10134560903) (lf 10134560903)) (node (lf 9002839869819446395028) (lf 9298077842039919706156) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002018649834406036) (lf 138005219033168) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852466233) (lf 129753513033766) (lf 7852466233) (lf 7852466233))) (node (node (lf 96217938911367) (lf 123156241842254) (lf 96217938911367) (lf 96217938911367)) (node (lf 16980091053) (lf 8265060178308352278580) (lf 16980091053) (lf 16980091053)) (node (lf 1024093) (lf 1098953083654373384) (lf 1024093) (lf 1024093)) (node (lf 3473693) (lf 8560172056890246201400) (lf 3473693) (lf 3473693))) (node (node (lf 118757323341960) (lf 9297969740255699828752) (lf 118757323341960) (lf 118757323341960)) (node (lf 48933166964805) (lf 8855392030659290234956) (lf 48933166964805) (lf 48933166964805)) (node (lf 15369543845) (lf 7969732108252646506510) (lf 15369543845) (lf 15369543845)) (node (lf 3277145) (lf 1062968266563715152) (lf 3277145) (lf 3277145))) (node (node (lf 11745468587) (lf 864777995645616158) (lf 11745468587) (lf 11745468587)) (node (lf 44535523106831) (lf 11141341222) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449731119) (lf 6789149499130388987926) (lf 7449731119) (lf 7449731119)) (lf 1134986279256350736))) (node (node (node (lf 9731907717) (lf 918841539252813888) (lf 9731907717) (lf 9731907717)) (node (lf 1107989974287171734) (lf 7084360467899201519662) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1777753) (lf 8707529810309797806088) (lf 1777753) (lf 1777753)) (node (lf 141304224719085) (lf 127555697705016) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 79724190736521) (lf 123158389325910) (lf 79724190736521) (lf 79724190736521)) (node (lf 1441187619047702584) (lf 9298167918430513791028) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6375989279) (lf 82472767504396) (lf 6375989279) (lf 6375989279)) (node (lf 3375413) (lf 1153049060304551992) (lf 3375413) (lf 3375413))) (node (node (lf 999886538786652302) (lf 8265060158517142978576) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 48933703852041) (lf 9298239993616737894484) (lf 48933703852041) (lf 48933703852041)) (node (lf 15503777959) (lf 8560262105793049591822) (lf 15503777959) (lf 15503777959)) (node (lf 3285391) (lf 140753998102608) (lf 3285391) (lf 3285391))) (node (node (lf 1062944631225090188) (lf 9298077834343338311710) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192783) (lf 2056272) (lf 62128917192783) (lf 62128917192783)) (node (lf 1657386792662138960) (lf 91270471270436) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 918841536971112478))))) (node (node (node (node (node (lf 1106053) (lf 954849988058832926) (lf 1106053) (lf 1106053)) (node (lf 11142328850567594852390) (lf 1134993975838097438) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 44535388905489) (lf 15838961772) (lf 44535388905489) (lf 44535388905489)) (node (lf 141303419347177) (lf 8560036937906308562980) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1006739467) (lf 954868679756505152) (lf 1006739467) (lf 1006739467)) (node (lf 466997) (lf 7527136368864564609070) (lf 466997) (lf 466997)) (node (lf 6510288983) (lf 8560027915313891016712) (lf 6510288983) (lf 6510288983)) (node (lf 9445872513900345131228) (lf 17181376568) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 9731948680) (lf 1080987068958376032) (lf 9731948680) (lf 9731948680)) (node (lf 140750441922748) (lf 900825484362317888) (lf 140750441922748) (lf 140750441922748)) (node (lf 12986944728738600517712) (lf 7969732107153134878732) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3359035) (lf 1153056756886061112) (lf 3359035) (lf 3359035))) (node (node (lf 532511) (lf 1008885487811280912) (lf 532511) (lf 532511)) (node (lf 110514274869385) (lf 10402988040) (lf 110514274869385) (lf 110514274869385)) (node (lf 860233) (lf 90169885884436) (lf 860233) (lf 860233)) (node (lf 3252619) (lf 9003074076237361938520) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409359877) (lf 864785697394393132) (lf 1409359877) (lf 1409359877)) (node (lf 12148170899) (lf 7084360466799689891884) (lf 12148170899) (lf 12148170899)) (node (lf 102158438002440724053245970) (lf 140754334187576) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852433461) (lf 7231952429390097743908) (lf 7852433461) (lf 7852433461))) (node (node (lf 95117487743115) (lf 109964249645128) (lf 95117487743115) (lf 95117487743115)) (node (lf 1564851) (lf 954858784151945262) (lf 1564851) (lf 1564851)) (node (lf 680011) (lf 129751499767816) (lf 680011) (lf 680011)) (node (lf 141304157438144) (lf 15838576720) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 14295670933) (lf 9297870661063897497616) (lf 14295670933) (lf 14295670933)) (node (lf 97926681115943859833552900) (lf 8265096213702441074752) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925351) (lf 7969876222341210996748) (lf 1925351) (lf 1925351)) (node (lf 3211591) (lf 9002983993249698086980) (lf 3211591) (lf 3211591))) (node (node (lf 1351717) (lf 7822194193255813709854) (lf 1351717) (lf 1351717)) (node (lf 7181295691) (lf 140754333827084) (lf 7181295691) (lf 7181295691)) (node (lf 68727060930605) (lf 7305793440084505690132) (lf 68727060930605) (lf 68727060930605)) (lf 3383707))) (node (node (node (lf 13221798021) (lf 900827139535339566) (lf 13221798021) (lf 13221798021)) (node (lf 101716973740197) (lf 9298023798844391161900) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974708232082422267924) (lf 1044943975603830854) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 974935) (lf 9076689887159191650340) (lf 974935) (lf 974935))) (node (node (lf 43433863553039) (lf 112163272966220) (lf 43433863553039) (lf 43433863553039)) (node (lf 4094074925) (lf 8265006135112823734324) (lf 4094074925) (lf 4094074925)) (node (lf 9224371956932425629850) (lf 1153029265873731592) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3162383) (lf 130857722298476) (lf 3162383) (lf 3162383))) (node (node (lf 10134659209) (lf 783705505771405328) (lf 10134659209) (lf 10134659209)) (node (lf 98531217821735768226848834) (lf 1008916274136924232) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852564549) (lf 9003056020057410568204) (lf 7852564549) (lf 7852564549)) (node (lf 3293523) (lf 9002983994349209714758) (lf 3293523) (lf 3293523))) (node (node (lf 3825524745) (lf 7527082316872943042590) (lf 3825524745) (lf 3825524745)) (node (lf 121509793800333) (lf 747682760361295894) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298240007368016167116) (lf 6125057705276382412822) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 878307490117713936))) (node (node (node (lf 13355835527) (lf 1008905283517022260) (lf 13355835527) (lf 13355835527)) (node (lf 12819308711) (lf 1135001672419491884) (lf 12819308711) (lf 12819308711)) (node (lf 65426915254343) (lf 1130538760896692312) (lf 65426915254343) (lf 65426915254343)) (node (lf 1693418338057388088) (lf 7969822193439333613606) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 783713206178758790) (lf 131954482479182) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4228243487) (lf 1008905279020580916) (lf 4228243487) (lf 4228243487)) (node (lf 16980353237) (lf 1153040260990173192) (lf 16980353237) (lf 16980353237)) (node (lf 3490079) (lf 1044936275599687736) (lf 3490079) (lf 3490079))) (node (node (lf 1302683) (lf 864770299064221712) (lf 1302683) (lf 1302683)) (node (lf 44535120453641) (lf 9298167931624653324364) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798663) (lf 101164599672846) (lf 7986798663) (lf 7986798663)) (node (lf 3490139) (lf 1062977062656868432) (lf 3490139) (lf 3490139))) (node (node (lf 1417261) (lf 900806792127774750) (lf 1417261) (lf 1417261)) (node (lf 100948774286038799349235726) (lf 972868789379727398) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 131957436268718) (lf 828744800177422358) (lf 131957436268718) (lf 131957436268718)) (lf 774706001822973982)))) (node (node (node (node (lf 1597573) (lf 107212987613214) (lf 1597573) (lf 1597573)) (node (lf 91277957943849737030778894) (lf 9298113863140357341214) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62128917192777) (lf 16375832692) (lf 62128917192777) (lf 62128917192777)) (node (lf 140753663541480) (lf 1153012775078117412) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 13624254603) (lf 107215269314624) (lf 13624254603) (lf 13624254603)) (node (lf 1581241) (lf 8265006131814288850990) (lf 1581241) (lf 1581241)) (node (lf 5973385289) (lf 91268592222216) (lf 5973385289) (lf 5973385289)) (node (lf 9335178535360133824700) (lf 127556503011396) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12013707411) (lf 1135039055815114819) (lf 12013707411) (lf 12013707411)) (node (lf 581699) (lf 918839882334961728) (lf 581699) (lf 581699)) (node (lf 123709958095064) (lf 101164465455116) (lf 123709958095064) (lf 123709958095064)) (node (lf 3350935) (lf 8707755023276515573828) (lf 3350935) (lf 3350935))) (node (node (lf 532497) (lf 9298113855443775946768) (lf 532497) (lf 532497)) (node (lf 128107668906181) (lf 137997836746760) (lf 128107668906181) (lf 128107668906181)) (node (lf 131957033582820) (lf 8560027921910960783380) (lf 131957033582820) (lf 131957033582820)) (node (lf 3449251) (lf 1153056759033544792) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630618117) (lf 918828892922937388) (lf 4630618117) (lf 4630618117)) (node (lf 1482805) (lf 7822230229749414133804) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 138001863278660) (lf 1744981) (lf 1744981)) (node (lf 139104664576181) (lf 8707691955289546227748) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 112709673787525) (lf 109964249710664) (lf 112709673787525) (lf 112709673787525)) (node (lf 1466539) (lf 8265096203806836424750) (lf 1466539) (lf 1466539)) (node (lf 1810635) (lf 7305739390291907379208) (lf 1810635) (lf 1810635)) (node (lf 3195139) (lf 2097232) (lf 3195139) (lf 3195139))) (node (node (lf 47830836371463) (lf 774698305979777040) (lf 47830836371463) (lf 47830836371463)) (node (lf 117111478853765) (lf 1080969471202082880) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990891) (lf 8560181039900245147660) (lf 1990891) (lf 1990891)) (node (lf 3375437) (lf 9076843027138708570180) (lf 3375437) (lf 3375437))) (node (node (lf 810742502000967812) (lf 9297933719155262193694) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1679437) (lf 16845488142) (lf 1679437) (lf 1679437)) (node (lf 139104396091627) (lf 7969885233938512265236) (lf 139104396091627) (lf 139104396091627)) (lf 3506559))) (node (node (node (lf 4764803079) (lf 1008901984982138926) (lf 4764803079) (lf 4764803079)) (node (lf 101716973625493) (lf 8265042159511796252716) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470319301) (lf 1130538759688732742) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986913369) (lf 9076843009546522525732) (lf 7986913369) (lf 7986913369))) (node (node (lf 81605370723245044590043142) (lf 1080976068271767619) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 8389107757) (lf 900818886755680308) (lf 8389107757) (lf 8389107757)) (node (lf 8389402717) (lf 8707754990291166740488) (lf 8389402717) (lf 8389402717)) (node (lf 3277077) (lf 134156391448686) (lf 3277077) (lf 3277077))) (node (node (lf 14563860617) (lf 7379508356586416799760) (lf 14563860617) (lf 14563860617)) (node (lf 126457260597442) (lf 954875276826361932) (lf 126457260597442) (lf 126457260597442)) (node (lf 15638241477) (lf 81373390077966) (lf 15638241477) (lf 15638241477)) (node (lf 3490133) (lf 9003056051943247773766) (lf 3490133) (lf 3490133))) (node (node (lf 7046897701) (lf 8264952079822667284510) (lf 7046897701) (lf 7046897701)) (node (lf 990904631520952460) (lf 972862741730230294) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9298226494919463764140) (lf 7305649325995941199894) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 954842291477438480))) (node (node (node (lf 7305658333200028598407) (lf 1135014320561684532) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16577355943) (lf 9298113870836938735660) (lf 16577355943) (lf 16577355943)) (node (lf 47834326425623) (lf 140754334580840) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056427) (lf 1153022670817132582) (lf 2056427) (lf 2056427))) (node (node (lf 1140973577) (lf 1008922875703066708) (lf 1140973577) (lf 1140973577)) (node (lf 12953575599) (lf 8265096207105371308084) (lf 12953575599) (lf 12953575599)) (node (lf 6510338127) (lf 1153049057083326472) (lf 6510338127) (lf 6510338127)) (node (lf 3375405) (lf 8560262128882793775160) (lf 3375405) (lf 3375405))) (node (node (lf 761877) (lf 7527172381168909221904) (lf 761877) (lf 761877)) (node (lf 48933703852101) (lf 123151745466446) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638257863) (lf 134149948997646) (lf 15638257863) (lf 15638257863)) (node (lf 3408225) (lf 140753058463824) (lf 3408225) (lf 3408225))) (node (node (lf 11068532865973856059404) (lf 8855337962174994251806) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 44535523156041) (lf 12349300792) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856946281) (lf 8560181045397803286550) (lf 62129856946281) (lf 62129856946281)) (lf 810734798842003486)))) (node (node (node (node (lf 1597575) (lf 1080950779504255006) (lf 1597575) (lf 1597575)) (node (lf 855780147877691534) (lf 8855446048566051340318) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 101553901350691461298487368) (lf 2097307) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 16443662547) (lf 11006509092) (lf 16443662547) (lf 16443662547))) (node (node (lf 1155085) (lf 1080969474624847936) (lf 1155085) (lf 1155085)) (node (lf 516139) (lf 900815588757667886) (lf 516139) (lf 516139)) (node (lf 15101272277) (lf 9002758780282980319240) (lf 15101272277) (lf 15101272277)) (node (lf 210014103650366) (lf 118760544075846) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 3556941843) (lf 6641539514444890226704) (lf 3556941843) (lf 3556941843)) (node (lf 1630403) (lf 8855355995265201438784) (lf 1630403) (lf 1630403)) (node (lf 140752589652184) (lf 127552744914956) (lf 140752589652184) (lf 140752589652184)) (node (lf 3547567) (lf 972885277557784644) (lf 3547567) (lf 3547567))) (node (node (lf 1297089473536049168) (lf 8855446040869469945872) (lf 1297089473536049168) (lf 1297089473536049168)) (node (lf 1044953874296258756) (lf 1130534357481406472) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 131957033566408) (lf 108861583835156) (lf 131957033566408) (lf 131957033566408)) (node (lf 3375485) (lf 1153056760107286632) (lf 3375485) (lf 3375485)))) (node (node (node (lf 10000343173) (lf 1008900885470511148) (lf 10000343173) (lf 10000343173)) (node (lf 64324987412501) (lf 9297969755648862617644) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327403610181) (lf 1130531062973005892) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664330421) (lf 1153022670682914852) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 918813498284261508) (lf 1135017065582231619) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 2056363) (lf 1080959575597432878) (lf 2056363) (lf 2056363)) (node (lf 1827019) (lf 1153022668803866632) (lf 1827019) (lf 1827019)) (node (lf 3449251) (lf 134154915053656) (lf 3449251) (lf 3449251))) (node (node (lf 1252047977422446598) (lf 8855211853688846254096) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 7822338331541218279556) (lf 9298239982621621616704) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990819) (lf 1062926485121794060) (lf 1990819) (lf 1990819)) (node (lf 3490125) (lf 1062958370958999622) (lf 3490125) (lf 3490125))) (node (node (lf 8412526040113556504708) (lf 783713201815928862) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 59928820162573) (lf 1044920335231418382) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057823949) (lf 1044916484390387732) (lf 132507057823949) (lf 132507057823949)) (lf 878288798419763216))) (node (node (node (lf 4764917767) (lf 1135002771931029550) (lf 4764917767) (lf 4764917767)) (node (lf 6936804533563976614036) (lf 7822338316140471222316) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704470204565) (lf 138004547862608) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986683961) (lf 107763280150566) (lf 7986683961) (lf 7986683961))) (node (node (lf 96216999387271) (lf 116553870327875) (lf 96216999387271) (lf 96216999387271)) (node (lf 16980123837) (lf 918833285265195060) (lf 16980123837) (lf 16980123837)) (node (lf 761941) (lf 972852292208951304) (lf 761941) (lf 761941)) (node (lf 3375389) (lf 17181884534) (lf 3375389) (lf 3375389))) (node (node (lf 14564139157) (lf 810727103535677456) (lf 14564139157) (lf 14564139157)) (node (lf 126457193447558) (lf 1135019264605536332) (lf 126457193447558) (lf 126457193447558)) (node (lf 15906676901) (lf 6789140487533087719438) (lf 15906676901) (lf 15906676901)) (node (lf 3424599) (lf 9076897071433748742214) (lf 3424599) (lf 3424599))) (node (node (lf 1333122668064702472) (lf 7527136360068471586846) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 1062970472097415308) (lf 891802896575283236) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7584210991) (lf 8781388851895389683734) (lf 7584210991) (lf 7584210991)) (lf 1008895936393117712))) (node (node (node (lf 9731907719) (lf 900827140743299136) (lf 9731907719) (lf 9731907719)) (node (lf 1107989974287270054) (lf 8855446056262632734764) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 103367511432038939215151126) (lf 76974940848136) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1711436585662906428) (lf 107764488110136) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 44531361882121) (lf 1135023662652096579) (lf 44531361882121) (lf 44531361882121)) (node (lf 12819226783) (lf 1080962874132316212) (lf 12819226783) (lf 12819226783)) (node (lf 778327) (lf 78074720927756) (lf 778327) (lf 778327)) (node (lf 3359023) (lf 8781695115361749106744) (lf 3359023) (lf 3359023))) (node (node (lf 10551960982613777367054) (lf 9298059812248247402512) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 48933166948361) (lf 1080980466318360660) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911015) (lf 9002902898769591320590) (lf 16040911015) (lf 16040911015)) (node (lf 3514795) (lf 140753461166160) (lf 3514795) (lf 3514795))) (node (node (lf 130303739076749) (lf 918821191174160414) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412361) (lf 13288824902) (lf 53331750412361) (lf 53331750412361)) (node (lf 13577312605488510992464) (lf 1107967979624726550) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 878307491057238046)))) (node (node (node (node (lf 1597587) (lf 1134993975838007326) (lf 1597587) (lf 1597587)) (node (lf 1071961176664227982) (lf 7379481350381815316524) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 101553901350691461164236816) (lf 1130522266074546232) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7852679221) (lf 130852890460196) (lf 7852679221) (lf 7852679221))) (node (node (lf 5167521805) (lf 1135012667535679552) (lf 5167521805) (lf 5167521805)) (node (lf 1548467) (lf 918829987267182638) (lf 1548467) (lf 1548467)) (node (lf 778333) (lf 108860778528776) (lf 778333) (lf 778333)) (node (lf 141304224555201) (lf 134153707094086) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 12147925139) (lf 7822131135164449013776) (lf 12147925139) (lf 12147925139)) (node (lf 46734412161093) (lf 1008911876090347584) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925349) (lf 7969822179145682452492) (lf 1925349) (lf 1925349)) (node (lf 3260741) (lf 1107993268392165444) (lf 3260741) (lf 3260741))) (node (node (lf 1351843) (lf 7084324430306089467934) (lf 1351843) (lf 1351843)) (node (lf 1044953874296258696) (lf 16845471756) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 9224444023324234301610) (lf 17181081620) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3473789))) (node (node (node (lf 11074117765) (lf 1135014320024813612) (lf 11074117765) (lf 11074117765)) (node (lf 64324987297813) (lf 7822284272944942678060) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 108862053679174) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135041812513849524) (lf 7969885242734605287460) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 918828891648401540) (lf 112163272900684) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4362575925) (lf 7527136372163099492404) (lf 4362575925) (lf 4362575925)) (node (lf 2056403) (lf 8560172030501967134728) (lf 2056403) (lf 2056403)) (node (lf 3178761) (lf 130857453863016) (lf 3178761) (lf 3178761))) (node (node (lf 1302679) (lf 7379481334988652527632) (lf 1302679) (lf 1302679)) (node (lf 1630279) (lf 8855355999663247949896) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 8560262104693537964044) (lf 7315726437) (lf 7315726437)) (node (lf 3539279) (lf 140750776565830) (lf 3539279) (lf 3539279))) (node (node (lf 1035923583015338118) (lf 8855220868584682405918) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344827939109294114947084) (lf 10403086356) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057627309) (lf 1107966880113098772) (lf 132507057627309) (lf 132507057627309)) (lf 878300893047848976))) (node (node (node (lf 11208302727) (lf 900827139937992756) (lf 11208302727) (lf 11208302727)) (node (lf 9002857884217955877012) (lf 954857684640317484) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9002984002601856041108) (lf 1044953871208480856) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7047159865) (lf 130853024677926) (lf 7047159865) (lf 7047159865))) (node (node (lf 711647915559436422) (lf 123151745400899) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1135012671898681516) (lf 8855355988668131672116) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 15101305045) (lf 1107960283043332104) (lf 15101305045) (lf 15101305045)) (node (lf 3490077) (lf 9002893914660080746552) (lf 3490077) (lf 3490077))) (node (node (lf 118759605059732) (lf 7379562399781945344016) (lf 118759605059732) (lf 118759605059732)) (node (lf 57729259987013) (lf 1008918473160179788) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 8560027918612425900046) (lf 1892455) (lf 1892455)) (node (lf 3359067) (lf 1071975465952673872) (lf 3359067) (lf 3359067))) (node (node (lf 11611234443) (lf 8265006123018195828766) (lf 11611234443) (lf 11611234443)) (node (lf 61028331806735) (lf 16845684774) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507192090799) (lf 7969741119849947774998) (lf 132507192090799) (lf 132507192090799)) (lf 1134996725959720976))) (node (node (node (lf 110510650499205) (lf 105564055650368) (lf 110510650499205) (lf 110510650499205)) (node (lf 1107989973884518550) (lf 810743596210094126) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 53332287348821) (lf 6125057697579801018376) (lf 53332287348821) (lf 53332287348821)) (node (lf 141304224719037) (lf 129754720993336) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 79724123619464) (lf 131948912230467) (lf 79724123619464) (lf 79724123619464)) (node (lf 141300197744825) (lf 9298239976024551850036) (lf 141300197744825) (lf 141300197744825)) (node (lf 778271) (lf 675616915288408076) (lf 778271) (lf 778271)) (node (lf 3391797) (lf 9003074058645175894072) (lf 3391797) (lf 3391797))) (node (node (lf 999903581552459926) (lf 8855355968876922372112) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 57729796874249) (lf 1080987063388209238) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908841) (lf 8781623034677966864398) (lf 1908841) (lf 1908841)) (node (lf 3375473) (lf 8781695132953935151192) (lf 3375473) (lf 3375473))) (node (node (lf 1062952877763674252) (lf 954849988058923038) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53331750412305) (lf 14496784472) (lf 53331750412305) (lf 53331750412305)) (node (lf 1657386792527921232) (lf 6789149506826970382372) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 89620801503262))))) (node (node (node (node (node (lf 1138821) (lf 954870333990141982) (lf 1138821) (lf 1138821)) (node (lf 11142328842320922066958) (lf 954849988193189918) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 62128917192781) (lf 16846258284) (lf 62128917192781) (lf 62128917192781)) (node (lf 1153054011731837160) (lf 8707610890496253411364) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9814001136676590682123) (lf 954870336271843392) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 532537) (lf 864786791201767470) (lf 532537) (lf 532537)) (node (lf 5973401673) (lf 8707601867903835865096) (lf 5973401673) (lf 5973401673)) (node (lf 9445872513900345131196) (lf 108864805060676) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 9731932296) (lf 1135030262339436640) (lf 9731932296) (lf 9731932296)) (node (lf 140750441922744) (lf 8265042170506912530496) (lf 140750441922744) (lf 140750441922744)) (node (lf 141302345490649) (lf 8560027917512914272268) (lf 141302345490649) (lf 141302345490649)) (node (lf 3391803) (lf 891820483728162884) (lf 3391803) (lf 3391803))) (node (node (lf 794655) (lf 1080943082922950672) (lf 794655) (lf 794655)) (node (lf 128107668906183) (lf 16845438984) (lf 128107668906183) (lf 128107668906183)) (node (lf 132506789404873) (lf 6789140490831622602772) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375481) (lf 1153052360986968152) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4630585349) (lf 900814494413422636) (lf 4630585349) (lf 4630585349)) (node (lf 16308936883) (lf 7379508371979579588652) (lf 16308936883) (lf 16308936883)) (node (lf 14295916691) (lf 891820488761327684) (lf 14295916691) (lf 14295916691)) (node (lf 68727329169461) (lf 7305739405685070168100) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 112709673787531) (lf 954873077803057219) (lf 112709673787531) (lf 112709673787531)) (node (lf 1564843) (lf 95663283617838) (lf 1564843) (lf 1564843)) (node (lf 1558297154291384394) (lf 130851011411976) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 1157563658807279808) (lf 15972810832) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 954862087049461892) (lf 6641602564839673528336) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 117111747322053) (lf 8855392024062220468288) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990887) (lf 8560172032700990390284) (lf 1990887) (lf 1990887)) (node (lf 3227975) (lf 8707908145663846449220) (lf 3227975) (lf 3227975))) (node (node (lf 3557138469) (lf 774706003098042398) (lf 3557138469) (lf 3557138469)) (node (lf 15772262603) (lf 738675560569667598) (lf 15772262603) (lf 15772262603)) (node (lf 62129722466349) (lf 882786896194338836) (lf 62129722466349) (lf 62129722466349)) (lf 3408255))) (node (node (node (lf 7231862348606289805445) (lf 918829992434565166) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 134702322573477) (lf 7527172396562072010796) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974726246480931749908) (lf 1130531063107223622) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986798679) (lf 8560262117887677497380) (lf 7986798679) (lf 7986798679))) (node (node (lf 43433863667727) (lf 1008918477656555596) (lf 43433863667727) (lf 43433863667727)) (node (lf 499765) (lf 8855301945472603127860) (lf 499765) (lf 499765)) (node (lf 1810525) (lf 891787498379329544) (lf 1810525) (lf 1810525)) (node (lf 3244303) (lf 134156257230956) (lf 3244303) (lf 3244303))) (node (node (lf 12416376981) (lf 8855220860888101011472) (lf 12416376981) (lf 12416376981)) (node (lf 98530627489893313900199942) (lf 1135017065582346312) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6778560549) (lf 9003074034455920082956) (lf 6778560549) (lf 6778560549)) (node (lf 3375445) (lf 1153040265150922822) (lf 3375445) (lf 3375445))) (node (node (lf 7046897703) (lf 810734799580200990) (lf 7046897703) (lf 7046897703)) (node (lf 130305886822541) (lf 10403102742) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007368016167084) (lf 90170020102166) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 900827137522073616))) (node (node (node (lf 11208417415) (lf 1008905279020490804) (lf 11208417415) (lf 11208417415)) (node (lf 12416508055) (lf 954857684774584364) (lf 12416508055) (lf 12416508055)) (node (lf 48934106488855) (lf 1130533264412213352) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693417238545760312) (lf 8560118003799113007142) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1187857) (lf 138546787237955) (lf 1187857) (lf 1187857)) (node (lf 516143) (lf 1080962874132250676) (lf 516143) (lf 516143)) (node (lf 16980353229) (lf 8707908112678497615880) (lf 16980353229) (lf 16980353229)) (node (lf 3178785) (lf 1071957873766563896) (lf 3178785) (lf 3178785))) (node (node (lf 1269907) (lf 8265006115321614434320) (lf 1269907) (lf 1269907)) (node (lf 57730333745223) (lf 9298239989218691383372) (lf 57730333745223) (lf 57730333745223)) (node (lf 6912794663) (lf 9530114062) (lf 6912794663) (lf 6912794663)) (node (lf 3539291) (lf 1071984262045827152) (lf 3539291) (lf 3539291))) (node (node (lf 59926403915789) (lf 7822320294045380313118) (lf 59926403915789) (lf 59926403915789)) (node (lf 100949364644900102929465358) (lf 1130522264866586662) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 131957436235950) (lf 8560117995003019984918) (lf 131957436235950) (lf 131957436235950)) (lf 783715955963707422)))) (node (node (node (node (lf 1138823) (lf 1008895937332641822) (lf 1138823) (lf 1138823)) (node (lf 96218744414351) (lf 1008893184392740894) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750363153) (lf 16846323828) (lf 53331750363153) (lf 53331750363153)) (node (lf 140753663525096) (lf 101166076067876) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 11476787339) (lf 1008911880586788928) (lf 11476787339) (lf 11476787339)) (node (lf 12953526453) (lf 8855301942174068244526) (lf 12953526453) (lf 12953526453)) (node (lf 6510288969) (lf 6789149491433807593480) (lf 6510288969) (lf 6510288969)) (node (lf 210014640652382) (lf 134153572876356) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 14161207443) (lf 1135039060579942512) (lf 14161207443) (lf 14161207443)) (node (lf 614467) (lf 7822338327135587500096) (lf 614467) (lf 614467)) (node (lf 1153045214564942040) (lf 108861046964236) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3375425) (lf 9002902928456405270596) (lf 3375425) (lf 3375425))) (node (node (lf 794641) (lf 1008885487811346448) (lf 794641) (lf 794641)) (node (lf 119310502109321) (lf 1130522262853320712) (lf 119310502109321) (lf 119310502109321)) (node (lf 1080992019110461640) (lf 8781388850795878055956) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3539321) (lf 1153052362060709992) (lf 3539321) (lf 3539321)))) (node (node (node (lf 4630683653) (lf 918841537910636588) (lf 4630683653) (lf 4630683653)) (node (lf 31339638579237) (lf 810742496698466348) (lf 31339638579237) (lf 31339638579237)) (node (lf 48933972369477) (lf 972885282054144068) (lf 48933972369477) (lf 48933972369477)) (node (lf 134706483601589) (lf 8781478931584518651940) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 112711552868493) (lf 1008916274136809539) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466523) (lf 8855392014166615818286) (lf 1466523) (lf 1466523)) (node (lf 2056413) (lf 828737103596027912) (lf 2056413) (lf 2056413)) (node (lf 3219847) (lf 127557845188696) (lf 3219847) (lf 3219847))) (node (node (lf 1252017190627065862) (lf 7822194185559232315408) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 125908377247941) (lf 1135012667535835200) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925315) (lf 8707754992490189996044) (lf 1925315) (lf 1925315)) (node (lf 3391821) (lf 1153049061109858372) (lf 3391821) (lf 3391821))) (node (node (lf 1026919682631049378) (lf 6641611579735509680158) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 44535388921925) (lf 891797947900542990) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057873069) (lf 8560181044298291658772) (lf 132507057873069) (lf 132507057873069)) (lf 3539327))) (node (node (node (lf 1543626759) (lf 1008901980485607470) (lf 1543626759) (lf 1543626759)) (node (lf 134702591025317) (lf 8855337969871575646252) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704738771141) (lf 138003205521488) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986913337) (lf 9076870031144286797860) (lf 7986913337) (lf 7986913337))) (node (node (lf 87420906365067) (lf 1080976073842098252) (lf 87420906365067) (lf 87420906365067)) (node (lf 1024061) (lf 8265042163909842763828) (lf 1024061) (lf 1024061)) (node (lf 794717) (lf 9002902895471056437256) (lf 794717) (lf 794717)) (node (lf 3162391) (lf 135255903092846) (lf 3162391) (lf 3162391))) (node (node (lf 14564139159) (lf 7527082309176361648144) (lf 14564139159) (lf 14564139159)) (node (lf 109964519030918) (lf 112155958034508) (lf 109964519030918) (lf 109964519030918)) (node (lf 15638241445) (lf 7969660050658608447502) (lf 15638241445) (lf 15638241445)) (node (lf 3539285) (lf 9076843028238220197958) (lf 3539285) (lf 3539285))) (node (node (lf 7046733833) (lf 8855247890182446678046) (lf 7046733833) (lf 7046733833)) (node (lf 1062962225558880396) (lf 1044920335768289302) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9298240007367613317292) (lf 7969732112650693017622) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 954870333050617872))) (node (node (node (lf 1122313) (lf 900825483422728227) (lf 1122313) (lf 1122313)) (node (lf 16577454247) (lf 1008900880974135340) (lf 16577454247) (lf 16577454247)) (node (lf 65426780905495) (lf 1130537662727225452) (lf 65426780905495) (lf 65426780905495)) (node (lf 2072701) (lf 7969885243834116915238) (lf 2072701) (lf 2072701))) (node (node (lf 44531361898505) (lf 1008922877850550356) (lf 44531361898505) (lf 44531361898505)) (node (lf 12953575583) (lf 8855392017465150701620) (lf 12953575583) (lf 12953575583)) (node (lf 794719) (lf 9003074032256896827400) (lf 794719) (lf 794719)) (node (lf 3391789) (lf 8707836081472738623544) (lf 3391789) (lf 3391789))) (node (node (lf 1279072875734794252) (lf 900799095546380304) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 57729796874309) (lf 131948912230478) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257831) (lf 891790796914212878) (lf 15638257831) (lf 15638257831)) (node (lf 3440993) (lf 1099008059235991632) (lf 3440993) (lf 3440993))) (node (node (lf 90673421238057828838834188) (lf 9298059819944828796958) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 53331750412365) (lf 16845832248) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856946257) (lf 9002902903167637831702) (lf 62129856946257) (lf 62129856946257)) (lf 878300893987373086)))) (node (node (node (node (lf 1204363) (lf 1080971123556745246) (lf 1204363) (lf 1204363)) (node (lf 1071961176664260774) (lf 9298167906335885885470) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 101553310987325458780586000) (lf 2097403) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16577880275) (lf 118758262374436) (lf 16577880275) (lf 16577880275))) (node (node (lf 3020005387) (lf 1080969471201927232) (lf 3020005387) (lf 3020005387)) (node (lf 417835) (lf 8265042160611307880494) (lf 417835) (lf 417835)) (node (lf 14564368585) (lf 1153012773199069192) (lf 14564368585) (lf 14564368585)) (node (lf 1720439936224313406) (lf 127556637229126) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 3556941829) (lf 7084261372214724771856) (lf 3556941829) (lf 3556941829)) (node (lf 1663171) (lf 9298077853035035983936) (lf 1663171) (lf 1663171)) (node (lf 843877) (lf 129751768203276) (lf 843877) (lf 843877)) (node (lf 3178821) (lf 1044942872669454404) (lf 3178821) (lf 3178821))) (node (node (lf 319523) (lf 9298167898639304491024) (lf 319523) (lf 319523)) (node (lf 972888033719779464) (lf 1130537656016338952) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7449976939) (lf 9932767252) (lf 7449976939) (lf 7449976939)) (node (lf 3391869) (lf 9076897093423981297774) (lf 3391869) (lf 3391869)))) (node (node (node (lf 11074084997) (lf 1008913530458210348) (lf 11074084997) (lf 11074084997)) (node (lf 31339638464533) (lf 7379562415175108132908) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972254741) (lf 1130534361507938372) (lf 48933972254741) (lf 48933972254741)) (node (lf 134705544077493) (lf 7305793448880598712356) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 7527046280383705464964) (lf 1135017070347386952) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 2056347) (lf 8855446057362144362542) (lf 2056347) (lf 2056347)) (node (lf 2056415) (lf 7305793433487435923464) (lf 2056415) (lf 2056415)) (node (lf 3482023) (lf 135254426697816) (lf 3482023) (lf 3482023))) (node (node (lf 10671546515) (lf 9297933711458680799248) (lf 10671546515) (lf 10671546515)) (node (lf 8412634141899923931268) (lf 918844280381472840) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1597603) (lf 1098955282677628940) (lf 1597603) (lf 1597603)) (node (lf 3359055) (lf 1071965570347958342) (lf 3359055) (lf 3359055))) (node (node (lf 1368103) (lf 7822203200455068467230) (lf 1368103) (lf 1368103)) (node (lf 59928551661581) (lf 1071941932995690510) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823917) (lf 1062930883168305172) (lf 132507057823917) (lf 132507057823917)) (lf 774708755769425936))) (node (node (node (lf 4765048839) (lf 1135014320159031342) (lf 4765048839) (lf 4765048839)) (node (lf 9002857885867424759972) (lf 918828887755554860) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834406084) (lf 130852286480464) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7852597337) (lf 11140726822) (lf 7852597337) (lf 7852597337))) (node (node (lf 96217938927759) (lf 116561319460942) (lf 96217938927759) (lf 96217938927759)) (node (lf 12685058221) (lf 7822338320538517733428) (lf 12685058221) (lf 12685058221)) (node (lf 8389369933) (lf 1044909887320621064) (lf 8389369933) (lf 8389369933)) (node (lf 3391773) (lf 7305793459875714990136) (lf 3391773) (lf 3391773))) (node (node (lf 14564139145) (lf 8264952072126085890064) (lf 14564139145) (lf 14564139145)) (node (lf 1646665) (lf 954875276960628812) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 7231862345302922264590) (lf 16443547845) (lf 16443547845)) (node (lf 3490135) (lf 1153056757825585222) (lf 3490135) (lf 3490135))) (node (node (lf 1400875) (lf 864777995108745246) (lf 1400875) (lf 1400875)) (node (lf 44535523139655) (lf 1130512369127571492) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449960527) (lf 9002749780780306956310) (lf 7449960527) (lf 7449960527)) (lf 1008885487811190800))) (node (node (node (lf 110510650499207) (lf 918839888039215168) (lf 110510650499207) (lf 110510650499207)) (node (lf 1107989974287270038) (lf 9298167914032467279916) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 103367511432038939215052822) (lf 8559919828922833928200) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1711436585126035516) (lf 12348686392) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 5435957261) (lf 1135023667417153620) (lf 5435957261) (lf 5435957261)) (node (lf 1581121) (lf 1135006070466068532) (lf 1581121) (lf 1581121)) (node (lf 6376054815) (lf 7969660049559096819724) (lf 6376054815) (lf 6376054815)) (node (lf 3457327) (lf 9003056044246666379320) (lf 3457327) (lf 3457327))) (node (node (lf 105014031999119) (lf 918813494055895056) (lf 105014031999119) (lf 105014031999119)) (node (lf 57729259970569) (lf 1135023662652112980) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781959) (lf 972855590743834638) (lf 16577781959) (lf 16577781959)) (node (lf 3195235) (lf 1108019656671526992) (lf 3195235) (lf 3195235))) (node (node (lf 846771849111306380) (lf 8265060166213724373022) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 62127843434569) (lf 16845946950) (lf 62127843434569) (lf 62127843434569)) (node (lf 1657386792662171752) (lf 8560262110191096102934) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 900806791725080606)))) (node (node (node (node (lf 7158066364012550996100) (lf 1135014319085289502) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8781505959233624260750) (lf 7822203208151649861676) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 1130533261190987832) (lf 1728595) (lf 1728595)) (node (lf 64329148440629) (lf 134151425392676) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 42334217707533) (lf 918844280247222339) (lf 42334217707533) (lf 42334217707533)) (node (lf 1548459) (lf 8265060175009817395246) (lf 1548459) (lf 1548459)) (node (lf 761939) (lf 9127460872) (lf 761939) (lf 761939)) (node (lf 141303419248833) (lf 17181491270) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 14295408787) (lf 711647911733346320) (lf 14295408787) (lf 14295408787)) (node (lf 97926681115943860034904130) (lf 1080969471202017344) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990885) (lf 8560117989505461846028) (lf 1990885) (lf 1990885)) (node (lf 3293509) (lf 140750642348100) (lf 3293509) (lf 3293509))) (node (node (lf 1368227) (lf 7379472335485979164702) (lf 1368227) (lf 1368227)) (node (lf 1044953874296242312) (lf 1130511268005314572) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1941613) (lf 7305739396888977145876) (lf 1941613) (lf 1941613)) (lf 3506557))) (node (node (node (lf 13221601413) (lf 864786796906020910) (lf 13221601413) (lf 13221601413)) (node (lf 93089501971846011145191444) (lf 864785692227010604) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762974726248130400632900) (lf 138001997496390) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1103514964915290292) (lf 8560181053094384680996) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1171471) (lf 954875276826345539) (lf 1171471) (lf 1171471)) (node (lf 4362575917) (lf 864790089736650804) (lf 4362575917) (lf 4362575917)) (node (lf 1728667) (lf 8707745983091911983112) (lf 1728667) (lf 1728667)) (node (lf 3211529) (lf 134155988795496) (lf 3211529) (lf 3211529))) (node (node (lf 1237127) (lf 7527055287578597376016) (lf 1237127) (lf 1237127)) (node (lf 47834058006599) (lf 109956934778952) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258181) (lf 8707836057283482812428) (lf 7047258181) (lf 7047258181)) (node (lf 3178833) (lf 8560262136579375169606) (lf 3178833) (lf 3178833))) (node (node (lf 3825524773) (lf 9297942726354516951070) (lf 3825524773) (lf 3825524773)) (node (lf 100344827939107644646129676) (lf 16845537300) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127590605) (lf 8560262109091584475156) (lf 139104127590605) (lf 139104127590605)) (lf 864770297587589136))) (node (node (node (lf 13355786375) (lf 918833290969448500) (lf 13355786375) (lf 13355786375)) (node (lf 9002857885867424645268) (lf 94563771990060) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002017000365523092) (lf 1130531064315183192) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1693418338862825560) (lf 134151559610406) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 783705509597364358) (lf 123158389325902) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1564735) (lf 9298077846437966217268) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 140746615816200) (lf 15101305037) (lf 15101305037)) (node (lf 3522845) (lf 891813886658396216) (lf 3522845) (lf 3522845))) (node (node (lf 972878684649324680) (lf 7527136352371890192400) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 40136939708425) (lf 1080976068271849548) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274567) (lf 8781388847497343172622) (lf 7047274567) (lf 7047274567)) (node (lf 3391835) (lf 1098997064119550032) (lf 3391835) (lf 3391835))) (node (node (lf 15772000427) (lf 8855301933377975222302) (lf 15772000427) (lf 15772000427)) (node (lf 61028197556295) (lf 891803996086911014) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507192058031) (lf 108861718052886) (lf 132507192058031) (lf 132507192058031)) (lf 1134986279256612880))) (node (node (node (lf 13490004101) (lf 105558351306816) (lf 13490004101) (lf 13490004101)) (node (lf 1515577) (lf 8264952088618760306734) (lf 1515577) (lf 1515577)) (node (lf 48934106603593) (lf 90169080578056) (lf 48934106603593) (lf 48934106603593)) (node (lf 141304224653533) (lf 130854232637496) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 79724123619464) (lf 138546787303491) (lf 79724123619464) (lf 79724123619464)) (node (lf 141300197728441) (lf 7527172407557188288576) (lf 141300197728441) (lf 141300197728441)) (node (lf 15101321375) (lf 90169349013516) (lf 15101321375) (lf 15101321375)) (node (lf 3424565) (lf 9003083065844430651448) (lf 3424565) (lf 3424565))) (node (node (lf 999903581552459918) (lf 9298077826646756917264) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 57730333745161) (lf 1135030259721961558) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584161865) (lf 6051207677487115059220) (lf 7584161865) (lf 7584161865)) (node (lf 3408241) (lf 9003056061838852423768) (lf 3408241) (lf 3408241))) (node (node (lf 1062952877763625100) (lf 86867190595614) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 62127843434513) (lf 16846094424) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507192107241) (lf 7231871364596804927524) (lf 132507192107241) (lf 132507192107241)) (lf 86866653634590))))))
set_option maxRecDepth 524288 in
private def p30745 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43b63638726a1d7152c874c56b0b19439e14f8214a1cb164428f8648a1c70bac139829d060143862b790df87224362367c7910d9d0f16189803f07894376294852b003d1e4e13182b8878b0f1c19b43c1878a0f04262426f809a4302136c26d04de0ae23bbc7930eee146286dc56d070643662a685908e331c6403950d788aa094431f50d5802e02ea869c5ff2055434604a8106a1870c4c86150cfa16e171283cc6130cf618e238cd0790e31433601390b4a19715b41aa50c98ada0c541c38350a18f184c32450c38086430a862c5eb0b19430e1c68338a1830c342b28465069542fe80b8724a17b12d41e550bb8a5a178a85cc52d0bd142de2968638a16b0c2c2a28435064541a618a838520d142ce0359028a16310dc19150af8aae113c83545e586261792098c30d069604c48548728a15b1594237834a86a715dc13dc05f06a509e613c82a504f5425601980fb212942ae2a585908d8f1e14363434d862a0d32854c77b0da5097e032835084b7097c14e825a944b42a456482cd144942a616182bd057e28d2320c19d007a06b231ec4dd092614322e7c6410a3e18f22e5c5cf0a3a172a853c4e10d321442852c4d7013e413c2d581ed21471e74378c7830de1428631186251651427e3518512a13b156c0da509b811202ca84cc6130c75350627086a29a430bc41394d1f9a8234746908d1ea11314742f14d458e5e1e6439c4d419a8a350432c8d3c9a8b197432d8d449a43195c6904ee39dc63da47ac865b1dc93b8e8448f5f0cb23b8a844c65d0cae3ba267accf52112359a84bc08901bd425604480b6a12719a435250919d4a3a9c2f68ea2a11f0bb48114fa78baa3e9a28ac31309ba137c19d45138a2a12a4289470b8f5e0a6438a870aa11b146c2f1508b89fe1432844c0e91a21421e0b480b4a0db022406e4eb7a0da3a8a67ac0f101ee33d2741ce831d6d42160d081dd003d420e17683009f13004c29c4f018ace0d2618683489de73c0432c86571de53c06780865d1f11420611182b8a0ff193c3268eec84bb095c0aa825c8857067c2ba8538821f043c215507da0fa256c3108952a0fb188c312898ca0f7112c83550798f261afa83bd05f0e7d1c8e39187910d791e8e3d187a50e8d41d6607864b182541ce0ed8214a0e30f6c4b7503985a640e2837c43f0f361d2e3c6874aa0db3aa43258eaaa0d70c4c1c7906980720ce2833c96920cb061449146178a7219ac30b84c4a0c715a42c6506185c20bea3c5c79b0cc61ad635a878a86430c2c1904345861a0d1282fc7910e45417625884c30799416e07980f91a2118563358614a0b30c2c29f836f0641185630a84c4a0af18d434440bd8746132c1dd40b98172001c05e4fb985e63ee282ac4e3064e0f32829c6310c5614e2828c6450d1d413e16685ab0ced05f60b2817c8913132424485049f4f135c2d18fa68d17139c345504d87f6174c7ba504b8cd21a2434586130aa214e2184c19d006e156412781b2860f0c2414d83068d5f010c19a46ad80061abc35650499f421daa75bceaf1cf619547604e839d0639e43298eb69d0719743288e82a08f153419950458a961632821c22b0571410627183d0a07f40fc7718ee50ca23baa81fd03f1eb219547b5503f8cba194c7b0503d86260674022801ea0770e0c81a503983b607da365c7930d952ede5dc8bb7098940de2ad8045066d1c7e3b4871ea06b15b48185033803e024e0b480928eb71dec3ad434f862a0d3a818c31506a140be2b9857b042d40a618a9028a05b0a7c10d4fb58ba2086a39dcfb50e7540ae2cc85e0a05315ec1a847378e6e1e943b55027823e048c00f50258a5a18ea811c1db04354086271845886ab0c541aa501f862a15ec1aa501d85aa0c1238ec7a50e6d1b3638e877b0d99406e30986388e07137c1e646bb8d761c0a80cc6690d15405e3c987188ea31e943a846b78d6e1cea377c7990ddd40563cb876ca0271d443d287948eaf1dd43ab50118d6a1d52807c4e707a540361698fdea0171bfc3c686d8a01305940b480dca00f0b8c1738a82a00b188c1648674a00716040d38e18a00316642e34fef9fde17e27ffc6ff0f1a1e6a7fec1db042d16562b5858a8b27164c28d85949ff7149c29685e09ff3146c28e85e09fef13e47d44ff58d721e7a7f9c5d31fca3fc62fd8fef8f461e943be47818d6e1e027e3c2cb1f8d3fb63498feb9f421e527f4c7a71fcf1e5c7eb4fe589f2174c3474fe385a60c027ebc2c71fad3e761478f9c9fc306840d182b89fbf076c0fe4fdd8cd20b6c2e1868c9fb716042fd4fd980b2020c00380dc9faf136c31186748daf1e6436b4fd59f820bea7e9c7110dfb1e6437e4fd1862e0c642624fcf890210842214fcd884211d27e5cfa50bf93f2603483509f8f136c2d286769f8b088c7e1c1db05ae0ae27e0c7970e213efe16b81fc9f7b136c33a4fbb824a058a7dcc165027a05f22f3c54b0b1517962ab833881c7179429285e681c3038400780e29f6f1ebc17d87138d761c4a37cc6bb0df13ed63c187aa9f671a547d8c2091f5f1eac37bc7830ded3eb62ea8fab89fa1a527d4c5d30d291bd63d286f48217042c00f417f82ca05fa7d3c5f90cee3e963bf87978f321e5a370c7a50dc13e8e3d686e58eea1b927d0c7a50f453e7e14e82749f3b0b4418046dd8f461e9438746b98d721b721d3c3a70795) (ReplayFast.packedGroup 6 0xf6c0428d4b87b6119c59f4d0599f2373c6e88dcd1b96140c1ed83b3005a416420b81ff8e861c6a042ce391c8e3414042802d03fe41623bcc77900be40d46c38e3906de391a001d15119e6352c3d29151000638546ad90b11aba25c66ad87a51aa21e446ac84671c2a357c0818970a163354401c8d631ab20154233855f06961ca43ad85030922195c21690b09ac70d4c3288d62a2a3000c70a91510f22454c0a9915aa2a745443c880031c2a454c28991331c82455a8a8c00300720c4c3d28e15221e45440a98157215e357c12d905107b625bc4518acd00ea4574819d03302e62792819c17b096640ca8aecd7f1b9208ec6eb40cb819633e28a8d10f000638548a8815122b7455c8acc3db20a1455e70a8d5f020625ba8aac4ff02f5454e70a8d5f0006453e081914e819705ac6bf40859a0a373c04280caa2a338546af910f0006040c70a896f07b638fc71e865d1c4d453e4b990712253140c71e50a59c52391c0e38e029c830f741ed8e409c6711542f24d61a14a38cc3288e2a9a97054c6a5400380061e946b0805d2252055c8a6d0df0ad609e2894cd6100be44a28a5c56921bd40ce0bc817b054a0a9c25a81112065451e48d83f5124144c66e783611b99000e3d28e151ac2017c02e8003226d358601c8103010535566ae913102ae42bc6aa86591ac1341e71f8e4b1b1a0f6c11d89c697af0ea4049419797aa2f5c26240299ba20d8c6e640038eea055c0a99147061a0d8c0298dd11a0e38146c6810902e602140148197025e42a4001514982e637428a3c7751c7e44e485791458cb2390a8a1c1731b8944fe0b98dc8a0ff0ecc19045178642145c1a447a5a286016c89f90350f4a00d4019907f1c29450e02d913f206a1e9401c8e15029a1de28a0cd5906b2355a6a5c16b1a9544fe8a08e150f4a00e4019913f006a41fe03d907ea27f016c89f514180b60d3a89fc34f225b44b471f836f1c6d361e1bc836d1c751e9602d8e150f4a0d3c6c38083029a039c0a58e291aaa389c281836107b62d0428991331c5e11842c98727227717ac89d4d8780b60d3c3d28e1501060534073814b028a1dd47148d551c56389c6c3850300a6157c1ed83490e4a1c9c80b87430e2a106c20b8e250be60eb48958e2ca27b157c1a4513b8e86106a89cce2b06c6389a89bcd5d06c63562898cd5b06f2357282cc3b320b144b61b183591c7544ae2a98336a14b195489547a584fe016c70a834f029a44a485291310a2644d489691330f4944d68928592a2630d3c8988e1307b6354a899c6030b2544c65a0912f8a06385a852ce15214a2cfc3c282711c261e663cc8e16a25b0a1c58047a58f4a35641ee8e40a257197472651299c2a42b670983611c2d429685690a4a24f3fec88151258d3e0c1a880c7a70f2e3f1a85dc4ff02fd42c619c85571ac142b61ed8d5b0cba3572852ce3d0cba38fa83fcd5f12de41441ed90579a9605ac67950519a0605ac6c54d5f81e203dc67947a587b60f646af47758eea38f41b18e468f331194710478d8966116a3c2ce19038e37ea3c1c57503791de63bc8e3d06b238e23bcc36d06c238da3bac37906c238fa098c05502611dce0b291008ed315c485d4767859a42923b2c30d21591d8e325907e8ec319a482b475f89ea414205ec3ef01790c7e185831e864b0c2c192434b861a0d2a1a3c30d068d1c561b990b08dbf1c5436f47078eea1c1a3a6c7750ee51cd63ba874c8e1b1dd439a46c18e1a1b02212c76908491ace3b486b28e671e0c39946ff8f1a1bfa361c7990d851ac63cc86b08e5f1e6439747098f4a1c22043c7a5010d1d0e3c287428a331de428c44a78ece129a3aec761094d1d163b184a68e131d7425347078eca129a361c75f094d10963a2842485331c2414c46b18e0e0a62043c6c3010d000e35880028d671acc00151238a5a171a890c56700ae0f6c1a4511f8ae60d32230c05308c109be1b4826e84bf0c5412f509d833a4272087c319021d3c0602b8f008d1719a434546af86261aba88ec2ed1fc5411e18990468223059c08841bd833e06f21d5c317075506d60ce81b4836706740d941af833a06ba0d8c19d03610cd6189833486770c4c19d459d8cda1672344c6690d111a1e33486868d0b19a434241ad833a06b20bdc16502f506060b2818082f305940bc468d8cd21a327dec2cf1f790cde189833686670c4c199511b8aee3f2281bc313206d3f762738fdca2330ab41538274a22f007c29481bca22b0844071477b826e007a0ffc6c50e2d07ee0fd829f03fd1b4e089815c8d931b4c3bd86c8a227017c1aa51118712443e02f834ea16300bc858510d80be442e2b99030a2130e241a9c31506a50f162a983c49f8b0bc47e240cb82e6032a883c3a907a1098613082b8a20b14d42958648a20715c4324510185e605e23a4c7990e9142c6185853f216143ee18690faa1ff01ac80f50bba1761922191c30b064543f616c82b8a0f3154483c50fb88ce0d2a3aac4a70eaa1e343b050f980ca0d5286bc6130aae435a87bc5790c9104ce0848132a19301a48644fc9862a3f2287ac4e308b51e462b6827b862a09ea362c7910d89430e2a690c28003000409750c388a2430a382c7a50e0a0a62879c23b087a046a230c56307c20d221a8c3150ada0e2c1a8445d88ba12ac23050f185a607da877c54b0c06418a19cc3130671)) (q (ReplayFast.packedGroup 6 0x18fa700c045067137fe0218e329bb31ccc3a2424d849a06ca6ebc069206937562a383209ba7151c83f4dd1844609da6e7c56d04bd37361c685909b9715b41c385909b9315bc2c84dc58af606f26c9c563009a008c1ec80f506921c8e39180729b2300dc0414d8f8ab206ca6c6c56f2155362e28d90309b1315cc30446cf85ae3f7a362c0af079d013e2a781b08003013c36286cf000203226bfc4dd1ac311646aac4b30a191e162b487849a0f06f40d98fc50361228e2ad81b28f070b4c18082a703f91cfe2ad81b087ab00dc0d6435180be0d421e7c3cf095a0f5238ac5bd0c111b2610887828c3310a430c81108d8f015487d405180a2354a2b0c4671b91145e01683b30a2d0a6637882988a2f10643a0873f202e417c28b44618be238720f1c22304a904d62bc81bc825f078c29c40cd8222007a028c051019a09a40978e1507b60174001835701e204d42b78267037a080438a4135819a055c70b8e1501e201440668269025e0f6c00185611c9a11940408982819b3854097805100ba000c1ab88a3072615bc0de82011a0e190c13884610ba2385c07883db1c1e014c32d8d5502e6119c06686c9026911861008e151c2e03c41ed85030d8e11842a4872722761632683c00311460e4c6838e169abf191458d4d079c1e195471046c781e20f6c28184610e4e1b1c3a180cd083637542f78dd288c3014c230834708ce3752451ce190006014402e812f1c2a0d5c45183db00a6157c1a487270d8e03c42bc8271037a08040668dc69147383c3298e208e2b014c7108dc7019a43b43b2445588aa0cea365c5250b89033602780cc825f014402e812e8ac319743288e0f04d23882098c05d203d04be80f8e1280a301446a9411b9ff2418a028c00301023854078812f00a20e4c1c58e031c020f6c4c1846708ca3714705814b1bfa196c0148e0880a304bc70a80f1000602041ab8e0500a20f6c029855f06921c9c3a18d070ac2046a028c12f0006380438a8389070a228c6ff814b00a104be70a80f1000602041ab86cb02ae052c0a881310716384c70b8e1522421c9c3a18725202e0f6c09747998ad2434a098c6cb02a2052c001808106ae38543cc813102351e6636581571c2e1b2c0a580511b963842365ce1501e2000c0408357010a0e4c1c583911c260f6c8908e110e4e1d0c8978e151b16260c20d83b10bd61e646c48e1a819b05cc066412f9c2a375c20d85eb1306119c0978d7f0ad61b2c2c64d559abe3762451ce051b9a380a08dc08107b635540ab80f10236228a6aacdcf01e205cc45147159c020e247014561829a052c85240519c2a000c23d831b072a017c2b0808100a2450c38a456187ba35541aa86510aee1582028c00301020d5c70a805122921c5607888a280a3385407886570ca219740288e150a06160420d87410e7e405c36287151b1a05446b08e31227e352c06682031c5d36360288d7f1b22364c0b98d4b019a080c6c745618ae6393a098ce1522421c9c3a1833d0ac20f6c09880f11a0f38546eb8d06826337448a48d8d08ce04240984dd7890a260a6e6c65d1bf9372e0018e15070a38fc6e686510cae03c40b98e451c86352c72080811145362e7809077082d36262b58d638a92163229dc53b20c5357e6ea8d4b1bad35762a9833a9ab715cc1aa4d5989ba11626abc4df079535561ee83550ae639226a8c02d20b1352e30991029a0f160420d4d019c2e11a4710497180721e962a683368ac315842b38e3e8f1b15ac2c84779830e2b3a001cd53221e000c3d28e131c2a0f6c6a58dc68da30bbc0bc46cb8a9a152c6e58dd7005e42d2097cdcf08ca376208dd13f2292071c8a140038f4a3854001877902a6055c887912d228225c402781730f1a34042b787732156096c68383db1c6e362c7218109005e08ec21e812f02361b2c3684d07850a271a680c77902ae443c896827919e715ac872498588be126a3c6ce2706b238923c2c6030b15000e3d28e1500061e1489b8d5906c2356c0ab90e122991e1602f90351aa91dd602e8082805315ac86340039c2a443c00181532159000e887800300661e9470a877502ae42bc014854d067241ec24a854d0f0a00cc19b831302e61e3403a80a70b2214ac2b4801f1c82044414e82a5060205e44eb819114011e360b980f10ee6451a3c2cdc91bae193c2c8856b1bb100a63ba90af0f4a3854887815704b644e401481730ee6341c1b191448eeb443c001831300661e9470a8775226203c40b9854d06720cdc3c2914b1c811e1627187750f1a1e1403a88a3923605e48aa82ef130a06444b047858066020c0538785003d1e3629587fd21561e340bd4785884e032e1148110810b1e147074003810a054c82b8e150f4a000c042815319e6357c88780cb22b2228c4b788a500f601d48194cf9887a2ce2679d10f20a20d64680816b1b1125c66e683591b95021600187a51c2a1de40428cf31aae35446ad8cf91ab201542338d631aba38543bc89709ac700b42af9059217e0d2a67cc05f206a358c6ae4085810a1e4470a80030ef21e9467c8e3d1b9e0f6c6a5c1730ee6279267cce151abe02143c880030ef21e9467c8d4b225205cc71c8e41229e44cc2894e39968245544f24cf99c2a33e46e68dcb0a060f6c1d98b41166e361e26f83cd1a0b12d42864085a21e385400187790f4a357c682804f1c26) (ReplayFast.packedGroup 6 0x8140f581c30bed47a614a91e8a4271ae40b752118d360c1a907ce0b13854836264848b0a09482e1478306a4131a748fa52078f46274c902c2d523c547fe0ec81eca3ef0a3c4e151f585aa415a8f8c5ab09ae19e28f7cfa11fed3fb626b904e8f471e8c8fb49e7852609024f2c3a307791e8e218899f057e1e8c26f89e30146131c27089ef209e1e7c35c816f0b560a1c4f347a38f4610c44f2899e93cf1e84389879d0de210c44cf82bf05f60a540b581ec93cb279417182bf09f247d44f6869913de47bc24a89e713d2188426986451fda19d28f7d1ef0f4e1e5c8f88fbca3eb0b8c15f8ff70f5e1c4c8f6c28705f54796210848108e91e8e4f285110a261e8c274847b092a27a44f382e30c8a135421086930f4e1ea43cb86c3202245341d1847113de278c1ef83d720323dd47bd85b9224d1e8e288851309d212544f489e705c647b426a84210f4e1e5c8a689ef05b2270c08c86250f4545de17185d31b4713e47f74431a3ca10c48fb843123ca368c8bb89ef23ea47c631186211386279c26e91f0a3eb27bc8fa8fbc9b4710c48f291ff1b451e3e35d878ea3ff27b413f91fea4071d2c22151ff85c60b048ff52018b2639ea8ffc2fb0e1e3e848f451bd837234826d1d1e50862368c8de51fd85c60bea8dec9ed0b260a1c8de51fb892a427a6d1c43122ee368c4f75177a3ca10c416d917723ef06444f54da3886247940c889eb1b46270c8f884dd23ed16be2db85af0a7147e603d8106a3e347c48fbc9e7229a47d63ca8fa113d247ce171919789ea465a8f3d1e70d2547c624a812523e214343d384b31dbb1e5c22d861b1f79368e21891e5032227ac26d82c30cde0a0c7eb86230f2a1e6c3cf8fa10dfe1ae473b8da309ba47c26d1c22d13ce173c08c8da3048605bc0d2809503f616f485689e307663b728f8c49523df14344f491ed89d219148f5c2e30d2547a67fb89e4a3c30c1c180869b054a27bc8028fbd229a47828f3c64513d14796218918713a5478e1469184a3c3279c30d917b1385477e8858474a3b316042fe4431a30e061421851d788421e8e240864508861e8c3494431a2d610c48eb8b0923b22c2c8ef878709c20b6c24a8b0309aa2c1421084f708f60ba432286930f4e1b0c8f0868d0c36454a8f0c5c323aa2bfa8efcb0523bb13dc7d091db85d2465a8ecc4951606474c58251d7892a2c0c582915d23a62c2a8eac3a31601474e27b82e90c8a46ae7f6914ca2bb0b6c8bb4431830625748b5843123562c24289869905d213f458582cf09b6457433a51d189ee12040ba84430da704a436951af89be14328d5c431235646ba8e4c0ab239146be58582cf09b619d43ca8fa11f522c028d5c43109c2471457f8b0109b20fc41d184fd0ba63ea43d387a90f561b0c35a86b707c62c14322846322a7160432f443188622c2c30d8623235618848d78aba9f5313ec1748fa88863186c16d84e122ee47143468b0915fe167c58084d907e20e8c17484fd0ba61a543d3872f0d860ee48a9841f0862115c58151cf85020bea8e6c6c904f1472e2ea8694a393029400f51c7844609628e2c0af0b8646028e1c4b507a147063a583a1087e46fe18d83cca37b160473d51bb879a46e62a983389fab3f5433a4fc185f63f0433b51b7a1f60ee28dac0af020d46ce1d183b8a36346ac30d8621235f2c0c8d6c1251aaa116a8d5c4dd09c22c0c3108b0aa2ef13848bb51a98aae0cda8d3c185030625728d2c4270221468e0e08e58a34306e406a8214a33f0b1c23d849502ae2c1458181070232108404a844302de467636f874ea33714342748fd722bb457458251778d3245da8ccc6990a25465e3228692a32b13ec0638174a3271e6c33a519185a644ea8c7c6250cc546360c38b48a3170b4c82b5187851a461a8c4c07501c9461e169918585d60c028c1c3a307cd460668283d0a2ff135c2d1917d859e19da8bdc12504b119862c08660a2f317542e98a928a5b147c29651778b7640628bac79f0e9a14128b9c5bd015e07f28b8c4d3200945be0638b409fdf3fbc34a516d89fe3ee28b5c187030a2c1a8b4c5a51f8e428c0f5516785aa44ea890c2f5224145962bb834ca2c71cec1f1516189f20e8c8ac515f8bb61a528aec6451fd9452e8a583e2a2b71e5c80251598d2a1cec1f35157855a07e28a9c31b22a6167c1dc5153863640dc1dd809503f5454604a816ea29f134c3108674a29b18847de514b8e761a5a8a4cfeb0ce9451e33191458d6a1ea28a1c4210d2e450638387aca27f1d2c21f513b85da0c1289cc2ed043544de19f8476a26312cc22b512f858a13440519129823205ba890c0d7217543f62d590fc8e7b035c10d46f98df21cf2885c7570f5943f685f904ea1f71c343cf50e58ab206ba86acd7b02e637da869c3ab098942fe3ce8733077936fe0b58dbea16b07dc0ef85c4a163116c22b90ad808644aa296c52d0b89429602081aca0ff0ba40ba86930252190c13b507b8a9e06ba82cc069069d415e175828d060541462a79033806e06c2085c0610215407e31f8639044643f2780c089020d393e032910a9c8b153c2c64e438d6e1d12364c0630d91390601e81b09c7b42fc7804e018ab6380271cd0d5024d341e2ad80451a0d38de7e281bc9c6701042ac8253036538be01f83349c4b156c022833a9c170bac7ce400182e60002701c52d0a3a))) (q (q (ReplayFast.packedGroup 6 0x2ef418d84b1097e445c5fe519b86ae42aa0d7d0cb0ab206ba865cbbd063612c425f8c0d08be432a8bbc31b17363014416802122d62e140239177170a2f440e58beca2ef0edc2a18155028e2ff45e38375009203cc38c8320a2d700d48a9c16b1779445e22c843714a9432e21e8a54a09f15bc0de4fff833e445a416c2a1056607f426184b1180a2e6c7ff83d117a2079c41683b517f13ffe15082b303fa3cbe0b3816903620674290801e905b059c0b4882d105e007a6dcc18710691d8627282d90ec106be12781ae99db13bc26786c29607078410d4a3786260c5c1e54633899627922d6c5b30b5a14e2316c62d0c6614e24f7c1d9018a1aea437c5270a3618fa3d1c39f21960e5a3bcc2f3027a05e235dc2e70bb63eca356c2f3028605e22fec18f0b7f061c48b4433831e1f02218cf1719ae0d7c79943bd86e20dbc67643af9e3e33141be8f2e843b166c1d5421985d227ba001c7790f46000c8b5416d9ffe090a096c4a5075e1102095c3ef160103fe10e82a70431025e2659175209d000e3bc87a308621aec0c28a370006131c26f8aff09c22c2c26e8b030b56028c16591770f2a1e743cf87330d7205bc58084fb07461c2421983be8007061451b8003012e04ac07f8b08825706148cc8b0b23362c1207fcb010746028c26c85a707e20ef4397877f23b1025e0c2849516062c1421084d909ee0ba432286930f4e47543614003830a2bfc8cf8b0b05d22c1427b8a37059614048a991990a1a463c5808b09096612d43d387a90f561eb42e986d70dfa1d2480886b70f021b94322816d0c36000c0ae845b02522c0c0ba84211b71000e0c28b0905d22c1427b8aff146e0b2c8d38183022646b40b780950142025c1e883cd0b3e16fc0218339024a2aec84e812b02ea02fc00180fe825721bc439812d02561ab43a085fca35b0614582864516122c042e982e909ee128424f84d51606049455d8db902ea0fac23385930b020a147764db989ee05cc23a84790cb60f6c77391271dd505b60c28b050c8a2c2458085d305d213dc51b91a7235a127c26a816d16064744094817508f202fc1ed8db9028a04126dccdb9224e36f28d6c185160a13dc51b82cb234e46b458191d1025205d405f91db02c6116c22c807b0c6a42740018abaa3b7044c0a2816f012a03fa8e8c15d0226049490c8abaa35b13dc210848123a205cc23a5153830a0ba458284f708f6125458184d50842191434987a70f521b5c3a486c30d6a0e848d6843f22a60c6c58491b18b720f2a8d6cb0309aa186c3128abb05b2088c12c82570d1a044c090855502de0ce404a83cca33f06145828a37233745dc8ee8794a31f13dc8ed517789b60b2c0c2867522ee40148d88abaa2ef061424a914d1605000e0d38002a28b108438451198c8609d2726d119042d2d2e3499145169539261f8917696970a0c8c74a4f8c8a479250ec7530f2e453235dc28b0ef21e8c21886bb14391d3e3228421074613448a086928d77061455d91a7149e2c2455d8a3709c209fc58286bb1606125428684b316023ea42e986450f521ad42c981a70b02198430d845708b6010c84e8e49224e393235dc4d502321894240842108861d3c35d9218949f1a64289849516061354312919e943b1de43d18431149e2aec5858b4b09be137450e4b4b960a0ba48e9919b092a2c0a527c1850f45287651b8abb16162bfc8f88b028ef30a343d18431143a478c52791250ef1293e16882d5051a2b445a58623149e46360d382851d024394707517989c2479a7d8c5db1f621a5a7c7c2ed042d1de690291e305a21de48c681871fae1e5417484fd1f1d45be26690048ecf07643b34f8f9f421a4c3228b4494a300d40414a4b85aa1a741824a1d8f4610c48b7920114392926168828f060528767c78a51149228742ea8fab0f4e1eac3cb87810b0217dc2d18a4709be3ef47eb914d0c36289c5258495235929261748f8f14a2481c51386231f7a1e548f78a489f1f17ac16a869d2276038c2c991790b023e3a900d20123c517f62c085f70bfa174c20b521da23640a413a5203a4061e6a7d5c2e91f55480690e82d105aa48045698fc70f2a3e847d48acca43b0bfc2f59220a2df17ac8b7921d05fe48862c9921f8b023b0a90ec2d50bd6483e3508306a2df483c1469083030e2a5c17281d909fa175434a87ab0dee45bc104521b8f1e199a7d6c2e51f59486616281a7050a090a7f7c4071fdd485e2aa81b0840b136c2d28204a41f061c5264205840a19da37cc2090df20f9a903c2ed1f3947c6165912f0c4e1b7c3d091f0a3cf1a7480c51e189ae19da8b4c6231f6b19143c58fbc9f47198c8a2869293df3e8c0ba49ed817e3ed20f5c7050dda07aa4f5c555035d267e7f5914e8f47267c3d189d3050a483a4e1c23302dd267e8f0879b0dfe1e547d084310f46274c90389ef22d227b48fb89eb09de267c17582cd1f3a270c0d3862304820a4c8f351e1a2d227b43d189d3240e27bc8fb89eb051a133480289c305a2478290acfff048147de1469124a2d310c44cf920713de1e8c4e9916923ee09fc8f4c5a5059a188c339879b0f3a1bfc37891e889470ef42518504a3d3069c0f59185852e09028b4c7a313a646143d189d3240e27bc218899f059a0b444e18fc70f2a3e840d391e922d148062f58581050a4802102c1d90f2a1e7437a86f10f02) (ReplayFast.packedGroup 6 0x309a0cbc4bf032e2f268048bc581f600820cbc4bf032e2f14040807f177a15240b4908700412f162a4814b05520abc5fe4197897e052c0ab8bc90102059c0b48395207a01440cb8bc503862f3a5e4c157097e059c0b4816517be000c613903d00a22f5462e836117c512fe0a5815702ca01e402f8003097e2f2c5e68361179112fe0ab814b00f2016402e805f188a01d40028151096212fc613819723720c2422d4bdf82ca2fa45ef8be506ce000a622c2a9055e15245fec78d04f92ed60fa8f2e97532ff46224ba782ce05a48384197832e05945f18ba722ee2f545ef4ba7976a070c5d441978972130c25884bf02ca38540cb8ba722ef0f6c0b980f11235317662e81c317c92f8e5f181c318a1421e2c690870b7a02ca0d7c1af18012f5662281c317a945ae49380a3129d454e15982a102d202d405c803d03f143761af834897e300cc0414bb382ae096245cc16702d222e220cc4990699040686e81030042040415082b303fa437426184b107a22fe420c805f01d22e6c5d98baa8833008400282a1056607f407485eb02ca2e145cd8bab180a008c8a983b5127e24ac48c81e7018e2f4420c873f17e1454e5d582b3055208540358bb397ea0f6c5d950dd82020acc150802103fa016403190dca22f001407250dd970a00840028bdb03822f4402780f28833150c1b88419219707fc19050c1830e2752854c06301c9040608090a92181431626d917ca1830acc154802100c6085c02c81651b8b041c0704c4998020dac5fa4c1187ba0f6c6244bc78ffa21f40c588da976f01ac6e24bb3925a028c4bb4baf898612e425884bf17662edc1ec8bae820342a401080e921820174033806b04d204045d58bf918122f1c5fa8c1107ba11bc4c150c1856642a4154821b01d243040808bab17f230245ed83dd04062502860c0e9004212e4258807502ae14342fe50a9a152040c30080e9097212c428885fd82ca17f40c88185124117f60b285fca15317fc010806300b22e14079cbdb03923002074c021173603cc0748b8500b22eaa82ec16518831ed40c287c49867061448845fd8bfa259a617c003184f309c82e835d06e63102613cc2718660d9c617505da0ba3112838c5210a46007a82ec35b18b940ee1b1836f184d4096400818511013cbe01b8f2e9ba70d640014dcd810216426c6c18711253056302858c981b059c0b483130072007a5fec359186523061c985909173067401b801e908f15bc2c647659482061c4ce471ba04a171a38cc399000504ce2ba85e08057166421540218056300401081330cba2fb2099cb9b026605448a941338056300401081330eca0594001847b02ce05a438d8719003d1c6e189831507351c66015871b180104ce010802b18021c645ed826902651d961bc8bf88e33070c0e48bd1006e2e12099c651182100860158c0117362ff4099871917ea00845c2803717a207340ab8bec804300840e8836b039201345f68bdb04d230440a78bc701e61c8e39187648e3304cc010802b18022e6c42387191709211e0998bfd0056300401b838917a2070c8148bda8e33059c0b481cf03a22f445f6903d00962fc41bb8bf91aa203d438c482d835207da025c04b00922f6c1338bc6826700ac600816702d204cc00f871b833a067c0d7cbd103862f6a099cbf9005630045cd84c3096205941898bf1079a0ecc3fd85811aa21c6c3a183b306de03dc0c3841c80572e6c0d784c302ce12c40b481330056007c189831517e22fd45fc83cd07660d64450882d17fa0e4c5c280f5020e1f22416c31317e214bc2a484b1097e11ec60a86050b8a19ec6068457086a2302015c02b17fa0a84159819d03ee14c40cf81af0a922e6c26182a909622fe44168bf1079a0ecc2e485ff1812085c42385db117120b68619152805704cc5de81af0a9236345c2802b17ea0e2c4164dc9901e0614447402b80560d845fc402b9b1a2e145cd819d17a200ac0998dc90e2e37345f88dd317f137365de90de9b93067c5ed80570ace06745e8905f0d8e43045e38c1104d606fc5f64d8d833a2f440cf81c117b52ef60b3816921b9291e1018bda826706bc099832d8a920cb42c641339b922ef4099856d1b1a2fd41cb8a469b932ef45c2813317e22e6c0d782b305522fe482e80f507660dc46e4838717ea01346e685690ade36346048bdb042e2eac1ec8203153137362a48dcd0f3230226e6c3d9218a145a6e4cbbd170a04cc5f881af17f20dc45cd83b301ea41742a4896d020216446c6c2b3055205a40b285690ade085c0724bbda2d62e6a099c1af0a92011401c804317a22e140998bbc948f2fe45c28365173603d45d5810120e120b62c7832d8c0a3052099c1cb03822fb45ed826904ce15bc6088bc7009237345fe8469026642a4394826f20762fd20d7c2b3054207f44168c05173606bc5f8804500722f445c2832d039e07046008bdb0a9a0e346e4432d80722e140218bbd17fa01145e881e7039607041968bed17b609a41338c11178e11a45338119051628ba196c039170a01145e88043096212fc196845b039e07046008d8d17b506be5cd8c05105a06bc0f38bd10082454a0d7c4b109860c6c1e98b9b180a0edc2a1882d00420a8415981fd22ee00dc0208b85219606bc5f681d1038a30045ed856f2336291c19087210d82445c1c38bf517f2013407a8072a22f)) (q (ReplayFast.packedGroup 6 0x6e410a526f84520ae2936c1db1fbe49ae0fc9269807a2ff2933c1392349499668d86411c45082e01b81b2840f082c14a8206a4c73f5c7f59196a4c3152c2c685270c753f9e2a781fa8dc73f9c371525f8a3618ea451c045114549762a5863aa4b707f40fc9259807a363a92bd1e90d51495601e803b04a9492e31a812524964912929c09b148149461768bdaa49f0b8c7fb41338b3204ca926cb31163a16042e98ec30f323b42925c1f504b5492610d821700c641b2923c01b001a02ca922c2d90c6a1394346524389c60f4c25d845ea483428c01b8254a47f149c2c6523d85a2420a91dc5ab16c548e624f8474a37b153c2a5825aa0430c9c8104143828646f291bc6a71d0948d658e8c51162548ce0d0819f042d48c63c085f6a147095491081b083df428c0f7522f80b241b2916c20f1a41368e2e983ff1b4548ae2a4858d245314942e342278cd6089a913c03b007a096a912d10b08e1231e46388cb003d39069108e4104a9488e3ca914ea44309542ac8258a4030fcc2028b408df30b9c06285db09f20fcc1d186f89893088c6244fb189f23ec28f7c2cd229d47a627385b90d19471634d91c4981b0ec4606420985ce175410451e789c60f2a84bd09703d1466e1778f9c9923073472c4c8fa33609da63ecc8f18fa073464851e1897a12bc22c51d189f22c728d1d1d11c32468c65151d1a3a207240e78dfaa3bb161c304515989f2456284bc1a5212d476e09f91bc848f0ab412381f8a3ab32ac73081c11c45474663f81c31919472e294852f0bc147161778302a35b174c58e51a786ba331a8cfc22304e5040608081f698db2e1c5f781d11805309631c825697b3309463681cd17b1466e2bc80630379425e08982549c1b016484b4c9785ce465a5dece6d192e072c70641ab83562ef28c2c05d026945f627a8bce985f16dc617517989ae0ed433b5177858619d28afc1db05b216ec346824f03f1455e092825aa22716f40fd468b8b721a2a86ec4f922bd433e01f8458a19b0164030815aa13b053c0be4ef183463bc2843c4a923851dee09d877aa0e30164041505d826e469281dc16302ba016c0414fc382ce08947e14fcd81b63f32628cfed21f63142814cff51f7940960bf80891b25019e03381bca03b18e412c4c5d89c63172804c327079d314626b85ab18a104be156829f056604ba7e6c0d9003d3e2608e801e9e5f095c12c80410361241641a88370a71240648089050a713bce2d28a589de3089400f4c4589c60c9c62284569c730e8c58e4dd5824a315a097cfe1025e0ae2113c2270571371618983150729364e0be817f00c2037a6c6c03f0675341e1cf91130729317619383ca98af0c9c24b845c848b091415c4c51813e27961f989e498930bcc15c459d83be1672622c4bb079530f62d191e0985f0b5c0d585dd83b607e228bc5dd0bbe14e2250c3590a2d04b6250812c985713848e24bcf85ce472a196c4eb179d065e19681969793018c5e44c27809a4372319c3ef0c6527be27c89ee982b0a148f44c1186ca364a212c31108492f7e27e8bde981b00c46ea4c0186ea43325fec54f03652fe617790ba97eb3bcc32586530ca23bc222ac55708a91cfe022873e97d30b548bc4971872225c25f2c04521392f8e8c281e88a1f13fc24a850e97bf0ba4349450b89be142a5edc69b20392f5627f869f0a212f3e23e8fcc894f0e8c26884a6978f04f41798272978b05fc0014bbd85ae455c12b4bb58586453a5d7c5c30d152eae23586c2975300ec71c4b9b8aaa07cc0d84455808611525c2c05d0af2341a036c16702d201b2523c551219d203e0c28b12865b40ec61e835d185504062de80b481e700547c4406d833a00f400f406b8a7e0c82025cc05004701b402580f3020207d4010806b00da012c079810103ea00840318bf51756008c1ed8bf8820330040e78bd0809704045c2402380da0cb46248bf51802012c0e7855f17a20d240fa872b01d22e6c360802300e50cb660081d117d901b60368101101e07d4010806900c21e646048bab17ea008403082a900ce0acc10a80e907c2291c07e894080db203c0fa802102020acc1548165065a15b42b7856900da085c6e241f5807a07d2407c101101e17f245cc5491829203e2b7832c8bfb2f6c5e881c117090abe2c28002832f2ea46284101832e040415782a90bfa017413941f58aaa07d40d841af8c9209da0cbc02100662e9c5de8bb505520404150830102ce12e4258816902ca203c00f819f035e065c041858f178a18142ff8511206a2f1c5fa8baf18220f8462b41978726065a407c2a902020a841808165062a203c82e808100062fd445c833f20492f2e0c2880091732f2c45c4bcd830a36325e5c185111922e60b2880c901f05945e645fd82ce05a402d802100662ed42fe81af033e303400f8315029a203c1ca8bca901f05940a68081185d17f602d802100662e9c5de82a902020a84180814d032e164225fc7f5032220420cbc167097212c40b48165010214342fe88b9101e007c0c18810820305940ab84bf032e067c6068101179e40a46174bcf833e059c0b48165010201fc00f828d20ba2f360c1818d0fe922e60c785fc82030acc15481650a9215bc0de828d0b1a1e642c88101010241b410d4197832e0d4425f8197062a22e40d7480f82ca1f540c1880e9797059404180030072) (ReplayFast.packedGroup 6 0x113c3258b96a6af4d441bb835706de443c5c6535582a62eca9a9d34b17314d466019281833a153c940457b8cda19ac18a857aa69f176c545534d8cd643da9a5c66b269315dc32453479872195c61853358c963b2294cc66b0cd24a62308cc130c22303a94cc24f25312f0e5e1816b1745086627e8218a50319b4335831525013086334864b266a308422792c2a68b0dac1bb8c28a6870a8c155866906021a8a9a0d34118620dbc627445388a618e29a0c37306f230b299fc49526754cf661d865318314cee2df92af124206144b3533998463072996d32d06c60dbc614532d987e0d746164c1b98b6194c60d4c1da65a307299bc363189d424e2869092a66b194c3288c1ca667146c32453318ae217a2997c66d0cd60674189855b0a7115062a0843507620c7a611c65d0ca2308a996c65318c94cae6238c3506be2e42865c3b10a86432c20e532185aa4c826c8c05d1b2125f699589990b5625f2995c5a70b4a25fa92cc17d000539a627f8e2d85de05f2645c24f24b12ef65de81c5037e322a703c1bf1cc1368619f8b20996738547748c93847a3682535ca6b0b562d6a5f8cd8d17e1321e7038c87196606fc6494e079c5a072c0e28e069c5b38b40e08e68a653072c70d532780ba06f2992c0af03f54c8e16a8686a6431a74344531f89b6141480a8fbca41f0a3c907517b84460a2c8bd51778f1645da98ec2d50d361a2a98dc6451ec14c660d38e14a62f15b41a6531585064ae2989c50126231aa45d7470b83b21c2c5e75203a2e2189c901530f80c6413a986c2e902e911de3228476a5f34be41bb836b1d0d49d61469274a4031024900529389de4a4a82ec11f20b9437617390dc8a1f137428742b38566012c2cf82a103f941fe27e907e97c70b145f151d789ea475a90ec06924392d2e1718b4a8357152c0d5530b99760dbc670530984ae37fc12a5307859a19d297fc50125fd4c1614d8276a59f06449675303801e001405d5301993e070472b52ff979a06443fa4e55993639540e28e74a5fb11448f352fb8aae0cea6c6c00f000a02ca2bdc57b0a710f1e1e38d8ca5f33a341af8e96a5ef328c64d835d19394bd616c868ca5e716ac69a52f1854a0a6c12b52e5833a4b92977c497073909168d1824518062e1c976c1c917b94bae0dd86489a6736d40b58d32a5d30ddc78a4c4982ca3122973c5bb24894b960d081f8a5c739e465081cb1c2d4b862aa85cca5bf38041e752dd88524072357d03706661abc2ab825aa16f154485b85cca5b7152c2a78256a49b153419c505b890a122c503424785ae091a63ad24d20b603dc63a52d989ce0f2a96bd25501752c162478b04a5ab02b400f52d385163eea968c555206548860c381912441094e39f845904a6115a4aec191031e2572317c62f08b54b3e0c387f09f1300ec7c452cd8176041a860cf311eb20dac66a4e6783224302702c553066536362a98d8c9bfb258c310896a990b017c6c84c8181462462124c03720e10916124824498fb32146fe8c810386073c63e4dfd990a07440e38c7c990332040e48dfc990b321470281bf039631f2702ce67038232c2642ce2b1c0a07146424e59a59a394c72c81d119194b369668ca3038e3262966c1c9038a39ea965c48509162c8a964c225023a0442963c06100c6467a2dfc18f032216fa962c05f02094b0e293851b0c7130960ce81a318494b062c4833aa57f16143334c258a6a148c61252bd9a26079c70b5221890a276a80ed22120394aee0088005024d4ae61718fb7232d48e691c9004a46348c43d542058baa0b2c10252b78e7e27ac95ac641079d42260d38e22a0c7418c2b49088a5672f3c7f58c3ca5633fac33b4ed38b9e499476952a7834e38c294cc5590c754996932929915f5499631192a6a4a719647b6524da0b6327a91dc18d111d48de0c68892a25306345624fa589f2031491d43e7831a48dc5988fa5249a2ebc58982db255e027426c83e693cb0b1c89443e78ef23ee405f84a909d2406458e859f0ba627946a283e6a49b48dc7d292af24a64932894c4d522514936520924d05b24994562524d9f7212a49269018a55b3e843af5237a3ea3e960c69277246e4aac1458fa5158948de93b92af031a4ab493b8b1d07fe174c09e8779246e3b443648e6104f2071c3218ff2a55f06340c189dca55b49dc955c18d16613ebe7d782068bef194c2fb52a9830626ea93bc28d060d0a6693b829902dd3e9658e8b330ba60ffc7eb8fa51fb5490e87289eb0c822f948529242a54f18845765265834e4992952c2c30ced185e2bb8616a547076416286b0a543135c802523b8bb60f9a33cc2c90cf142e629390b89de73bcc5b28a770b4e2e0a779d23b0b463bca91dd23b14e92ebe16d8baea53f0b6c15c529d829a05f294dc5550b89011e1988046a53318945bc529785ea14ac29885e124654a5629585310bc1002600b800901694a4e27a84f916d94a4635091909feb3fd48b843e787460fcc1f3528f8ba62aa2946c03301694a2e1148276a5130bbc943c2d306094a162dc8684a5070ffc1f15249853e4922940c56d0a7149fe14e8276a4fb10842204299846e08c414c81e8a4ef0b1493b527b85de2f6a119c23303d149de36a86db0e0a1bc493b5279853e0c0293bc297045e07a293ac13d21c51c6e2a8871a991f1de409e8c8f178d49ce2aa820aa4e3)))) (q (q (q (ReplayFast.packedGroup 6 0x362229ec06b265e2e3429e85690ad6161c2ae8b3f0c8a304a2aecc0b07b22fda29ec06b0e7e0ad415181fd00de4cbc5c684b705560e7430490370bbe128605780a909410c7e098806f0b3e01ac997831f26a215742b9839d0a7915ce2b4856b18162ffc5fb8c1307b211945b7455d8bde300c2b48c0a863f04c4037859f0afa0c7c29ec06b0ab6130425784bd206e38041e88c6d1916093487a431f8afa04c4037806b1146156c0ce839d0af6091215bc24d08b5091603782b5056e0aac1228c6c826301ac997853d0aea0c7c1c681308ab317cc2f78c688a7b01ac18f838d0b3e182439f82b5054607f41c0806f265e15744518b8d056e0aac5fb8c0b18060c3402683d90b2e17bc29e834911c231b41228725191615e43088776863f01bc2cf806b1146156c15a84c1056e0a8c15582b1033a40dc70092fd089e096418f92810af6091218fc06b0982167c81b873f095e0f4405480af265e2e3418f85590ade18245fb8c0b07b217bc5a14559856a12dc15582170943364c001431f854601ac700844f11460ac4260859f206e4bf412c806f265e0ad415b82ab0ad215d4122406b863e43fc035831f250204c69768c0280d701ac098928117ed04c6098831f80d62fda101c3dd176104c60988c03170e080c18a8b990cd606745c7831f0cae19446378c73177e12842bb85ae863f0c5433684c1056e12dc257819d18c2318c2aa864b0c2e3192101cb8d096e0aac1c4814d24b104c618a831f17322e34336866b095e12f40ce82030e8204c461a8c69076215cc29c855918d624f462f8457086a317c25b84af0a1a140c5ac493d896e0aac4d94131971a12dc1558131186e24f44d9c3891c9e2f1249ec19d0cd619b418a85730a7215649a3413182620c7c1d8831517322e34336866b033a302c2b985390ab224f45f589b30cae2f9a4d9cbeb095e12f41c481531776117c67c493d838e303c5f7865717851d0610183150cda19ac0ce8b91172a15cc29c8559172e14fe325935284072e1c5c6831f173214fc2ac85ef0ba2167c25784bd17e6182460783b1167a0e241018bfe8a7f00dc18f85ef0ba2167c5cc82ab033a15ec0d88bf30c123ff41d88aa10bb62d4a101c457086a2d6a0c0c0370ba22e3415a84b705563644838808317c22ec410f805b04062a4c49e8181018626ca18fc06b187e4a04629831f00d630fc9408c53062a19b426082b7096e12bc0ce85590c2e4a6460d44a18cda19a4970431f98b2192c9a58c5a80d72fec336874100d615a42f08603182d01ae3a08bf300d60ec41d9831f094207d43008ba489432fcc03583b1180d0c7e5cc8bbf18ce306418f406b98062e640358bbf0e820cf45c682b505460c7c60c809503fa128401b8ff90361128660383990be62cf218fc66d056a0aac2f080e30aea0852035cc030e8212845f98b99171a19a429f8c19175a0f6c5fe8b550e4a405c035831f005e18845cf4c198d922e745ee803d067a07240e38b8717de016407d8c1889431d045f985eb094219ac6018bad0d922f740e481c7170e2fbc184910320e9128602983db01d612823a0cc0b17322fcc1ec87411852301c5dfc66d0cd24a6a3a0cb9917e62efc2f58c310c1a2fcc0fa874107662e723a0cbf307b22e642aa8c030a7e0cf45c68b37073230e401b83210366405c3a04c3983ea00b45ce474187b22e3415586690e8210542808f9d0d4930c65cc8bf30c122efe2a783d90cda19a45df85c5180e30a61d885ef16a52efe2a78b8d0cda19ac0ce85eb18420ec41d98c0703ea2efa610cb53166e22f42c385389833020c0ab839497fb014c1ed913c9783319c0148ec8977f18145d243df87be1c225c7c559171d0936020824c973f2efc7198c0e971f19ac3348e3323c218e25c6cb8f171a2fdc5c3836517f52e6626084af079a07d41e54b89a68a2e2c1ae8b88971f2e3401b8b8f17fa228c5cc932d188d2e665c788a3006e2ff45c6932d173d2e3e5c78075171a2f049968b9905562e3c02c84b700b6060433582a30cd20ac4601815702a6153c1808259267e18e25e0c35705460ac4700812518322fec1b08bff02ae2f0260ccb8d17ed2f068578258971f00dc5c68b8f0626148429481b306ae0a8c1588b99265a4d548558c47173f30d41ac8c52971f0a8c1588b8f183230844514b8f86ae00dc0418b8f002e2e3415182b1033a2e640a98157173e472472081ac973f2e345cc815317f62e7c1ac8bf6973f2e7c0b58bc0971f00dc15884bd033a007c5c78c1986ae00dc0418b8d056a0a8c5cc873f206e45cc2c98c19185230fc1b38c5298530de41b08c469833310c99b8c5e97332e6460c8c4306b2313a60cc36d06b630fa5cccc29185a0d846184b8f829a054c0884b8d86ae4d5c5c78b8d173230649a0815722124cf260cc35726ae2e3c5c68b9925020c5433684c1056e0a8c25b84af056212f40ce855b114641a42bd8617024a308422d8309207e0de460c8be6984342bc9aa4c19838e2fec5f783791787055c5ff4b99990a4a0461a873f0ab6228c8349037024a02bc5e14b8fa6a24d5c1be8b8f265e2e64329864b18424a6462c4b99896e0c540ce84af0cda130415b855b0c2e316a5c7c66b171e4d2461d4b8f8ca6192c60c929918712e360ce93571712156c25b8315095e19b426082b70c2e2e649408b91171a0d5c7008379171e) (ReplayFast.packedGroup 6 0x1a6c82b41eb83d61f641f392050d4107ae0f588cb0a661484294852f1202204423d811311be23bc08c8869051e481c42885e30baa2d5404088c511f605645e784210c8a04a48ef4b558a661484294852f12020c4c458858b063a15fc79448df8a661484294852f1202204424b88b10b1623ec32484030afe19147b541eb96aa242c29985210a5214bc480881102260c545d88837059607ac434811911de125c458858b11f615fc324864511be3d3a0f5cbb1106e0b5414792072416214417381d91822167c33d825b04b2069411081ea98230c5c18992d897630c5c18985c3015e403a5aac1130cde2d5460888ef023221a414782d10cde14cc5d84c118a4214cc189831909c6117c907863a96ab19bc29985210a5214bc4808811119617145aa8c1111de125c2c588b10afe100c7b24c118cde14cc089842d023221a414782d117633e74152901c9023306c15b8c111836204408985210a660c4c5d8822d023223bc31d845c97632e344588869051e2ec2608cc1b022630444778119182530761618fd498372e344588c1b0eee1f6408985210a660c4c91b828f10d20464477845d182218ea60dc113027a0572609cb8d116220446098bb1976230660408162982721a414782b698230c4c18c84e508b1218e3108862981b088c144825897fb0fbc04b48638c46218a5f5c79722e12f9e32288fa97c30edc21e816e979b41242824bc387de2202253c6df094d2ee618b8313236122a6454831506262ee41cb85130d3e45b45e18183010231025e1c7f501022e7a5e0c2c3119f0a1c95c4777862a0c4c3bb48a9971a2f045c684dd1152138445b8621059e131c5dc85130d3e19d446780030f2a22948908fa121ba21125cac4e10cd20c5c18c8b9497732ee45dfc5210a5216325cac16517292ee65df8bb9062a0c4c1ca909f09c22e345e0d08b00052efe5dc8b8d0a261a646e28875116e233c001908b22421374452884511522eee86e8feb1769233e5c687c7031a21d2417c82f119e16ac41c482f8b4616944174bb9971a14bc29083150a660c4c1ca85130d3a1a7c45b88b30006422c26e84df115218e445085c50c42168c7634bb38c4a37025d8c1830fb12eb633486a2974b23dc4464ba39d32384c0f38d0e97330bb48394b8d97460d5c5c68b5917312e8e5c6836d06e60d6c1ab85290a420c542c88f32973f06340c287b4973b3a5c1b98e8697330c541898b971e160de47834b9786ce0d8478b4b9589fe13125c5c1e717152e4643d831d110d0f861f088e4971f36fc69e4b5b96b63a525c6c3570a52148418a8b8d171e164479f4b8f862a2e341898f0906de3cc25c6c3570a5214842c8831316b52e2e1db882e96b72d6c78a835d1eb12d6e1b183591e412d6629485210b2123de19f888090db23dc312886c91bf0cfc46f4b558a5e14a429085331202232c2d1890a96a70cfc9a74b4385ea05fa59ec4df146d2a4e29485210b15066e1bb91a6833306640cd86b093673e8486e493d89b646dc86248e1a1ba237a462c4f911bd1dde04083968e8314242838fd08e470ff445e4617890a231420480810fa5184630888bd080e2392308c3ef07f6233a122c3d9048903ce07980de864b10f4192426593f2061458a426184ca0982292c51b0a4a17222efc0490e45165e97c92f68af718d48bd457388b246a422d45698802399a2acc5590ad215cc1bc8ded02e635ca2b9cdeb02e635c22b4c36106c643522acc55902e635e46bb83671add15666f98de906ce37c225fc4dd0a191146183830105aa1a82191cea3039a39da15bcbcd097d09161ac8e3d181906062cc908d0b8900c6018832282631384990406b97f601ac45182a3056206041228131215e11445d94131826201ac99782b70ab215e42adcbdd038e2fba2acc131056e308c0988c1d056f09140c0806b0ab612bc25e8309056d14fe1c2910e849b2fdc609846517fd0916035855b030241ac5ff806b0ab604c433586690c72195c6074131830201ac0988391180504c60c0813100d6228c39f90371c02091409282a3056209648578c030b2616f45e08c1f0caa3182122c06b1c0240dc0c0855b097a0c24126815721e906060c0856903022fdc03588a30a7e06742ad857b0afa091229fc06b11461564127818117162e5c940853f172115660c085590ad34d445fb45598afa31b20c0c06b265e06042b78c6d00d6156c451824f170e19b4189866b030210ac99785790ade41d40988c6718d207d46088ba2830304c4035932f03022e1c6038c0303ea15a45ce8c11181506065c3857d00d60914451413182622e1c035932f030215c42ba873f0b3e0ad415181fd171a15cc2ac80af010240da2acc2ab056a085415184b7095e2f14812838f0a1a12840a583012675128615582b104f90606035873f0b3e0ad415181fd0942156430481810ae614f42cb898701e22eb22cbcb8d01022d0a2b9c06b1146011418982b1097a06742b9418180d61cfc2cf82b5054607f42cb81811895165e035873f070a321405790368303167c035873f056a0a8c0fe8181070a2fda2b9c05901f60224836903d0ef63e24088418180d61cfc81b80af190a0602250c06b0e7e167c15a82a303fa04c49978b8d096e0aac2b4856f042e2e1c1c884a112e114f61ed83d917710c7e25b84af212504c62cf8131063e01ac997853d2502)) (q (ReplayFast.packedGroup 6 0x472c10981b5056e1a7c2978529121e084c0da87bd09ba1fec15b852f0a42003400d80bb0b9a1f4c8e58213036a1a7c45485210a660c1c0ab863918ea1f843dc87cf014616ac3108d468fa7472c10981b50d3e22a42948521020e230430747bd8ff6472c10981b5056e1a7c454847b0a5e14a4290800d00362f542f4913b23220c1c16880bb0b9a09fc30787bd1182041a3dec0150036037467a87d30fc245a43de490fa32217a23fdd1cb042606d415b869f0a5e14a416a890e856f0adc10981b5115214a418a85330626125424c888d0c922e4443a8645174a3c4215bc2b70ff623dc10981b51152126400185290a420c541898591032e3ab43a0932d18a51fee15b88f7042606d445484990ff5201e1608185100e453c40f48cb802a00847e882a3056a01ac0fb47fb80062f2c1f681850ff51c8e72981c31cf50ade10981b522da2e7a109c213118e0adc3918213182230248e588cb001a006c05a8c13232218048064c138036003405a87e10f9214bc29087b90b9a028c9794c11a39649444654c09a39614a42998c090c92148446582ed0e463e7431d86031d6d302646582ed04261c8c15b8521001a14cc189801b060e292405a863b18ea05440ab845d107a3de2109c5290a5e17a460480d70e46084c97f9207181b000c5c685290a4200340d985911c2a066c1cdc1570645084e294852f239617a4604821301ae0adc18a831301020e64301839b25fd302615b85290a5e17a4081800d0036302405d4b91972221d2604c77925fe2f9e146911c97c3003400d80ba8e470adc29785290e462f842f48bc301ae1c2a5f0cbe107de061c4004be1856e061c3fd4bc3978622f420088a497870fbc1fa88a0977311ec3bb4723856e1c8c3e483ef0f951c8e15b84090e452ec61528f9c88a7114c12a4bab9e3e3cf41af8cde97133a8c744835d1d252d0e5d583e2921f44ec2f448cb8a5e14a42f444c5834e33fa15bd1cb106e472c4878603056e232c2628313079e0adc290800d168638540d881b3015e10c48cd88c696873a8c19185210a66070c72b82690c723ada487c2b71d59232e46591ca920b06c470a44c5856e472c26288cb8c023ab2262c3170626479a15bd1cb062e0c4c41b88cb0796479c1e784c50952061c04a85010a5e14a42f48905056e242e06b8b42920b0bb49038901103e201c3f78ff513c9240606b817e898b13142e8818f0f9e45343ca8fa10ebe1f4a47dd2b11f55232e8e58601119649dc46348cb919623de29785290bd223be06b87789197472c30088ca91a7061c40f48cba4ee4bfa40bc899030a205a436cc1f0005218e431886d1f2a193c77d486d8c96196478248639e063e6c3298f92907b218c436482f905e243c41e85a711a5231e0c781910f8922c603581f8877b0c541898f1f1e7a0d747b643af877a0eba449cb89265521ee03582b5054607e2218c187086121a618b8313079618423ecc22321451ed644688f710e910c60c787b483370c54189819b08620d741b58cb883370c541898f0703363cca385c0810209178e282915b0ed9131647483fd0fc10c66189831909c6117a1cdc00d0036020494392cc83d72f0c43d41b583d606d4449422f87e20e8c85f41eb83d6242c171822f1f7a1e547d085e283d72404434870b05c608bc0f588fb09aa475a117c90110d20bdc30d822f12160b641cd84c50d521a242548fb8898b08bc485890110d2003400e801b002a0bdc91b87d9106e231c26c84c505820e6c0b282d90cd2186c0f5852f0a521484299831305c623ec32491970c8a1e9c36b816f012a028c48285bb25ce4bd40fe8ec911de126c25482a71c6e2f84040909d1ca90e6e17b82b6845f0bdc18a8313177222c4117839b01022ec2117c497045d22c65dc861b11622f9c5c6890110d2148418a800d0626165c0ab815311952f9e480886905ae22c45c6890110d20c54189859704464d525dcc2f7176214a4290862111de131424b859092030af414192b911f5238626a88518c4a3f3a343c2db0b761a1a41bc4e717711c2e47781251825178e8cb88fa898b2e343bb88b0845f188447741b5851a461c470890b0cd22f9c4288e0b10d20b1c0f5852f0a52148400e800d062e14cc18c8837036a303448085e305ce17546cd8e7f18123874093822f09ca1c2c27484c4981b2384908890a91c3382c43484db17ce214480287951f4223825f3cbe71c1621a40f58c0d1216188c7eb879b0dfe464490c8836981b2f9c8b345dd8b7617725f3c521001a382c0d98869058e07ac5f3890b09b6188c7eb879b0f3e1bfc35c921902de20dc04a903897cf21a41428521001a06cc29785290a661a6c480858d0b020a3488e8e2b034e20da465c1b104b520461688c0c83d72044434828b03d6224c1438113119614a4290831506262f9c0ac8081116216442c28ee11db60d647724be783d604f415b481183d6044c40882b7112611ec08c88ef0506059418b8313063230445f3866909ca131422f84e90c36308e8a391ea983f02041cc4c1b85b20962609c313063218d4272845e9823242c11685210a660c4c18c863b0c462f9c8bb84c709a6117c4774bb1a46e1f62465c7d903d648da1f3c6a907cd07ae0f5828d11952d5632288df9fd22f7a465c90b0a42003429991e31c160b4c434863b036620dc3118285254d07ae0f588c585aa) (ReplayFast.packedGroup 6 0x3424481b5111a191429485330c920f3410983152242210c44087b50bb63d4a244c00d10ea14a418a8533111a192432288810f6a0fd479d44318c8a0f7e27a8421099214143b58fa10ea21a3c1ef8470879b00343e288c7030606d48b687f48737188426991d686330bd439e4317881a2f345e742a9859e05ba12ec7ad0e9a121428240b785d602da101c4ef179d066e1768ffc801b461c00640b785123742042ce7d2652329200ec0850e4606fc648401ba00a12148ba40158c464c7a006c521062a007400a800d0a660c4c00d8203016e0c5c0408397073211ec24b857d06324c7431c81b104ba0aa40cd8fff24e909761688bb104b90aa615481b5099e478c15d88d3107a19d43cd86b50cce0a140c387ee863302dc1898315062e02045df8398862f0aa40da83130406491c18b83cd09523ee4218419b85de084c06b821b0da203fc14f8862816f02dc0cd88b3055206d410985290a6622941fd85d30c9222b43228f72833702dc1cd8a930632066a1cdc0b7171a14a4290800d0362163c18c839a87c30c8c70a4319855206d41fa840d11c902de10980b716b2182205bc48907c22e3415481b504064c7405b83f50a5e0c64474452f855206d418b8313079a12a40c381071002053471643198b3e0aa40da90c50f3e1ae41f080b707ea025418c44c785d60f2693f91e286330aa40da84cd07c22e34101931d0a4214cc41882cd02de061c089880105de3e7418c849a816f12242cf804b07c22e3423d82a9036a080c98e80b70a5e131c1e480fb1fa213a429b84cd22ea431229bc187103e05343b944c789120f845c6847b055206d4101931d062e0c4c1e684a9098e13bc282876b0eda3e843cb90c511d2437442b82ed240e2404606448987c20aa40da8203263a003418b8313003602cc1e683cf0952138c2cf85370fc21f2c3e784ef218a0fd480a84888a6f2e3415481b5002a006c207852f19ea037c06e82ed253914be18a8313033618145d543e184064c7445b82130a52148418a853300060bbc7ce88a5115a2174324863b0c8a188c7aa8f7707b23e5a101c2a9036a080c5e182030a5214842c8852f0a420f8429b85c887c33a942ae82030426167c2f6860707c2066c5c68521001a06c41cdc39b1c29181e34d86068bdb157429b882e8abb080c5ac43e1905622842d388b2840714840068203120a18441018ea30406084c7538617062a0c4c30883990aba080c2f6883903ce3444749909507c2359a30bc52f0a4215742e482031d4918462ae8bbe8b9b079c752455d8b9a14dc006801b017615743bb45cd8b9a1a6c1018eac8b9b003400d80bb0406184429b90511c2a14bc29085cd06263a946888b8b1d1118461018c13001a006c05d8c7484c3083c130455d8726041a101c2a9036a080c3e487cb081222f2101c2a9036a1844101853707262f840834537842614bc290860d0c121a6c2e6420386ae0aa40da8315001a0c4c00d83950a6e0b5430882030d3602ec0818015003644ec18282ef01c914de29785210b9a0c4c18a839506ae0aa40da821304062ee475887bd1d660f6474a42038c2217ac29b852f0a4214cc3e48c2108121f2a05bc2a9036a14bc2908315062619a41018b8d0aba173433b839717f602dc30b8c60816f0aa40da855d04062e3433b80b717722ffa33bc52f0cd214842e68bc3105622dc45085ab18a9157615481b50aba080c5c682a3096e0aac2578669062e0c4c1e5859f0e3220ac45b88a5059a133433b87951f42437442287c71202000a3e3c2a9036a15741018b8d05560a8c2578313062e0f2c38c88a517f60ff43e347199b8a1814182455d895e19a429785210b8e28dc38c453d85ce176c062915884072fec334852f0a4212bc18983170aba0f2c2e38213056a0a8c25b82ab055206d429480150a66006c3fd83f5040614f406e80f302fa085c431c267060114f61898317095e218c1e54203842614f4101486385460aac18a831306020c14302886d096e0aac84e47fb854612dc15582a9036a0c040c3909d100102de006801b016e01ac33483130f7a1f2470a8c2d17162e823e4c3ef07fa1f222aec52f0cd214842e68213062a301c3de855d17f51ef647488bd0b5620c238cc52f0cd214842e684af10d220bc62a42a98a5e148445492770d3e1a7428485070552171c59e882f180a301c7e842a985520b4c10988a924ee141c284869f00361c642cf804b1fa20aac9a187bd1cd2364c1338ffc8f7b22a43e981570f791f4e24c88a88f7b14a429083150626162c44980028e33232c59e91530f7a3f42154c2d3115249dc28385090d3a1a7c2978521119602bc2e287bd0e820594154871906011ef615a88b08e3349dc17e869f0d3a14bc29088a90a12141c46580af0b8a084c18a83130f7a21ec7fe908f0e82211c5e481970e311ef64548015003603940ab81048f73084c18a8f7b1f320f647ab420384260c546258203187d0ef605783cc875f4c0470a42b79fd63fb2109c213036a22a48e585290a420c5c2998313056e137c59e8837079a16f430085ff248e23dc24a84990c72192400183bd075e055c43143198c760c6215bc2b72396084c0da869f0a5e14a4006801b0f721ef448780ba8f7b472c10981b50d3e0c1c4548157020d1ee615b87b90f92006c00680b52396084c0da869f11520c1c0ab8c748f73))) (q (q (ReplayFast.packedGroup 6 0x69c417c2851c1d079e0ce819f003a14ac86f85230b22167c00580190b56079c42f83cf010202ca0f3c19d033e007429585230b22002c00c80810166188c0f347f5833a067c00e87e18a56148c2c641e79a32079c70f47dd8fba06840d187e1057206740cf85fc8fc30bfc168819f0a6a067400e925d033a067c3dd801d0a56148c2c8858d224a0ebc41785031072125c3f087f49073067497147e18c461f82079c04b1fc203cc3ee82ff104f14c4291819f033a007421a8c868fbb067c0ce91d48f77387c72f81c119511ede06b821481e7012c7f080f305a214ac291883905fe1edc6e6804b1fc20b44079883905fe1edc3dd87dd1076148c29a863b0c46020441385851f2520f60ce8e228f770b4417f808102ae216c2c2851310ca123c7c147b78f761eda3eec19d21111eee3dd85230a6a067431d81a70fba394241cc8390f760a1418385310a46067c0ce801d086a39f241cc19f033a007429585231b99171e7078c990382394a079c00b0032039c05980f31a2e03dc75240f38016006407380b30a62148c2e3883901ee002c00c80e7016633d429885230b8e14c429585230a6a0064079819f1cae067470a81a1042e17fc0e18ea29073039c298852b0a46067c0d08535003233d441c821701e520e63008d1a906f002c009801901660082418c1a103460b4c9728023057120be4328623120d1f763ee86230f7520ae2e182db25c9207e17782d51fc1205e9678dc882030b4c00581a1033a006408092e48dbb437436e9060902713fc009801922aa05f417a80de901f039c3fd818d0fe1203626f9180900f060c4094801912a21f494a85d307ee3d9a285c4e10a1616e48e147fb830a060c3e047f590d6189447947ef853609ca3f0c62110c11f4e09e864904f91f3e1f891828f9715b487c47c98f923bbc3268efc8f93193c32a8f848f8f25f449589350b4624da3e2c21b2466181a3dec00f000a02d23dcc2ef14951ed6111828b04b11e4627f862c87d30cfc1f4477b9b3236042338d948eef0204083476585ea035c0bc4741891a0c7426884488e7b0af498a47238c4a475a38cc54b203510c623e84308b330f5c1ec86c30f4e1a3a015c1db005515c60ed9023005708547ef802b03ed07ce16c868883e307c40f982b88a8f01fc03c801e882b0d8c20a907722790036044803b0019148639f92d1079d10de2b890190b321482018c547086e00c233bc065069d18b626f85108b3704e409f83b4875700fc1e3833b0217155c346408d8b3602341d5400d801a042a30bc00d1de11846006877a8c0f00347e6412f801a04ba2d7c00d0b5d145e00685168bdb003481345ad801a16b22efc00d0c59172600691c88ab70034842442b801a10aa29cc00d20a51486006904a8563003429c401f801a007a155c02706be177a126c24d1afa0f6c7a1424d87b20f746b841af849a06bc2ad82ab035e15f41268c6c8557093429082ab056205349a68276819b00340a680390199163e210858b89a6480a2aec039066914de09a82768a6726cc3ca45218a4206bc126866b21ee4ce2290c24d0ab606ba25ed07100a10c7e18f84bd1452168c51944bd8b56169456e431f95be28d42d38afc835f09340d7806b17de2f4c0e58b86835f305c1268c03035e053425e41af982e093415582a306020c7c1558669182e093415183010d4a06bc2a68039092a0ce20d7cc17055609341518301175a1e440d7856f0a4106be12682ab0cd60ac40d745218c061814122852e897b0aac1518301063d12be2a48434848b09145fb44358c0a171a126c24d086a12ba126c24d180512be03584a197a6070c5ee4435849a10d425b82ab04ce496221ad0b318062fec1b18bf6849b003460b824d0ade22e42c984af098219ac336819f0a7215341e5860321662fec6058bf70a42301c5f983d907622cda126cc17049a15b426084af097a128486d88b92156115c1e58bff17f6301c5f98c0f07620db421a8b3889434d2c86484a0849b09340ab8488848b2f745fd8c07181609145f9452f80d62f4a244c06b17ba2f4c0e08b86849b305c244824d17ed14a629485db0ba62ad2294caa70baa2dba126c5930c062ffc1268bfb18160d841ec8b3e8a432fcc1ac8bfa891319ac2b5864888a701ac33582a30cd20ac42a5845324b90f3600682f103b6088c7e28fc302d20acc92a801f258e49c2109c2130eca06144d443b7a25a38521dac00d014e4b52015c00d0aaa00aa036c00d00da0082131c16304c6056a18ac315076a34c41d88d24876b0ed41db8f14862b3d6c69f83b31e450c4e733880f13ed084e0c38191133907ae15e91ce836b0bcc09e828b1ba1065e3228b4a801b0f344548495091214a40da85210b1607ac006916d0006205c5e585d3249e0fdc3d38797100e19a44548213062a0c4c7ba81970e810f361e681ea836b14bc0da81eb0a6606148b6880c8a6714bc0da85290a6619240f582e31152125432291970f4e1e5c29b8bcb11ae2e548a688e88a6f22a424a81eb04260c543dc8699100e05943a08c5b18e20f64626452f832207aa244c1eb0fa60f360c881b483d712241e68777001a122444688810fa606d4294853308f6125c32488870c8a0f7c0f583fb0f72226441b86a48913003443a8b8d08f612240da8495111a221c27a8645084214bc3fa8bdf0f5240443da84708a5f) (ReplayFast.packedGroup 6 0x7e005801e803307c40d8401392be061448c400b80160a1c009819f033a03cc00e852b0a46373442b40138f62002e0cf819d01e6007401885310a46002c00c8013004221d497280af004618142e240138026006400580e7033e0674079801d006214ac29185350346095412b8113024a186c31c858d0d361a6444184c310d6475c44440198016067c0ce80f3003a00c4298852b0a46068429a829b05420a8c3ea801905ae0b6441284af0b220204413886d05fa407c0c987ba80330a6c15187d500272164005819f033a03cc00e852b0a461644040828510ad002e0cf819d01e6007429585230016004c00c87c0802703cc005819f033a0074295852300260066080858c802703cc005801300320b5c3ee40198026226c079819f033a007429a885924ba1fec14285e31c61002e00580190042209405987c10136087a17ec125092e1b1a0c9c89b0c42220a079c28b032600c4295802105a603cc17e41938a4614d42c1863b032614ac0cf819d1136179c2c887fb0f76020421945e78326160c44d85230a6a18ec3fd819f033a387c72f81c31d7d0bf601882fd0fa9160e0c9819f033a1f4c3f091a30046179c3f188250102225442c81a710e2160c70c47d3832600c434d8699111e1f4c96746c798ba12ec8104245834e2f8a0c9c19d033e064c8d187e105ee00c436382448327064c122c2f7048a00c20c9c2f70062064c363c6990fa6205a0c9c14b033e068c0c9910504f91286273928480631284018819f033a05448ea45e3833e397c0df8e80806336740cf819d23aa12843f38e611c4614ac291859121be0d5c1c9838b1d223ae474f80310ace1c5c82f86c70296378a266c4cd091e13b41fa85e2907f0b9c7d947fb8c4621623f8c495097d1ec60c687b088671fec21987f122da223a261c2e30f820ba417387f1098620fa43bc4ff214d21d60d0819d21e200823e9c52b033e14d40d182f30fa521b644d85ab10ed21ae26784d511d908260ec820890d32ef47368e35038232d2432c071067e320a431c4cd22ea45c2430cbb50f2a3e848f9485fa292463a42ec2831839216e17a87fc90af067c0ce85c680831cfc020845c909b139c346484585c63edc7fb48438ada20f603483549077135408c84428f171334311878b200920de2a585490d0920d605285c90bda499a418c1670b920aca415c1fb103f228c1e7466d822605ba215c2f103b60854811866b0cda21ec21585b71ff115c617881db042a06e433482db0ae217240b3926e8ae30b6c33482f103b60acc82185708b9b1734688447789ea11da102c2e7040907c603581f08a171a64285481b82322382192c02f064915061b68540902701ac5ec457b80d62e122a7c2d90af50f0e27e930c825f0a9c097408d87860232105c54f04150a661658298900f0b9c7d841ab8a9206aa15ac18f255d04be15a812e816b08a409c8d20804702d416d8023100d02d616d80b4901f02bc88948078342068c0c987fc900314cc7eb47fd8cd24a7a122c2450d491fd624c908a8fd7126428947e7833e20f473081c31d85064e3fa87e10fc6179c0cf819d234602040c9889510e2160c400419382ae179c13f82df0fd6130c40482c10322064c17d47e38a56148c0cf819d23ea16343f182fd00391f8e33487d5906200822f3c0130bce1f043d8c1910fc645b43ea45e78026206c3d89209030e1f520c9c5e70e1d02d62dd92e48027004c05a923b01ce064c21945dd85b6177210fc19f033a33fc68581bf1a19079e7678e7f1d9a19340aa8eb282ef135406ec1190e45004e27080130d3202d40f3880e816b02d40d0819d05aa07dc0104013a52a004c00c80e702ee03740cf81a10fce087c176880e8fcf05dc4078be90b3e201c0c187e70ffa0b9c6d14177816a039c33481a103460594409881f057205dc67a481f81ce13fc00c829b252e364a40dc1650cd2207a05ac0e700160064059882b01692026270908a900748c47d547eb85820614467880881e74b9445c80f28fc706140c687b08047008c97242458a6a14ac324819f0346091413f828304ea0a6c17987dd030a1faa3eec1a3033a1f72122c24522da061440d4245848a06148b68808848b0b8c32291970fc61e9c3cb8fbd030a186c0ce916d10060914092828b04b5208e26e8821892a422a3f1c4d30c4212048bb47dd84aa049461245fd897e137489845e791b626cc42645598f2e45ba261c19f03420bd43db44a1833e06747118e071d0912262ff8e1c80430bac010443588960f02122c6230fd5008625080210a56148c2c8858d0cd214c40cf819d17a6122460b90df0716180c21a824489430084079c19f033a1284601402181e60b54010828f06010086079800b0032004c0d081a305aa0ae401080bb263a12c4025859f0d1a130c29585230a6a18fc2ac85e7064e4b622acc0f30016006400981a103460b5415c80210176012c2cf8be9106e05942ac8db90fc515660cf819d0bfa067402582d5060212c42cf868d0a4614d431f80130042130c25c81650a5603ec96c8327215e2f14818814b0ab201440d387ea83cf13fc28840f3851a14ac291830101e61f742c682d1104620ec0f387dd833e067400e41e7833e06840d18307224a180c41a8fd7042e1e5427788211f420b9c88c869281e71f7418082d101e6067c29a819d003a49740f3886b1073)) (q (ReplayFast.packedGroup 6 0xd341a7851b000a0cda223c4470c0d179e24385e68c0f136418783110c0e1c1c3d682e3030a1f52303c4fd0fc5111e27f84470c0e12fa3a9c311061e1f0a223d16d088e1d4c1dc88a7090e23aa3a9c3b9091a000a223c4470ea6061440a47538ea6061440247538a72181c8cc81851039181e23d844707720c2c188830f0f6623f445585af09a214e447f915d11b220cc27c83ed0146181a2f1c4f911b117261998e050aae1a122d7c47b092a1ecc4754447830a13648b684468b070fc41f1444785c61ffc188830f09f217221dcc4470b060ee422385af11b10ee62f185eb07720bdc3a986a30a2611ec3d94753888e160e27087f4888f0ee422385e30b060b8c40587b30f9a11ec094808102c209fc3ff82c11089178e2c187530ffe1d4c1dc84ff0bc618f447388d50a72120446c47cd89ea465c88587b08ea71d4c3e685af888e13fc485830d061e13e42d7885521ba176c3d586b707d602fc17990ba8b5f111c27f863d121613e41dc82e306220c3c3ef85af232d1f7e4258bbb11d51f363a98583103a13e41dc82e30b060c4418784db0d861e9c3ea47538b06178c40a83b905c6160c8cc880b08f6179a2f1c4e1088e13fc485908b10ee214c23d88fd05ce179a223c499088e160c2f187528f670b8c2f347538f6620243ef45e786220c342f345f98c8a48948cb45e78c8a465c27a9224888f111c2f1c18d0771177e36185de888f160c2f387b2877317e422387b90772178c3ef85e789fe18f43e687fb09021f422f1c5e309f213d446c45e38bf2111c3dc8bf9017e13fc48585e308f646bc289869f0ea60b3c2f34753861e1d4a2f1c44709fe17e431e890b1cd204a43dc85e28ea7215447388d1121a176c17385ed87e245622f3c63d0ea60c4418787090bce1e542f645e38ea60c4418785e30ff6212446a87c3a1ba13e48a045e386220c3418785e28ea7136c26a88f488e714ac3a98472888f160c3e1881d09b617e41dc87b306160c443f088050c4245343fd879b08f61d2c2238081022604640b1828f0fd91f0e2fc869d0fd517e61dc87c30b061fcc27f863d110a44844208311061e13542fc889d10ee225c44584f5228245f22fcc5830fe613fc31e888509aa0c2c1888621229a1e6c3a5843f0902222a2d6c747087d148e26d830b0622188421f43b98b0617e429185ad103a39a427f81290c7a23d426a83b90b06207427f8311061a0c3c8d7847b0bc723fc27a875508ed0ee62fc85230b5a160c3fc88d1121a102c1dc45ad859e1f9427f87e7102e144c8d7869f0bc613d427c88fd0b5a22ea40bc47b0ff7136c1858311229a188483747e78fca13fc31e8e690252136c3f388bf0b5a23c43fcc69f0fd51f9e31e830d235e11ec475847709ea14ac3a947e589b6160c188830f0fc220148a687950e121f8e27c87fe8fc3160c188830f092618f428984e910161a7c3ff87070c8a20543d68fe48fbb1a7c94347d5a32e202a291c5f9113a21fc27c830b06220c3c26d87090e5a148c43c83f30fa9148e26d85830fe613fc26f850d0c7a11ec29188848fa713e4186830f0ba64a0a2d6c30b061e102c2d645f98bf21f4c43f47d5813a0eea3e9c5f9061a0c3c27c87d3112e174c1ff83e30d6e1eac7f2864511151f4e2c188770fe517e62c187b90ffe17e48ae931d0fca1fe421992510fd117e63dc85830ffe20541ff85f88efb1d443a345f98f72160c40a8be90b3e0c3418784f90ba60f8c38e877d0bf10ee6185830d061e1f4c44e887910fe0ee444b47d386220c3418787d30faa234446684f90ba60f8c26d8e428fab0c2c186830f0faa2fe405f84d9013a0eec396871d09f20f923eac30b061a0c3c40e88150773135c2d185d309f20ee46a283e28fa70c2c18788e7117616b447147c1874e008a2c1c583061a0c3c27e87eb0d3a1a640c2889710fe222c2e98fa90f521eac80886b70f6205cc1f547b186220c3432284788c23184492746f99f5218462e991628c0f37641dd45df8f4e465a2d7c4db2281160e2c185af09fa0c4418784db0e121b0c3ca87a70bbe3ef22f6c5e3187a23c22f3c8bf059e178e188830f09a61c2491145df8c9a2f7a2d7c8e711fe1264289918f0f561adc2ef87df010216bc05f81048b5f144c8c787ab0d6e13ec186830f07d6174c486869f0b5d177e27d830d061e030c1f2818907fe227434f890c8b5f061444e45838b0616bc47f45c9a2823fda2d7c583030a16ba2e2c3a9020116be24c84fd06220c3c44588d909b61c1c3d685131f521a7c47e45ad8b4624f229cc30b06221884269906f1769127629c849c8b3713dc188830d061e112636184488b0713dc188830d0ae319142a3c4710a7340443d4918e8a470c2c188830f0c4244fc3ae44498ea6148a222c445093e112229ac1db053a08a40fc8fdf007a007a298c223183514ae18783110d85127624f849d0a471914238451789c21a32261c569000512be15f82fa886f04f43bc8159019e034c080443383b21be21e6ccab038a39821dac0af210d0bf67fb83ff1fe1002e00585708563002c41a42a3801620c2006c00b00190a86005854684ab002c2cd421f801610da066c00b019907c600583cc8347002c1da41a1801618420cfc00b0c0d067600585ae8327002c28b4101801617b2079c00b0b5902ce00585de8063002c2e44023801614e2010c00b0561) (q (ReplayFast.packedGroup 6 0x1b1e24686250ccd17168048c5d0d8e36342e242279fba177416d85b91fbe00f41138d8e84671bbc15e82e103b208cc951430f830606344ed40c181820c44187916d0306284a187c0c10e8a2dfa060c7530fae47dc3f287d701820bb4188830f1f3a1f8c0c189a7182a272a3aec51f22450c3e3eb8be70181030e3de906c81831d4c3eb83110eba030434f830f2316060c06140c18fca0c4407080e3018214a46b5475d8ea61f5c3f0869f0f26462c18881830eb91e4e3a987d70d3e0c4417792890a1e292405c87930fa2173c6a447e186221f943f187e10816060c4fa47e5a2da1d4a3f1c18314211f86167818313723e9c4fa47d7862206343a9831122da060c4ed475386221acc17b875305da1d147ce8af30c463f5c3cd879d0dfe1bc45f38a6f0136091614282448fa7048c0ae47d18c46188457547b385ae1ed2359c6b3031a0c423d8d0dd16d91d4e18886b30e8a2acc8c387528d670c440c78b2a818b1acc18140c1818226e406289fe8f27027404d8a568ebb26e44fa8767134d19ae2d185a514ad1466335904286070c0c28c46b386061aca3aac2ed05a6076c3c9911c844f0bd40b285bd05ae076c61786cf044e21ec05881931f861f12061c9b913fe27bc4d340c18182030c553443f863610fa2ecc5d90d1e15941f145e38bc63e923a9ca6f13de2db23a2c18f06211cee311885c8e73088c64746f98b024864142921a86231be44b28311030a1ce237cc3112412264c37c8e0b12a91be618886f90e7345b448f46f986223f5c3ca8fa10dc23eac2e882eb23c60a3414e829f224a41fc4c880bf1f5a086c4a2459b8f361bfc90c4311931e0c442cd4611a1f618ca29ac19d0a690c461888945131e0bb42778187123e3e744aa82c717ce24c490289931fae188c3ca879b23c604f41468fa10dfe0a7413b8643034e0a144f386928623263c188859b83222592295c5db07de4582188c98f09de061c48f8311132211248c38930889317540ec883f065302fc3bc4311830e247c1778f9d12aa2f6c4c98fd70f2a3e8486e8982861f137c5ea4041835a4394020430b86521e8a181c3030616063c267830f0fa223bc308430f8616133c242844886070c2c0c88187099e0c4418787f309de1c1c3cf8303103a0b3c7eb8fbd229e1fb430d880505a245ea181c30b030e06443f98311061e33b43d3828d05d60b5418190830d361fa4101881486170c2c295889105820b8c143859b0e1e0bea2cdc30b0a5622441718fa1232e23e2295c52b0b360c2c47c84490eaa11ec2438129115e020414681608b370c2c26d9205121114ae18587d7061623e4185852b09b6242426c88c9263a240c32288dd0fa61cec7f2452b86160c44187859b0e1214ac3ca873911ba1f4c481927706161a6c3a98909109e3f5c146923d10cd166e185859a884f02fc1f5417f8966109c091819f02fd179e044815b219a00cc00f45e38d6e1eac86e459b89f223722b8c4ed17f914e61fd85048a47417423981a102f112763bc84738772033c00f444785ea067c0bc43b981a61ab2186c05f1b1641a2185c447093a0c2c188830d09aa179c3a38523077211fc2398441087e04a408981190c3639a440887ec87730ee48b687f68a470ee40b88003061a127426a847f08910c3629c8523088e1274186830f09aa178c295873911b20f941f180bf0ba2176c42582ed205a44ea29cc447093a0ee434e8539093a13542b84523893a135429184470d3a12741dc87e30a7314e4455457189021122291c3b90a2611ec29188ab0ae2144427f859b0fed15c61dc851308f6127427087fb1169148e2b8851109d2144c23d8449088e1274188830f11b20fdc1f688fd11861d7498e874b0a4623fa2b8c49d09c215c429cc53911fd15c6289847b0891111e223857122da1fca2f3c311061e13d43844571888e222c27a8311061a0ee443984870ae1127622383b906220c342f384f50c8a1be443987b1090e136c238889d20221ea424e87f310ee225c7f2887e893b0c3422383b910e6121c24e46f98772179c8b6874524121be23a2c4f506220c3c26d84490d86121c3d387e08df3179c1dc830d116a2074243849d0891179e37c88c311d6137c2f388211015179e223888b077222ac24a88d90bce16bc47e46f989b21ec437c87450fc61f9426c87b10fc623ac26e87b321151f961dc88ab09b20c44186830f101613f436188d90e720fb41f283e3017e031c2e8908f10951f8e3d883b906220c3c27a84490eaa1b0c24381290f4e39a43f0d18f0fed1d161dc88330e8a20a23d8c447077221cc4458745890e112237cc4d90df21d1427f8e6902521d5425f88ea8eab0c4418784f50eaa1ec23a2c0a309b20ee43a28449090e000a3a2c4d907720c2c188830f1156202c27e87450e6623641f683ba8df3136423d86f908930c44186830f09ea11223d9c47b09b239a409484730df31254475447389ea11ca308c84b0ea623622f3c4fd061a0c3c1fb86f88b5f1a7c2894539891a1fea223c44709be18443d982e30bce23f40c2880b10ee422c2d7853911fd11ce188830d08e5111e3d9844705c6179c46146118f660b8c30885e711b114e624685388f670ee4223889f000613fc8d7847b0f6622aa3efc6990ec11f56080801f066211623e6c6351fb918461fb86108f8700fc2f2461189f20c3418786108c0f) (ReplayFast.packedGroup 6 0x1c4638787110e0a1b5c3778221118117ee080815a84670b8426c82330bf628c42a78a69030a26a47dc84e914de29843bfc3a30bbd17ee0c280a303b20b0426c82e10bf60b64111828b23da1c4436b86ef118117ee4e683410bb62b92119c2c104660a664678a6e8467136417081d901460a64119871110e117de1798c8e84670b0436b823302dd17b60ec82bd050621c438886ef034e07a20c0c33d073900ae0158b63050206044fb88ef153e1a9c454428180562c4c5b1828113ee17b44778a9f0baa0b8416d86691f720d0427481d7179e31243d78adb0e2607aa2f6cb6311de296454f81d90baa0d067dc877909d221e2140c02b030305c4189402b805606045988b33059e0a044ee91d1256623bc5464281805606045998b31059e168c26b91ad11f50606015818503020a044778a14850323bc50b84d710e623d43ca4181830a00ac0c08b83142a2adc16182810bed060601586a70682135c2d188730f2a3e849278aa9114e0604765434191522ae2015c341100617ec01589dd05d22cc400580bf0bda2c722fdca8d23a22cc42ea8581179e1eac3c0877f0bf5200e47c880311de2772401cb311482169c2c091ad100523e65988a8d0baa2cc4354921f20c63b423bfc3f116390d061a082c111f117de3bf906086830a1c354834105b606142fb8fb9095240642cf8e4916da23f616088ce8bef0b042fb4341868229d415f88f9850e4ae45be428184fe0a0457c88f785e61ce21a0c341107f0614160828711de17de17188f705f50d060c285f70d523ee43bc84e9017e038c1a0928f1da11dfe3878fa121ba2dca35dcfb90ef22dcc27480bf0d7517de16082e3137626a42ea85a7014647fc37686ef1f421c443bf86910bee12ba1a0c2e30baa20fc1a081d914c123de38788f59f42493c50048f3965623c64f2919d103504ee0c28a14826f01d400f402b8eca0bd406b8137027600aa476c71311d70a0c257411d823a048400f48e981462902473c4f50c8a4794472d013229d23761d185db11b9238e31182c910bd238627a8645143a479246ec4d10c8a450a46dc46d07d5236640d919d225d1fce1d184f905d2232a23bc4210fe50ade15b9196884f0cfc2ed847708e204a4252842722a9235e0ec86ba8a6714cc7f648d585c647b2469c4fd119117b61d185d30bd923463a4881a919b13cc8a248cb89a2177a464c5db018e20fa463c11322a1230e4d986fa894f44bc21084a69183425c0b748bf89ba116a45ec03103f522ee2c2807118ed22de0eb888a916b3814823860e81e703cc80c45df8842177a459c69d22cd22c616d868d248a496a123c24724b522be16d85c10a961a32456cf171eb20dd466b425fa062097c96247e783b60bc43f348ab873e15b41cb48a981c6229e2ea8ed08687188c1428e8086830e8c2f640c586820d0c06248a587f6174c450c6450d1d227e54290dd16191bce93d8b6085130784379412d8daa1b64096870883c70a240f1489b87de226a44eca6b16f5226e2038b6e913307844454885855a0a7c12c44b18cd23f140f884b122bd08fe14b823e825b1d2c0964771910a1dc2396c5a70e59225e1d185d316863f923aac765121612dc0b2875489e313b4278402ba04600c416d8ffb0055225618d8396912700c42a2472d880e13bc26585d30c661cb43978fa10eda1dfc7f285050ca217d2448c79f0226484a447c5530aae4c8a446c9ab0b562862386c5d30e19222e17890809113028c488488781a2035400f406d80d601b2442c78123b11c3605f87e88de7040c08280330175128e16580a30b4e101c25186f323fd128e265874d0e1a128a343c69b05aa1a1c2dd81fd191607e2441c40100052206247850490ff0fbc436468f89de2f34347487d88020fbc204896e90ab063c492471f854e2f6a181c71f060520d62d185a713591f962e989b48faf1f943eb4555808620d2295c2e70a5500662aa8018805f00bc87947e987de21522a2c2db0fd10c361c2830c864b151419240e981ce03a22ccc4f90b310f7e23e83de8f8b0bd43e241f185ae07c243cc0bf107d21d616d85bb0d1904ae0958b0d07ea2bfa095c401025521ce2d192a4884b10941814871857e4182436c2e70bb62f3434a486b930e17544a048678baa2c7a3ebc7d712bd21761638a2480db076c036485b97ea3dfa1e6c3cd1d09216601c833a90af36c46d786591b3d215627691828ab7156c0fb42b98472324a036c1b90a6a01b415c467f8ca619647bb45b18cfe16c486940e9809603a42cf91528a6b08ac0dd853490a71894506484f8a923f9a425c4a92179212615681110ab521060fe860903be4cc241ad12b1bfe1a32419c039006a1162418d26b03f920ae01c92fa8d97146c3654829a16a07ea33cd2150cf1209e1bf8373197120961fd8960904313b41d183ef07c920761fd8958902f25341fa8950902b176c4d8480b83b6216a058c0b110551fb601c912a81531fb4054801e90130e741cb854d06752016203895e89e313c44f847ffa1422b243108ac08ff725e41f789808fef122c48e47ed8fda007a3f9c62108851fb62ad8bd68fd316ec7ef47e784521ff23f2c3fd08122c323f1c48b13b11f865ed85bb0d361a1c15381f9060e093c92d47d787de25823c9d0dd12c11d4e2ed8faf21b91ace0609205061f0c44187916d0d651d161938493072d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x231c22f46fb89da0fd444046ed81c64132374c48511411a165178a29090a191426586848d8f13bc2ea85a71fdd1a1e05785bd25be203a342c3ef0d1d198e1f7850481a702bc16b85bd01a517b6019909a8a470b6431a92570ec112c61fd898887d702bc2de881f101d0f4e0f28ecb13d64222172c4db058a028c0f78fed0f2a1e7c38286b913850ac631186630f0e1e243a8879724710a06172919484e7138c3ea425184aa21cc0d141ef8b56028c0f78fec849f19041e9424383b2234a0b6d1710c4e04640b641df82724a2a0e4c1df1912392c0e48e088277077409d41df83be070c0e78c9483bf39cc0e08ce883bb077441388ac83bb0db41bc837b1979074e66b90c106ce331a09dd30b19a902ce4d481a7139901f6003911680ef01f403b801e808b14dc139402382760b6c14085bb00463f74407917303be1b1402292e70166093c70085870e2a15d40408e58808b0a0409d8023101e16ec36280451b1e3f72011c13b05020b6c3f0813b0502008c258813b0502008c97381d3151a2c4c59282e7163a13e446e8b2a835305bc089815d02b2020424d41a182c209440ad40d383f607f40d482a703ba06840be81790966034c08e884883a7008c460818503a5008e09d8281004600ae00580d511260a8c3f3402382760a042dd802b087e0ab415381dd0046074c1dc852283030ac48fc4023805604ec14085bb087e077c2728875004613f41748185151a2c4c58e83a3018e176c86e91590f560fb435b8b0707d6020424b8587030100ae09d82810bda00ac0c28ac5164a090c04a88f2848704ec0c28ac5164a04643128285058e2c4c14085bb03f6069412187010e6a1d043bb8b068bdb16ec16d813d1f720ee4254887510de496c15682a7114d00ae4ee802b13ed177e09f8139006100ae01589cc83a7074c4ee428182760a0416d91e2888b3d3c7968dd31ed510fe27288b0850304ec988828085331a6c183871f0d0d08ce3c786c683a70bdc4fb802b0efd04ee0e982d90532074c16c8233027647a430d85b9248a4c7421f89dd164a0ba426a832f165510fe09d823303a60b648f4861b0b72491417181851412283c26a832f89ea120421091970bbe1e9c1d08749087e4b62119c13b03a608cc34d920a846708cc0e982d90533088c3bc813d07720a2c067811d053108ce47c89dd03a6153c59282e909fa08cc5954299a4820562119cb131c72232a0e9d20503a628c452082bd0531074e90281d3059623dc56241d3a40a111409d81d311de1de409e83b9017e21cc197823310f22c7459581d90c8a201a197c4e511d5074e2f6844502761c4454681d30b72069c342832f17ca4ad2342c4e50d0a182c318862b03250cbe2dc84e5065e0954439873900ea03540dc91a30c0603fa197ce150b720f3c8048b1d065e2c1c2c28e190f0a436c70e83d91745074e38885ed151a111458980a3050a074a22ed3030176040486741d781a22c0a0e9c9dd03ae074c09d41d797ca190483d90e5214a117468a84971005074e0d382f1058a388c7078cff11861ba437686fb03d22f8c0eb88c9036e09a40e9864b8c963882464c215042e03ec30191a291870ba47d0919716551c4614181850e2117b614285ed13ba13f40ec88c916391fbe14e87ee90e708a408f91a49007161458345ed90e21c3c7d090dd030a2802222d205088a2b142f688ef0ef229fc5729293017e235a2f6c185139911162f6844511de2a345568ab302ef0b8c0bb44458276200c2dc8873164a189408c92190e021cd435c89e5012a0f3c083831b010211142468b0690e70b8c16281851412189408c8872900723e45928b130c4a44bc08c82f88bdb04ec4018fb9118616e484380950bda23d2461c233164a23a4589423384661cf45ae480390062c943128119163a230c90c4803830a282408c86250506200c43848f984660c4a47ac8f3164923a647488f290f321e454648eb8b721ce60d188f882830bcc1dc814102f104ee39c813b240a2cc245cc56b1171235632083d501f91ce69028738907f0a140d3858105c11d4e040849702c505060a081a302051ce609d91ad02762cac32286a91da2449c76a46f5890e44da35dc49718890be6805921885c339ec83d8e0e82770be447782e102750be61708a75156e07640c286bb14290b8617088ef05f21bd2170c2f914460b8416086f514c23fdc3d7871323fa09fc1798779027a02fc5378753036e467c39e8a308deb0bdc10942f9907e0be21e9cbe513d60f4a17cc2c111aa0bcc17c828b0e710be67dc84e90ef202fc17c43e987ee0fa217cc6f505f223ac47a8bcf156523ae3d587af0dee1c4c475820914fd23d614188fa8deb47f438786f52572082455948d5830a0b0447a870f11a923ee8be8a7e91f30f3c1e883310752007a039c35700e51dfe16088f711821dfa47bc8cf15e5230614588f687630ec473b402b805608cc0c282bd045a0b6c2dd877f07723ee409e877905e612a4067887524b60ab4453886f0a470ac48fc8522916f19148a38c96914f431c0de827c8eff233c5074711857e1dfa119c233058223bc453821311de0b8c14380a309b219a40c289cd05b20a2c8f6871117da22da453c283058223bc0c2877fa572283a119c23310f229fc2a78aad09a20b8c0c289bb1f7213a4559877f155121e639e8ab290e747b4401cfd32431) (ReplayFast.packedGroup 6 0xbbc146813d23c60a7415d82770c860f7c08c858b13121cd43be881a87bf13ac4ad895111ca1cd21d0c191031e02d44a5896b02320f7c2c541e18322063c05a84e7263a16e44a581e112761e4c1d083df88420c3a0f0c2f5027a05e2050c18f022202844c58311114a26020bec3fb0ba61a3a050c3ad022205f405a818f032210c4050831108420bbc0f0813d02f2167c862879b0e960f7c313883a87bf20744a840a1831e0c4405a818f09d614143b68797088610843a4883b0c52187c43188f30dae279405087db13320464220876b0e3a33b43bc80bf13120f7c2e983e9074a0c0e19086470605110e4ad89591f8e249a218c94b12d225ac277882510c505f608892050322063c4b4830f02fa2582088c20d02210e8608c87a70dae1d2467689e508820e8404a91be8683437446887a684531414468876c8443174c7e392ad0f29083647781b785de0a348f1829d191d04464778111056e06440db80b5041a28f458c8b2921ba1e9c3cb87ff260d08360c88119041a43741a087a717d6110a106cb211636082623e858e836f0adc5488a8922e21e6c37f81190c4e486450d411191de064415b82c709de06dc2dc8fb9077204f42599087109602540d1831b0452044408992cb02de1b5436c8fa10e96082417390dd1abe1a4a104ca8924fa2a2a0dbc4ef056e1de409e82f3017e10c417387850d2a1e9c3d487ab0f5a404437b874d0d6207649518209041a08845968b1f164e06dc463827c8d6322645218539147510c65448a87151e2a2c0bec3fb086102d6267822d02fa02d2221c19114890cb620083f513e102d60c38e0b045a02d491086b1065a000c449849a865b061c70588d304460a2c221832d0985110e0928752865b08b405a86b11162325c3d490110f4e1d2432288d301020b9c0c38e0b244213ac210832d08e204a419e815902260e6c220844312120c6c30d82d911920e62261c19113b1126e0c889d6816b0a2c469849b0126088c17891db023a23ac0ef8139016a1864975449b8516382c0c388d30a02084c24d922109de088c8ed8869035e130c36682d912111b360b486cd02c521a6040816312060412305c1910fc5126e7058e67030e234c280821308f613bc11187711216182c24d84c30a9e2422305c081092e041c08280d125ae02ec16c9227007a1a9485b88690422182a485c19113bd24260c889e09207034408e4121824201fc0b148d3845a382c2df817d856e3ee41118779036a0a2c8ed813d096603645e3811d0376083c108890282f305f44698178920f06443eb4905857e47b2481c1111203056486387c5006e096a0f0c1e1133101de049807691ff063c49748fb9fd6453247cc18f122123de28086a120ad23d60c7891c91e7063c49b44c39cce130c04b48eb8126229c06a81a323f2007a3b8c5a7080e1dc428248e9935a45344d2466b94e219ac5394899947a11f451f46cd84460a2c0b4924084af095c03581688a4745344ec44b1813a026c4d041698446476c0b4811c864b3b7c2378eea82d305a444c402f864a1b340174413a63a148a0f0c4130961024e0f080d10752029c049407780ee041408380d503450e9e1d385e091bb0d9479f417982f205f484d908691a7421c01f884a91934b6c79748c78c861cd2416c1db05ae20b205bd2c3218e02da461c33108bd22c67058826914f04140818075034522860c78922826f01ec09b400d801a0582449c4ed07ea21b2440c5db0baa280a43cc0af0eee1a1a433c48b1349212603d801e904f0adc40fc191030e276a40bc9df07f6275a401c6b1056e061c4d746b19c161ac2382c187031e244a358c2b7030e06444d842b78d620ee415b8191118229ec177828d027a478c93a829d0a6d1ac615b81910d62063c49c46b1a336063c49d46858a4e497a1a0c5db068114ce5198add1fda2bf215bc2b7100611ce177850108930a34228434183b20d0215bc4491182064415b83eb230e2af42778abf09960fbc1d190dd0bb61c1456142b788922304401881724f60ee415b8a2b0bb61a1215bc4cf05ce13bc0ec82cb0a660adc86e87a70f521eb435890110e9a088424286450df621b439a83ef15ae2b2c82e8081092e041408387a3007e11ca15bcad5056e2ba2299cae315ee14cc56c4817900611241dc927b1182133c40b90dd0f4e1eb436b87970e9a207c51a82cf218a19d48a786fb0b3e186c5168701144d207e460844924f60ee440b90dd0f4e0b9c17781d905961ac4110828d191d205e1738a2b15c62ba40ec82cb192e1e9c3cb86b1218a453c110859f15c2138c82e873890071124460819109de133c4018abd1586121464b87ad0e9a14141f78abe9007133c17384ef10062afc34a87a90f5a40443a686fb1576020456186450e6a2b04193849707721e8a382c7a70f5633b443686b70e09200e2ed8abe889323040c781911296461c4608803031e256418884eb0892249a401c18f118206444a5831109d60b9c2678485192e1e9c3d686d70f2e1d34282880324f6256a401c9270596133c18882b7229e43147de894f12a6167c30d8701081d1f8604e809b14511f5670686d08f1f00741ea8e588d5b018c356440f902e103c1fe8acc8f0f121458247858bb6219a3bfc1a3020d1cd6267842108fa0f7c38fc59908e11c461d18ced0e0b118c1f1470189c6317419390090976)) (q (ReplayFast.packedGroup 6 0xf7c00183f5091e21b41f789b0818b00b405a81870986021c2df86250232140410980c507ea000c3bb809505f227921fdc16102b2125c09343ef91d60ee609c8872825f14ac24d40ff805a16fc0c380ff005a0fbc733819109de26c424d84cb244221fa07fc3ef005a140410980b5010e0b140c8817f0772061c38580031cce132c27789d701460e8c1fd890909ca1bec3b5876d05e21c2436b872f083e05bc05e81130636117c318862b032603fc10d81bb025d0fee2d586111fd90f7e0408497064e22ac27185b90f821aea0ccc48f10fd062e4f184f113f60cb400ac48f002905fe0c3802d031626744ef819902fe399c24d80a30e590666016818b099e277c4ce84ef0332399c2d38407014614143b6872f07bd0666016818b033105fe016850302fd062e0c5802d121602d404385010426126c1718ff711da1eba1dcc187005a0fbc05a80870a02084c30583b887df02d401680870a02084c95b81a700a204121efc6330935066640b8198879313b429c43b99cce133c261912f0dae1db424d833189da198a114c4ef102e14120ccc02d02ff02d4062411793ca130a062c0870a02084c95b9318810f06440c389c0808f061c4e3402d808e1acc0bf8087005a031420483fd14a50316023892b07de24b2016c18f010e011c0bf80b9005a02d4062811701460fbc4a8828d10fa125c24282851a39045e275813d1f720a343bc84b3095225dc05f83f512da125c1e488d7127d0316043804702fe241a043c3b9008e02d404384cf022e03140c784eb008e006c4628936822f021c023818f033103160c78926810f011c0bf83b909d6133c165818f018a0bbc08b8bdb0452028c24286450036141434787db0ed61db47d0871d0dae1cbc3bc919702de262405f8086845313ac00d897e822f0adc9288485045103160c782cb02fe011c05a825d0662028c26784eb008e06443df84850c8a1414347876b0eda1de47d0871d0dae1cbc05f919702de2584043c295022e04541d185d7104202f43198ced010e150c21180c4866306444af425d831e06444a5417f831e05fa0ccc191125105fe023802d07720974177931d06620f7c0cc8047005a02d415b84850c8a103c193849707d205fc2da863b2132149c7c686051a0d0f7e271813d1f720a3425984b513120fd41ef8974866302d401680470772133c12e931d09d60fec00d931d05de138c27584850a0a1dac09e8fb91f4221cc2598c971292111c050927502460cc42bc90c708bd0fee27184eb056e256c242931f027a3ee430d8873088e12cc09188c287bf125c82a816107921f5212ec3df016a00b402383b90a0209742818191129625ac4b083f50d4a25743228623092e0fa47c68f8b0b6a426212ec047099e13ac05a825d1296006c4b543df87be0ee21f4c4970b890f7e2dc8047027a0bcc0bc425d899e13ac171825d232d0f260b0883305c90ee623984cf008e06440c783a592c225a424288a482ff125c19384e318ae05fc22b42e5888e047c0ae40cf83b20b92023c047005a033c0c888ef074a10ba067c047005a13ac0c884cf11de1de41dc813d074a033c4398101003e01ec21b815b04fe11ec24b812b0a0a1dac3b78fa10d6a19148cb86650b0a401a1d2c779077204f414680cf10e6212421b434189d61c42023c02d016a011a181c303192d093e2418892808f138c7dc8779077204f425a80cf04a221cc127801f020201ec02343038ab21e9a114c0b5124e25444a7857112b5078643585db0ba6251a0ccc645090a0a143c5412d850a1982050c28d079100b6050802d025a063c4bc819912861de405f852b13010666016812d11fe02840c789790146133c3fd89810746066487e898c833304b4050802d11fe063c0c8896309de25e4267925113160fa43b8412d805a063c05084cf025a078405a920507bd04b60f08191031e02d4494894b12be13bc89786d70eda1f5c282402d814202d40168191025a2c8c5ab8aeb14ce23bc55582e703b21b1c1728b7524f62dda096c191005a0284267812d0332121447782b70452297455282e703b2128c1728b6924f62daa114c4eb07de21b42828a1f0ed61db404b8fa10e3a2ac444b927b155d066658c88ef15120ca4295412d961e12145a680b511de2a6c4498b3901020a3409e81591752041a016c0a1099e064409684ef005a044424588ef033208a41f7889b14be49ec8f88b70845314143b686d7225e297c4368a2083332a745a790dd10da1e9c1fd879716be45c4379402d89de11f421081110232162c4778229005a0fbc0cc88d914c906661f7840724f62364531402d823200b454c82e70e4500b608c842108fa162c16383f507f60d0417390dd0f4e1ea436b874919da066480889e5107611041d2871f0c3e18a4016830286832a8c93d8aa0845311f4114412d825a13bc1a0442f8ef202fc5888a8b0a562c6a1a0c0b515862c4451f8b1b014644bc1f783a30daa1b6c36b87090e661db405e842f0a0904b647781110232108423e84eb0862110c1a08b0d147604b4897434186820442221c50510da1db45868a3b0dae44ba218ca851436129c543411191de0ada050c4cf031e044405083e9890a0c420f0c18f08fa0c42050c191031e044405081e112c64c744c68311016a254c1d0c623050a3ed20f0c0a1031e044405a81e107420f7e188842109d6) (ReplayFast.packedGroup 6 0x540c889c100161404352828b182e07c200ac04711de064400589e11fae1e7c35c8015010200ac86881168057064402388ef001627847eb879f0e9a0ee400a804711de01dc4ea89d724420cc2005c191005a011c47784cf00161f8c01589df04521cdc062400b805a011c16d80150102140424b84e5012e1aa480c859f0096076c178800b0ffa034406a810104c5025e0ed843e808f00b48c38046810f04a42514047830e025c41380970222011c26784850322277c322817d0935011e0c3802d230e02f404b81111006011c1968c970f4e1e5c0434097805a00540408107015e025c08240bd802a00b404085010532041420980bf017a0444401812f1ccd02f601680150102041c2808413020a0a6404bc0bf002a02540c88081005a177c04b86d50db61b5c7d0871d0e661db444f84c90662208405e847b067a225204bc2c7099e27940b784a7022609f200ac12b0986084c00a812b0802000c088812b002a064454182030f4e1e5c7eb8097033110060c88b088257084c277812b11de0054267848f08021034282876d0f2e10bc043c02d0322061c4848fd70a463ef404381250c361eca217c4cf09de14143b5871d002a0316337802d11de06440c380c500161c344eb440191de061c485432989ca116c2aa8456825704ac109d187005904ae00a848f09de133c0c88213022204ac04b84cd150e0c5c58f412b891e084c088819109de0ca4311812b263d084e2678191030e277c10989b0865303140c884ef099e123c20085050ed61c747d08779085e132405f833f07460f9200ac0150652130e4778002865300b48c38329002a000a194c015005a044411683eb0322066626784ef02562a0c580878710d9005601681af0332005447791870916021a00ac02d033223bc194822d07d6461c0c3819113c213bc2b48014833300b426180d3005a461c0cc44c3805a044411683eb065206448c384ef099e04ac3c385050ed61db47d087971fae13244368a9086531404016841300560ca2209c87908260faa194c02d05320ca40ccc4ef030e064426789d7136206644ea4329832249ec09584ef099e1e1c282876b1f421c7444f84c90652130a264ca87192e2c6a261c82116a61fa2253ca89163214ac58744a3892e17ea245c28b03e110fe2dd843e81a716f440783f510f202bc245904101a6040c08383a92311122e2de880f07ea02bc36741978902065a0b4c28b02d1120e271873882db0b1c0b641ef859a07ba23ec4f30de911de1788e4c848f0ab4123447389a611da22fc1b90a69094e12980408663132c198442589ea293a0eec47b03b90fd61f592b687bf02ac41643c991de23020b3c1670fcd05960b2880a8743200c53f432d845a22c217ecfdf108108fe33485b0835313e42ec418b8ba60bf2062c501099e064404b831311de2a142778b15179e1eb43a68b0d079212145884097830e064404b89e1166a2c8447785010d4e1bb204bd3130059011e0888086805b011c016818b018a06a411f8081092e025a11fc3df005a000c0238187047d062e0c388f8822b020424b8327072e1f2c1cf40b58b9a3852023c187008e0f7c05a82c5099e045431190050f2a1e6c7d086ff050a069c1208293232e030208ac04707be00b442a40b5805a0fd2023c1a9008e125c04080c5012f1c2c083828d0741011e0168003091e02d40d483df099e10b4023845f09de123c165832d0316141405180970ed61db43b78819140a3e8438e86d70e5e1ad42c28285074605bc31986670cca176438481150b4216a430e86450849117e27789d1012e2712023c1a9005a133c05a8047018a06a401683df099e02d414683b911d6117c50286232319117e24784cd112626fa023c047091e224c1f7880288871f2476444318d4249da0d4c1a9005a10c40c389a48863061c2184441853e44e2218c02d035202d44cd862510ce1324163811911f20f7c474879b0f3e1ad435c816f012a041c0408003050a4afa0d4c02d035210c40c388f4886310c405a81a9005a107c1fe91710f361bfc3138119243110de44087e48863061c0c781a9086210dc062931d005a32044788310886f00b405a83fc87eb02d41fa4431831e061c0d4802d016a1fdc48a89230c4a046437c4423a63a1a6c4478332883f061c42a440f830e2282204d2bd1d610ff60c383f5831e2452006c00d02c50e86040800d183106a60c381a9005a416a04bc883012d084e2778317000506a6062802d016a0f7c0d482130742061c50343a1830e0e845064213823218940c384ef0426284c2cd916e84271894478881b084202543a387490eee1d443b687890c8a000c906847106c6197a0d4c4cf0596084c0d481871391084e0c389ca8353061c28089d104261e6c3cf874b0d7211dc0b5828d035204a447043dfa40a0312104c119041108ce31282850b0a08cc90c42f9a31e2cba11fc0b5133626b426689a283d308fc0f4427d892e056a109d14f13a105fe14d924881ff43a413e40c5805a16fc01680ff017e064426780b5010e061c0628e670a02084c051849b02fe14ac4d880d101aa0be40018081092e041c05d803f0f450be637d876b0e3a208419f881e82ff045c36b876d0fc60cc2062c02d09de061c24d80c502fe242417c802d030e06444d880b51002021a17cc3ef0b7d05fe062817f005a16fc0c384cf0322))) (q (q (ReplayFast.packedGroup 6 0x2784058c087030625aa043cb2f00122ccc05889e122422a44063847b010e2c2c27a8645192e1ea43d58b2120221adc21340b1810e2c2c6d080c708f602c480887a905f1031617485d30c8a13cc34b87a90f56404435b80c508e105d67c391271f19031e0ba89e1165e2c84279808716160cfc0be8b1705d2121c32291970f521eac3d690110d6e1b9423884a50842031c59483ef152105f60438b0b16420fb4597808716162c8419f84870c8a3cc48b28f6082eb00245908b2f166613fc8d78b1702ea00241728b32810f0024599817d0fea021c4f0417d80122c8459984df09ba2c5c59483a5165d05d61d28b288163002432284f7166611c421084951651021e59782e902fa00240438b2916661d5c0408499084a2ca417484f502520584145827f0ffe1914058408780122ccc37282e909ea124c31e8513096a2c84040909f0c8a021c54883b5162e317419386051156341a043c0810e1602fc06a80d1010e05d21dac2e9074613d42ed86970f4e1eac3d686b70dca031c26c86c2874b1fcc4f0800922da2cca1a0c009031a2a32198c00922510cbe00492aa865b002495442bf80120604595800900462b144778a8d05ce0a060049263166501de1dc87f100ee12cc09f827284670bc40ef88ea8323135c27b83a321ba1e9c3d587ad0d861adc37280c6830300240c082bf0322008c5798b7f05063f5c3d08713030a21c450788ef156506468b682bf03020b8c19782830322061414084950932281c4f4811904650a068cc89ff045228420c8c2bf065e0b8c0c88280857f060415f88ce862f01946ad4303901a0254336818e856302042c9427d88da11ac23182b0832f137c1de418184fa0604004873d032e2dfc8b68281830a284a0cbc2e30323136c39d4181801209f40c085eb0d4606440c289cd11de22a41d0419184fa06040c8818522da272a0c8c5eb0d460b8c27a8281032e1e44287819085030b8c8cb87a70f2e21848bf90c5030a167c14087910a1e2b5a140c9c513360ed4316418184fa060414080090e7a2dfc7eb81850f2a283c7d088ef0f622aca140c00915e62f0457d418184fa060447e82c115ee06144e584ff22421fc453e8ae315d6267c86e40c789ea0a042ed80c711b5065e0c289d0830309f40c0873d030a45b44d34181832e45b439e8303092a12fc27482e3030a284c4ff8fd70f2a3e8434a90dd0ba226e41dc81db05e2408c10b81d701aa221c22f818086070fac8b6818504c627d45098a071fae04643cd879f0e961ae43a089e5000602543bb42bd85060af436e4197a2da0cb427a819723f60c5a13ec27d06060024011916d11fa0cbe0c289ca86070c0c39e832d030a0a0c15e884513fd0cb60c28a10862f06145054303801245b401142e589fe12fa15bc32718ba19ec22b427d8012008c8ae90a710ee4664274849504f90a662dc84a110961f0c843427d84fa06144cd427d830a269c0cb89a4830f061c4f041898ffe41f40c4826384c6272431089d084c7188c42940ed995203b46b6425d849e216c5fa8ef70caa3e42127c61b0ec62fd47c0865b1df108a67fb87af0e2612ba0eec009148248d4599413b8276077411488ad06e23c82114c37d25d1089e0048a41034e2b12059c0090165084e0048287050a2b12104cd6d01e23aa2010c59d0041080e1018e7b0cb63aba101c6590cae39e20ecc0091da506465748adf0e9e2bc20c7cd5521e9061e4ea89d718a22672058c4811f4500f632282e91f4500b600483e680571084240858a80370764403400b963a00260c8802d00562f9c015800b0a024cec17a802d03b600240fc825c8013002c280933b005600f4016818f062213ac00484cf045a082400d89630ef20ee43eb819f0b7a02c2015c02d230e00f40c7800b005a0c4400482cf099e140499d893b056e08244b1896121ba00ac3d385bd0dae1e5c7de861b0e02093c4ae402b8016063c4b0831109d6133c4af87d7005500f601680090cde140401e9291031e002c18884cf074900f6016803d05a6002433788f6807b063c0058311001200f415b8303127500f6005802d001219bc280933b007a4a44382403d8016103c004818f0016061c10187a70f2e3ef430d831109d60b3c9598919099e45348b78485123a0ff418b8dd500050026016803d0012063c005802d0622061c2678501056e200c99d841f07fa0b9c1479211081e1754374840712323f742e187cd0c360cbc48e403d805a08a4004cbe7005a076c0c7800b0622133c280896b2676084c2a282270bba00243eb803d0dd217443e242138016063c4b089690ba6084a114c02d230e063c005896b005a002c0c7893b04520c4464b84850f4e1d2440d896309ca21d430d8285116d08a6005818f005a08a4989895e8453002c0c78969062213ac267840700562582109c18f001625a40168311099e140435486e9175e20120ccc785033107e616b8c49027a0a2c0da934d233d07c63e982e48327282c92789fc80db076c17885190326076c17885191ffa06ec036819d03f1066654785d3150d05f63d69196825f15bc13c412b90de42aa08bc29d26090446695816b1b59031625283e2817b170c362409785ce498a015c5db10da00ac86e407782ba058403a8100808f220421b89bc80571e9c3d586b70681002e0c3800a802b0614563400b805a461c016804711de) (ReplayFast.packedGroup 6 0x382c09486231fae1e543cd86e10dfe0f0c059828504820a4c0e6d2630a69046e04f808521060a7c89c80bf05e20a7413b812906320b5488e8e0b0236073437183c2839b073460a89a2839b174c2f585810c460a1477a92611dfd046e07e85d3050a39fa07ec83f14c9027e0429083053e44e405f82f1053a09dc094831905aa0c1c705809f0d3e005407e89d102362ba207ece0b060e027c34f8015010a420c14f8319223a11dc0dd80fd1336271c2e985810b4a3af46b18ec481fb382c183809f0d3e00540429083053e44e405f82f1053a09dc094911d01fa28ac08dc2191f5103f67058307013e1a7c00a808521060a7c89c80bf05e20a747e387950dc23e8483f409f810a420c14f9139017e0bc414e827702520c64705851907861b943d6918f0999021618382f121060a7413a827704220214049825503be04dc07e40859c160bc4841829d04ea084416988d505aa027c042869f058a046c0e642c5a1060a7416a82d305e209d410880850d3e448470588d5063e0b141328105010201440018593034e0c8c1f68a62858b20e42c082850cd6191408d8ef8839b39f470d81cd1d75021670582f121060a7413a821105a6235416a841d0b4e027c0428277058a43bc2c9839308850b1646a85a7058a021220ed08305e20a7413a82110c060bc413b8105058b053474141e985e2468204fc6010b950106198818d075a079407380b9083a027c11384d903d204642ac82c500820f5483d8497117613b2162c0e7013e079411383ad017233fa0f4c2c503d205ba20ec0e703690ece04d80a30ad107fe1d98d5103fe1072085c3331c0a042a386cf4d1e720dbc787470585c60b9c21f469581c61a52380c6fb06c6338237dc1d30df20de41b08cca8df30df41bd88dc83a7074c860837f06d23cca362c6c504c9145e22d8d5d0a2d12ae2558d548deb46e440646f38d4618b2376ce6f1ce211bc6ee46e9a15e3f7236ec46508ce37e236dce6b03860ed2034d0db00d21e8a117c5a3045e45fa015c11900551b665db930f07391b3647e8b748d8f155c28b46c58baa174c54c46b9a3720cd42f2884c8d6306043ff45ad89be18b484384b5237512b62568d04886f23342d64265886e099400a4437886e0bdc1168181086e06342cd4437886e2c549048b6722da27e45aa8b5e84cb10dc8b68e0b04c91aa647e8a108bf3120421085f88b37166c354916d12451aa635886a913311ac635892090b351aa626d831111c61aa2358c17120cd1aa60b89065002a382c4b441f389c207ca34ac6a71da11a3e2f5916d0d1e10c600484308d1f45b433cc3c9057d19b68cb8b1a8ccf144c6a0850c8cc700fc083465f89fe18f2323c4af001212fa12bc22304ae471a319c0fb001918ae7ae91271ec118a63118621145904fe00f82a1027e0fea313c1830a31187e0c184a68c3b060c059461189b619e2305c1830a4517ee0c1842e83d31b6c36c86f10dfe07a22eccfcb2189175e62e84b50c79173628d9228874f40ac1d345c5906a26842d289fa8b8722344fc420f8c8a1aca0dac27f04264cec0a1c2230bee06d409e8fb90ef22f1c0a184b301b208442bc820f2592047448045bf80121aaa2dbc54d0aa6183a281c503030a13aa2dad2c3215516c696e92c889933d6479f8dd31e410f3e1618fc0877b01d40de4303815e16f41e742cd872200e419c402386e216c200ac4c9002a273c0118afd059a1ee456342cd85ee06041814023859a256401183bc859b0b34011c015139e132427f8e6915ea04a43f888e115dd0056264818312b2005428985b5092a008c57e45b5830a2b1c90484c880472bbc8e98af4801300240114415801210522d8c009219516a600492648b4f002477945a1801226ea2cec0091571105e00484168b3700244ca458f80122d922c5c00912cd15c60048b508ad300244bd44918012124220ec0090839106e004841a8ac30024504455980122c922aac00916f115160048a6e8a8700245b6453980122d1229ac009141d14ce0048b5c8a570024595452780122dfa0cac0090329148e00489f68a3300244e6450580122772281c00914291406004892089e3002459944ef80122c4a276c009160d13ae0048b3089cf002451844e380122b6a26bc00912ad133e0048aec899b002457944cb80122b12264c00915f1130e0048afa897f002449944af801229da253c009135112860048a608937002452c448f80122902242c00916e511f6004899688bf0024559445780122ada21fc009151910de0048b62885f0024500442780122b92212c009142d107e0048b48882700245a0440f80122cea206c00912e5101e0048ace8803002454b43fd801229321f3c13702b50ef60c68ac6860706344ac42cd83022b1a00ac00915f2005434e8afd059e136c57a885f230e186c57e86a30c422bbc57a8645059a1e547d0875117be0ef44e742cd80122be45198afd059a14cc26d90c50b3e0c0c540809311d600441d2430380122be457a84dd192e1e9c36b849506050ef60048af915ea13fc734863d02522b9c23e8ad0874b137424a8101031d0c9e092863508b50be617c8327074a070c6f384671dc1071e0e681c71c110ed67398e4b037e3bda1d2ce6308ce376a193ceed0386399217cce290ac2389a172cda71b6a0d746d5417d811203ec946406d8b3e16dc025806c818f)) (q (ReplayFast.packedGroup 6 0xcb619f8002836f06dc2ce42fb90de431c6e14245848a0d3a17ac0810e1612643bb80d505961e8c1e3803f25821822165c6031ab6035a122cd5b23ba0d52120c70d04820d641ae8f6884833c6c1b18f2a844f0b6434c868a81af0e7406b8002840f16dc19c41e581b6132c187864503ca0a4c4788559040e02e46c685b900160fa40018bf1069e19041138864840f0c3c06d829300160794020822709de16e480492430006342419f91651a05037e1cc85970005036e16c866903c60a2c1798c490ef204f404792c701b6037a0f1c29326760c7c14780b313de17ea0d2c31d000500f627b803c814306fc0d280a10306461c25382d104fe02cc165809b040e109426d81e311220bd2103c0e70d36075c1078206816748f419640a1a30e1872001c00305f613b420e916d13a5025e3cd879d0dfe1bc4122400387de025c207918707fa481420f80030a723fb43ca8fa1192e028420080b30481025e1f78539051a0bac001842f083e028412080772336100404b84068143107c209813d230e0ff414682eb13de100491e80a1080e06ec1a1442fa63a1142206c6450d2d0bee1f7840d00120bea206c18d081910760b8800285f710745a382c30a720bdc18782e3050e000c8908a9505f61c3c7d090dd167d107614383ef083e0b0c95c43efa2da000a1f3c7e122d50f96258888912310eee04e809b14a90b9617283bb1b5e0d646d443bb86c60dbc6d2432f865e2e745ad43b39c024c221d2c60903ad0cbe19e8b5b06b62e5a191c4210f2a1e6c8e088cc836f0c8c0db85a116aa117a191cfd70f2a3e84382919708bd0c7e8c3861e86330a1426140fd85a649b43cc854901f9081e17385d50d221eac37b8781040e03c47ed42f5830610947de914d0c3645ec2b042d5885e43742d0429385264cec280828d05d6382c18084d705aa11f45aa8310852709042c582c1036a4ae4188424185de0a341208fe3097d09068cd84d7058e0bd426d90050c461e6c37f8285034e0904149926306210bd614682e108fa0b548e241e385a2078a170c2ef08910b1621381a7094108be26d822e857b002c15dc185085d0ab616382c109950a5e240830e851306342ac421781ce085a13ec18d09dd09ce0c1842484cf178c0054217813a0ecc24d41ef85ee06020ebc21703de0bac0eb8450842f075c10b821985d6114210bc5030792060427541ef865e166a0ebc1d7051a13ac1458015005a166c4778485057a115a0ebc28d0a05036e156922c8057132c295802b0b16002c27783f3074613cc27884db05ea06d47eb81dd0f2a076c38e870904fa0f8c4f683e4805700ac278858b099606d4311852b03a61de41dc84b301b2036c139847b1f6900ae29584cb09e200ac2ac41d39f720ad20cdc3a307e60eea07ec8470335035e0e986fb0df21c0466440858a3e4cca03bc2ed01660a34180829f03d2449488e807701ae292c89080851c1600dc07e912703ae085c1dc8101092a09c41f341bb8d0a431a07ec5cf01fa0a147188141034e29e45aa8a7081fb188c3128b7a80ef0a340f780b3012606ec06b82ed149602143218e0b223a03f47f287a90d6a20fc2c08285025a1994312847b00ee29b20f7ce0b05da02cc52580d703760a3488e80850c8644842f58581050a07bc4d68a5b09fa2f7c26c87a70f521eac35a86b70f02199407e85d307460fc436183e30bea118c33541ef834e0b820ddc0d70c4617ac05982ed1496021470581bb04d2449c0cd82190ad61a142e681ee843317ac10c41bb85da02cc180829f223a17ac5258085224e085c0dd8219a18e192428f875d0b1a07be8488ebf0be23b3206bc28d01660bb45259121010a190c705911d0602449415d829f002a07a406b81ef146a2f7c3d38797187a3ef4514861b0c52024c1d241ef802a190c5ef9101002a190c2c08ae91fe60fdc569816d89321ddc04086330209035e4e8899b1f8e1e547d08fe5138d02ce06b8219010a190c70580b30a322f7c3d3879702da461c144416d8432382c042864301ae14645ef87a70f2e45341f784ce8167035c21882670432382c0f783eb052e02cc0b683ef0ac10a5e042864317be1e9c3cb8fd7043107be06b8219010a190c0f788df0a4507be10c92a1230e1e547d080d7010a190c0f78bdf094d035e04282ed01ae49e414b41ef84ce086404286431c160bb48f1829f052e1e547d0862317be07ba14bc76504e21eda0f7c5ab059202cc308829703dd0a262738fed09c509d630186a084cf09fc88e8219010a190c70588ef050a14642738bdf0f4e1e5c8f78fed099e0fbc27142198432382c00484c323c60b4c25781a7010a099c134882e84cf08648f1829f010a0bb410b9277051a007430191268433478c1698e0b010a41ec85283d504320a3472c421984e209a40ac42118c8a2bda0d6cebb0bde3af20a0c015034e26aa08dc4e10011035e06b811b0eaa05041444085851a021208dc2f101ae1b4413387b6806f06b43208037020d027e34290aa810b0214841829f227202fc178829d04ee04a418c82d5060e046c04f8211084a0f0c37287ad231e149a108c1290d3e28641e186e50f5a463c5c0409f8236027c0429083053e44e405f82f1053a09dc0948319060e447470582110d3e188c7eb87950dc20f0c8c689aa84230214841829f06320bc414e8277227202fc04f82bb223a) (q (ReplayFast.packedGroup 6 0x137c0a581510386107406980cb026e068c049910704120ba42cf845b0c360a2c0c0885d010e19cc11ec7951f4219b48c790dd1515070e00d815700ea01ec040814b02a2070a104c6f51b0d070e8d784b3213e04440c7c0cb0345044628991af0966137c6c3880d0cf6116c8dc407982a2055c0a5801b00f20c3c25687030a7e04440b5877a8223344c67d84671a1d02a622b811080f3055c00d81fd02a209fc01980a900f2245c48d82c1061e063c1d5891d02ee21844228915124a089c2cd418fa0e2443c22b832d06523d1c79f9133049a3cc203cc30f02ae006c054839b03fa00cc0a5815104fe01e48878457065a063c0b98dea80f30e6c27d8079075641b41ce8421090200f4322918f0f52404423a81731a9e35dc21d83d28153060c054418fa0e2443c22b832d1ae102a614580a8828306344eb40f1831a2762054c1570036052c0a884ab0196179c0548ea101e235a2054c01b061e054405483ab08ad02a60ab81510296006c25580cb0bce063c2898699095a00cc0fe81c3061219ec33e886f1c06014496c90df0bc21ae403c80a9023605020e1cfdd256e01440a082090386365c11e84391391070e07883ff1a9a08f44e3418f82ae006c0fe814b02a2111c8d784b30196179c0c783ab04c6173c104418fa35e0c3c259803309be2fc43ba910f0b7a212c45184bd031e070c13185cf059a0c74120836306ce3d7a0e1c45b013e090422b81c30dd9063e26f80850376063c19c444782ae427c00d42db9d1a3a5c1ad8eae855b3a2c1b38e8683ff03dc0ff41fda2da006e0a5815702a209fc145828d08d201fc0408293055a11cc7dc8779005a0c3c25980bf0196111c15085e70e0a023c19892b90682191400582810036123c16d85bb03f911ce146846901024cea234c28d08d20c3c14582930296055c0a8845708e6074c15a84b30ef2032c005910f0bce0cb40884473855a11be13f92b888d311a4145800902ae0ca423785cf0b523dfc1a882cd1e8a3c941ac8f5e88df0a2c004807b01ce0a341dc849d03de104c265852b16aa1412234c28d0516115c0f7852a88bf0d8474b4417831a0a4a1abc357082d106e1ab849086eb0d5c20d432186ae0c821a5c35706950d261ab8348868b0d5c1a2434786ae0d1a001c37500050dde1bb800286e70dcc001407180e2000a202c40500050fe61fc800287ef0fdc00143ed87da000a22cc48d00051046208800286e30dc4001436f86de000a1bdc37b0005115e2438002889b11fc001436b86d6000a1b4c36900050d9e1b3800286cb0d94001436386c6000a1b0c36100050d7e1af800286bb0d74001435b86b6000a1acc35900050dfe1bf800286fb0df4001437986f2000a194c58500050906194824083bb12040ee433fa05e0cfa221c2e30bf107e617981f884530b8c1144273871a09ca0ffc36f03fd0c7e18f82b48047009c01142578516095a193c4e5064d091e14e8246886303ec2f6442f8ade391220fd0a7001110768cc80088827021c4b54227844e0d0a207c7df06850b362a682cc83e707cc1a1440791660022201c87700110f4e27a871e845b08b41e9440189ea232a185c00506150ff6887931702750eae24984ab20410db61b68002873b06144b1439b830a25821ccc18313bd0cbe0c189d486531b746fb846f1f010c767aa8f451bde11a41878131018109ce24a9046848337b479f84691e9d062e2c0818a83bb0e6c239862109a60a443a59192835b000c243931a82cf17142e140dba06e1abc8ab844d0c6e0cdc4198fba8167039c06d80b3031a0772059c0e701b60a3c0b3919b0c1602cc3b3827282cf466c30f411f820a0a4a08dd091035a42442f885f31d89042e06f8e4f0c1902f60c28b22801b059c006800922ba02042c9811b221e047c16d80bd0216000c120857f01c62e2475e84030d89059e006807500f6059c018888702050b962bf800284830b9400680bd023e0904415800922ba099404081570006164c0f3916d06522c9c58f8585063a0fb478b4329830a1aa2172c00d017a047c120882b05ca0022120c0090236090408f800d017a0b6c34685c110b20b968ae80810006443c2c9832e848300340a9800909320ca400482db0236047c00680bd0d1a170442c915d0006055c887824105ca14c400a927307390ca6004800d22ba0eda0d9c0310ab5047e05e800d0236002416d87f10102125403d80750966144c1cc8329064e1164318867b0366047c45e40bd801a002461586e9017902460488102801b0eac08d800d027622bc004915d07fa15b42c643fd801a0eac004915d072e0ff21d5c105001a00248ae84990cee08fe2c980de8333005c00880e4801b003411f844f03310036006810483cf002434e83068333041c08d82db015e0eaa006c199001a041a0ccc107023610047ee82db075602ac11f8009020a12ac28b8199023e221a0ccc10508020b6c11f8fdd0156046c00484ab0a2e1a342e083ab014a422c098915d01ca019406b812503020664071827f21d2079a11fc11b05b61a342cf804b0d123f740048507020e02941d5844b047d100608d82db0802113c8da83ab020d100608380af08aa177c0ad439f8d3a144a09dc13b073e000a1fec0030b2604ea1f7c40300050fa63668b26876f0e4c2c9439d847a0eda1ccd12b0d8e0cda1a1c00901b50cfe87f90f90429) (ReplayFast.packedGroup 6 0x1b62c0806b123a17ac2b0918b0d3a01b44db82e7031627f2036d20704c6173c07e8ebe80d7064c505806d139201ac4d28197182a28320cbc193032e276420380e3008e158434e8ed0832f01b44e4828300d626940c98197141501ae006819300d6276403b89b71416175403682630b9e160475f90631d9901b62b0819b13b201b4506869d241501b60cd89d900da26940c98a0b040a01dc4db419b8326282c03689a5050e065e11489fc80db382c03689d8832715840c989a500da276417587dc832715840c991250335064e0cb81e90326482c4ec41e983d215820cbc561032e07a634f819a832f065c0cdc19313b1065e13f856100ee26dc289847b1392065c4628a0c832f188c45b8a0683270b8c50391970f5e1c4c482406d85ee0e740068a0d05860a1c95c8a0680d72834505806b134a3f1c3ca8fa1032501ae17b839d03020bdc1ce82d7032e26dc0ed81e907be0a8c445806b10f606cc0fb8017015e01b45238256832f283426d856105ae088c145816d076615840b68a0d05860b8c17b8197060627cc14383cf076239d20cbca0d0ac2282c0cd89f30de612d40cb419b87de3e9a0bbc5eb0b260fdc19682e51e6505d679a835b1e3105468cb852a818b066c14984ff122e0ba418889610c8a05d4062896302ee108424084d523a6104c285859b0ba6465c31587a920220f4a062c29309fe245c18880c50826463c3d38797092a05420bac09502ea258c149831109fe245c24a82c1012a05d44b180c5852612548cc80c482eb03140cd8293062213fc48b91d311e2104c113894a818b0a4c188864509fe245c174896109d2166c2e991970f524044062896302ee108424084710c5613542cc40c58b360a4c188896109fe245c0ba847b09260cb41fb80c482eb25842cd85d3062219140cd84b5095212cc0fe81750c561a8c15b83f683fb0a4c27f891705d20c448cb87a70f2e066c25a84a90966115c0a88413056e144a0cdc29309fe245c174831112c213a44af83a303fa066c2cd85d307e219148cb840122961eb44b1832d092618ac23184d90e0d07f6149896112be0e8c27f891705d20c44274864509b207f42cd85d307e2465c20087a70f56258c36186b707c6118c19684930c5507f64af8293062225841d184ff122e0ba40fe840112c507f6149831109fe245c24a81fd0583104c8c78feb02a107f61498495062219144b0915d0d3224a405187eb08ae0cb469591651a85066e14981fd12c612540cd41fd852625844af83a309fe245c17484010621066e04a895f05260c4427f8917096602e426c915d0826463c16787a710be1b5c30d816f022622fa0bbc963052611ec188842109fe245c4b084e90c8a1264196854682a30a4c2598fbd1fae186c4a58125117d04b6131818320f900f6146803c8163117c751401b807a006c0ab85ae80f302744ea403d863a01e40fe801b02ae054419784d9007a025405c80b1030606340bb84dd02820e8c1f9830f1afe0c6c0cd84ab0e621ccc22d86b50f3a186c184853d1f7a26c414589e10c8a17744e0812d073105de04a830f073a06340c18141088e0e8c26c89e5119a1b52058c31d061e07f40588917058211ba058c185007a02540fe831d01620e7418788f108ed02c618e807903fa006c0ab815104fe0c3c26e8d6109ba061419784d9095611a417d845b12960b3c31a80b0807b07f403c831d0036055c0a8827f02ee0c3c01e8183030a11a423bc28b129511a60c28183065e136416382fb10560e74240811917650bee28984ab09ba116c30d885f0c8a463c05887a90d321ad4330859a807b07f418e81570296006c03c832f007a05dc1c2830f08d2245c160851302a20bec0b5847d08ee246a23ecdb31b06119c6d54477922e0fc42cd8699124a47cc7f5917885f712ac1878469122e144c17d891b07460fc42cd8699124a0b8c20091f3073a1e9c26e8edc88d3063404e82fb07e6275a17dcd291a62119c67e417783fa0c7400d815702a205dc6bf839c82ef0a2c0bb429789fa0ba40c291ab016105de0bb8185063a060c4a58119085a055c0a88625061e120432282fb1b8105de14b828b03fa0c7448a891702ee0c3a14bc1fd031a0a5c08c84478516270214bc1fd063a05440ab8079065e027414b8cf6807b0c7401e805f010600cc0ab8151061e40d41948457171d0e76078839d123903c60c180f0865f004c0c6832e807b01e400d815702a212ac01e8335807210e419a403d82ae006c25581511ab20c740ab801b061e144c0fe827f088e11dc34c803d08d111de0ab801b03fa0c74223843b08eb0a2c2e744478516111a239c183030a37f2223c30f0a26062434c859308ae111a234c5930152111e19484c8863b01e400d814b02ae0544040807b051607bc18e84ab221e10e4358855d0b9e10ee21d84471e360d6c7af444786c20d64792443b9e8a3c3c1b68f38887313742b943ab86c60d7478d431d883a00342c9832907aa443c0e182410c8602148938337063a0eac0d38abd002a2afc1f78ff28757290c51d85d3065a3d2a18ece471c7e0d6c71d41c387aa164c5618b2d200628fa065c0b508120d845d1403d88ae00f2054c45708b2281a03cc1fd0036052c0ab815100f2020403a910f038602a414581ee815346bc25989d713b60cb406581a30151070e00d8157235e12cc03a807b0102))))) (q (q (q (ReplayFast.packedGroup 6 0x39c149819d056a010405988c103b607e2020c293031a01020cec19d05d60a4c8c3828d1f3a02e410b8d0d118a0c620cec293230e02cc05c82171a22071468c90e503fa461c14980b3042e02e4262819c83fb109c1f984e2838b461c10b866f016616a424b8d130cb6343401e8c74834f069c00d419da30e139c142828d1a1901061498041056a074c2548027033a0d02020c48f008213ba0cdc19b09dd067613384ee8043067401041b7846e36ea0b2c4352499052e0a581651af20d846b9416586f20d9c6b7414b9aee35c41b18d7a808f060c0234147828e34f4696835b1a4d051e0a38d2506ba34aa0a3c36706e6348a0a0d2c304b9047e7fc833881f306341cc40f799860d6466840cd9e3a3cec1af8cdc80df333c1ac8cda80af447c06f404d83060502024d109040900a60db83a0804f00ac2dd8165048e21d2012c1530c32033415089848047008c1bd83691d25008e64e8361193d006e00d8e19004e008c0128e130ada1acc87c8104804b008c0128c7e8037008c00d8e170afa00a2011c04900460e4470c801b00de385a011c01b1c2e0124011838b00de3862011ce11004e3854024801b1c2e384c1ca80f900ae38741ec83450e4a405c0118e1f0c9a15047108e231172386a011ce13003601241ca80f9004e385402b8e1d07b20d14394875b009a152c01380490036385c32a841b1c42388c216861321d618e434c802280af384c00d8049072a03e470880271c2a385c3cc8e1b01ee387c32d864d0a82383c710871704d2417c6fd8057069503de00d804901ee0e5207cc01b1c2e15942b185671c4238746fd82691c1e196c70f80f7a1de388a077c3f100e70e6c48d40498036385c0248e1306c23852024c27b0036385c2b685771c32194471040278036385c0138e19009201be32e804d807a383a013c01b1c2e115c013806f071601447098e1508ce371c040814b0526383c07b81b519fe461c21840278036385c22b8073009a371c2338e130716009a026c56b0036385c0268c7f029605141c88e0f0956144c32d8d591c3e1c6434c904480e7006c70b8e211a0211946e388431c2501be0248c7f00360094709856d00de340441e8dc680df0124013c02718fd012600d8e171c3200a6328865d1c42383c13491a2804f009470981fd009a371c024801b1c2e000c01380291c2a387c07c806f1801009600d8e17004a0da2037c7210d8201ca012c01b1c2e047c01284671b8e01361388dfb038a09ac7074025823e013470a806f04e237ec0e285671c1e0d2c077872b1b0a1b0401280f900e501be037801b02c2056c077c11f01de3844026801b1c2e051c86b8dc71c3e119c0ff86571c32153487485130d3e1a64359822305161ac20ffc11f01de3844026806f03fe383c711833d0036385c70a80d70a9a089c394875b0836196c21680231c3d089e1a583470ac6159c1ed8e1d1bf6354c301911483ff388c08f80ef1c2201340ff8e1f0446089c004828b0b51089e14980f91c29088e00d8e17085a0cac20d875920be0d2c2af85630ace386470e8dfb0c06211a0ffc01b1c2e155c011842d08361d6482f834b0abe158c70c90ef1c39008e30980232035047e0778e111c42006c70b86511c323854232826f0e521d6c20d842d0c9a387c2a587270e86388c35980e70eee00fc19d90ef075a38741ec835681df0cf4037801b1129008e1a1863e8037008c24c802303fe384c1c48c7f1c2a006c70c852f17a2468c0e88e0f0446354c077811e84472edc70a86c904c211840eb860d0c120bfc34086a483ff088c7088e1500360cf406f805103fe33fc01980fb02ae383c0da9187213507fe00d8e1903fe006c2c08e188447008c1c78c7f0702384c026801b1c32157c70a8497044605546c280f9004a0a4c03981050d7a417c1a483d91c3a1b248d142239c2a386470786530cb2388c7108e1f1a9641e423083a4840b42cc13c40238046006c70c8c7f06fa3852011c01b1c3238541b783631c22384c85791090c96387a00dc2051c26008c63f8393003638541ac8e11092a0b3200dc02318fe088c00d83b68447008c63f8393040a384c70a83591c2242bc70f90c31b0a383c12d823b099a0cb421340239c2a081470983650932008c1028e1306ca0e347088027009a01bc0eb80f90526041411180730d7e1af480b905f06920fc41ec83210a763872011c2051c260d941c68e1101f2008a111c5630ace38743648dfa804717ac01182231c36158c24442238bd60d940118e1b0bfe38741ec837520ee309a102c38706a231fc70a837103fb436c70841f7800a0ce20fac0090d56388a06dc16d01b507a60ab814d0b61075688786770209066e17b819b0526075415f831283ab066c14982f707920c4a0cdc2f704f9065e0cb818d1255065e24d819704ca06144d084031046296c52a886114ad065e0c2868f1341064e47d9196831733a47b483651e9903f60948e688033088c16b82b303b60f7c36782f1003207da038c73f1aae07d4381406b80d6063448e406d80d60e742b0806d14161a7c8c5856100da282c3fc832900d62474038869f134a03f4905806b123a27240d3828503aa1bac37786fd04c6026c5f140fd80d6247498e925113e626dc21989fc80db158403689a501fa482c4e48c152412283207ec58100d624742b0869d141a16942ec83ff13f9) (ReplayFast.packedGroup 6 0x1dc01482e7003200dc05080cf0c8e163c05184d9005a08a40128425058e0b9c149828d0a4e463c47887a70aaa1b5c951816f022608d4118875308ae22da067c025039a034c0678b550a65034e5aa8544814300dc012802d045200241498077014210940f18fd6814300b41148009052601dc01482eb01ba1eb493b828d0dca0c0406980d50206041445382550142077a06ac29d004a00b414980bf03320f0c09487ef04ee018c2bc83bd0efd034e012802d05261ddc38580ad014e066409f4037805a08a4004829300ee00a400c84e7004a146401b801b04860b12004c019038e123c0698009005a009428282e9052603540824009804a1414174802d052601d400440d581aa00260048feb02a1034e0e3843f0032123c01285050486002a00cc1c7005a009411491870a0a1a94174801909960a042954019805a0a4c8c3800b004a1414114841301a613bc00c843f032214aa00cc2d70516122c00c82570856204c2ef80fb08a606820f1cfeb05a9071e17b802d04521a9414981c703a60bdc01682290d4a00941498081055e3b0a0e9c60f0c1a041408383170576035c1e384970789071e0c2857d05ee00b40bc8025052614d443091f30c8a01ac3d486b5050e199423d845701024b4c0f741b582761cfc8d141a9804632841b28e94833f327c750837f00464c5c75141979e021c2a0c9ce771cf20de473d4179805a08a401284250526061404340b3a49a025e01c8662805b05e4016818301664c74012831f084a026c26d8e0b0c4e188c04b930682f3009415a402d805a0bac2244133a11e04cc5cc414387de0c242cd413d8632071c1da41359d7e3ad432e8e8081f303e42cd412f88120c540cb409381261a9c111410b81fa373c08541238b221e3409740eb86f60d841b68cb6814300f4050807500ee04d487140a1807a461c01282931fb22fc409180eb07aa028400d4123804a078a07ec2a103f900ae34c802a819302642cd91f7052502660098053059e30f43ca8fa10132246c8c7831081330a4c09e8e6880a70b3c61e879d0f021ccc3ca871d1f42168c26c83a31f520fc42e984f9045e3f940d490dd0f9e46cc38485f507c602641ae846b00a60324876834a8027048c4a780131c16257a009c2f701fa004a091c0fd1232048c0c2895e824703f448c8293024625e424a831116aa0e7c4bf4123852648244bf82c9229e1e6c3a5881b062103f68b6829281e7334c79e82a106fa3d44331924c81b307ec02ac31100aa24a406c892701e624bc90582930d3a24dc0c9829105d2239c07e891081e7015449480d9124e03cc488918f0f4e1e5c1498495024a0e7c49b8fbd0c362042079c8230525036614980d9126e2d548b6891081b348241494055852645b4619404192fe028c49b402b89c203ca013c421089a10da012c2f3004e0a342288027051a478c14e85f7004e04f414691e3022e49d42bc86491c160bcc5ed81bb0d5a0a747dc84a909661de402a83b9033e03640f8802502460562013c179036a0a4c016805503a63ee418784a9096a13a4322802b081e079424788750b76186c01380410e0a317422b8fa2805705e4187829300561c1414088c1066100ae0bc8143005507960f2829283a7105c0bcc20d0cf10376173929321ba1a4c322854280ab037402a81d70d1e081206ec2e100ab01541e4919b03a5015606e84db027a19bc2f582f30512461c7dc91e3051a49d4274829d060e43fc2e785a91f7a1e541568293018202cc74e8de1075a11b402a870902f23aa430283d7082a3afa156c8ef0bed0a2615f81d281bb037407381d305120ab48c384ae855b039c46281d28513026c07381d31c160bcc5ed85270aaa23c426140dd8526100c47785550b3a0b9c26a86791c16149c06e84c283a70c74149933b031a074c2548289004e00ac24781e581360792144c30f05260a2426a833102320634382843f055a1d1c42842ad831a002c2ed81d309d20ab218ed33b02870a2c0a143198db638c216dc621124903ae6868e7701d63592161c2c305b505d618c817506da0d8478643199eb63c8c1ac8f4086270c4c18c8f4906b23d9218cc36f06ba3cd2189cf271e1a0d8c78c43098822101413243038306059a17dc2fb1d1107f60fe8f1e8007000c78a8cb906d23c1a001c30300060d7c7984303998e0d6c66a42db85b63c6217dcc9f06be3a4a16dcf3506be33620cbc19714710b0e161835906ca32fa161cf0d06e23332160c0e703de104a15dc60d062e037a159c4990f960e5a10dc29f0536086c88181de855b3e8420642a399c60d947a041c9830a43140434195a0b2056a0b9c7ff0b9e0722000c17300021b9c0ca42a185420d641b28cc48543334c1b88f1280df01bc79c8cdb06be3c6a14bcf6506e2339a142c36f06ee3362141c67b216109f68de825b25861642137c55d02020cd2037c06f1e1e0d94660406f86e201ba135c3f707de2c32133d0290551098e2b6825e848f38bc2ae810684770a5c1ce4237857608dc0c682bf052508de1e484168013002427890c5229a3fb42cf855909de0ee4241422980120a4a113c00900321a52111c5cb0b4e3b2a10bcee51db20d7476f4205805a0a4a0ffc45705ca3aba0feccdf06be3cf20fcc32d1e65071616d82ad06ba0dcc74a419d8536439a059c0e7230e02e410b80b31a2248041fc85708167)) (q (ReplayFast.packedGroup 6 0x1d41a7808f029600a42e88067014a02c405ec609078a0712058c0b107c20f7458f40a58882420a033c0290ba200f400b863300ce0f54178902280cf020400b807500ce0d3c04784a90966071401e807501b6068c12a92c8813f0504047c017010201ec03a808f12e20944926408f810201d41a7808b855a022c1b0836d1d0d022e749835b1d1100a606e808b010244cc03a834f1d6600a4753408b80ea02041a7808f007a005c31980dd00ea0204033834f02a201ec045816f001a079c0718ff9224e0bc40ef88a7066e02f4194924b088a07bc32281c28117037404580e300ee1a8a045c0670102022c03d815100ea0d3c06e8143017a0ce4042803d0bca0972045c0dd028600f400b809500ce12e425b84a90966020403d809f014e0294045828904a6044c09281ef10ba0b7404384db05521b7c00e87a104da093c33a409f877204da00bc0dd00ea0204033834f00f6040c08880d1002e04bc20e8193013e05d4047409f81ba12cc30290870f4a0a241068125013d064e259803d21721b243009103210e0a240a2827882eb04bc2e886090b3e05d4081811101a20374097814305d210740c2823d039105d603380dd02060444068812f028605040a8881513ad0506040803d050e064a097c1030222034403a8081069e038c158808f015314a422b83291d5d023e04780a91eba0d9c79b40a986f20d8c7a1408f9efa3d2c1b08f66802f040c08880d100ce023c071808100f60824123801700ea0d3c0a8803d0b260aac05481e7025e461c70583d4825f04bc16981b2825f0aac2e5811b02ea032c44e844d14e1023e040807b0412091c06e807500ce0d3c0a88143017a107406e8143010201ec104824702060444047807500ce0d3c0a886050b6a10ec3588fbf009e02a409741118206037403a808100ce0d3c0a884b3007a01ec0728111028610740a08605210e09bc12f85b508761ac408e86cf04fa46f48194141822203740a1806700ea054409b8081069e12cc03d8141077208220a0c26f04be02f615580a98152115c22c80bc8223019c03a815102060394040807b0282082403b811081630b940588eae84bf0404144414180ea019c0a8810301ca00f403d8141247a185c08e81d9001a0b648514141807a02040f7807700a6076400683d50b260f82088c10102220762033c08100ce0abc06980a3045200f412f857702810ace1a9814120610abe1a88066844700b412f406780ce088c0408229048e0ab674a8ea106b23a2a155c2ab1e2a3c241b18f2085570aac798835d1eb10aae1ac836f1e7d019e111808100ce0d841ad8229048e3a22002d1f7000900ae015800484df09bc002429385660012038c07100090a463fc8004851310e400242819ab2001206dc0db000909d617a800484e709cc002411182220012135cd5700090826104800482db05b400242578f720012121c5d7000908de2d68004846b12ac0024231895a0012117c65f000908b6333800484531fc400242278fd60012111d1af00090866411800484272034002420d8bfa0012102c62d000907f67348004826304c400241f5949600120f8c50f0009079620c800483c7457400241d9a13e00120ebd16d0009074689a8004839b449400241cb8a2a00120e3d08b0009070631e8004837f1c0c00241b98a0e00120d5c4950009066e26e800482f31264002416f8d3200120a8c4ff0009050e34f8004827f1a7400240dd8a26001206ac5110009034e2868004819f142400240a389c20012049c4df0009019e00291af01021fc4033836d1d25019e1238e8680a709ac13283ed163d00de0ae803d02b500b6292800d0d9500a61b08e9a804b00940148cdd06de33aa014c37706e23daa012cf2d19860df478e401986c60dac66e4011812e037a005c3090286004a004c745000b00141468028800b001400c802d052605e400481d7001608dc02985d3033602bc113400b805a0a4c0bc800903ae002c00885d3044d0066012802d04520a4c0f785050a56132c1748280800b00641458009005a0a4c2df80050012075c01682931d0a3b0c17281d1010232aa00cc179006e00240eb802d052607bc265848f0b4a08b2008c00903ae00b41498095015e033a002c0190ade00240eb8025005a0a4c2178593000a01dc2c690451ac600441458067109e4c9404a819b057a08bc0bc4067801200b414985bf0452076476586bb0b4d004600480190ade164c002858d037200b41498077045200440d591bd01260472008c009005a0a4c2c9800500ee16fc1098e84800b028c00c856f01a6382c14681bd00ce004400283fa81a7002401682930b7e006421780a30ade2edc033858d1bc615340fa8cab1d3e3a440e582ab1d0a09a476a40cf845e13ba00cc0190147002401682b1052502861758f9f23c500de004802d0b7e0a4a014c0090431006e00d80290b8d006600481d7005a0a4c114801923aa006c01b8107075e02bc05180a10382396c2f782751cb9028605180a11949028e004802d045248aa050c02d001247540eb82290bde09d46534037814200240168293003247542df801b0146070401b8e5a81470284004802d052616fc01b8ca48143002401682290d96358a01bc009005a08a48c385a6805306fc0e58c8c8033002401682930452041c934828b0d420f32004c0091c1600b411480090526) (ReplayFast.packedGroup 6 0x96c0f7811f002a2c7c1f48b2d02320cb442b41c3805600040bc81890093053402481c8831305e406f90b31ca900ae0c481ab02f200ac1238157038506260bc8157035600ac12381890353041406f81d31c9e001c30441898356055c0c4402b851a00aa0b9c143040d042e0a1810a805706ac0bc81731c0200aa0b9c157020e05e40b983c50352070e2c981b2835305cc0bc8157020e0f140d482630c0a0a820d4c157033f05e40d9417382ae041c0568095020a06ac0bc802b249a03d414581ef005a074c304816f0d9205ca016c1ef035600b41f4401980323b02015c15702f2075408d400182f207541b783591d2e05e41ac81d50636046c0a68ddf02ae054c0cf851f0a36152c8de817902ae07442c9807b029a01d40d58cf301ce09e408b904f0056080417881ef0d6200040ef88871ae9067e0bc8157029a048a0b2c36f02c906260bc81051b9e05e40bdc0b30237046c1ac83711939046e64d83651d0d03d607a85f30236328c1b2911f1d2d047e0bc817b033e046c0828e4f01be05e40cf811b0bd6025c08f417b831205ec0bc819f0626443408d419f8bd605e42c9417b82f60626166811b02f200e419c85eb1ff105ee0bc817b023606242f98e8d06b2443474b418982f205ec08d910d026505ee2f5859282cb0d6474b415b82f2056a07ac19f02f60b0c0e190470126493401f908702ca03d406a416582ca05ec0c48f3506d23d6a0c4c16502f60dec15140f5833e05ec16181c3208e024c926803f07a213040218e0102ca30140c481e506ca34bc07a81a883cb34d40b58db68387070c0b2836506d206ac7ad41c382ca05ec79a837b03560a8a0d4c1fb174601520c4c1b90166041c04b844b07821e920b2c17b0586067c6668cd906c20a8c8618b93180a06a467881b9031200fc0b241a982f60b0c0cf8ccd19b20d8413982a2833f05ec0cf8ccd19b20d8c673419f833e0df41b28f48833f3d941b58f34831331e40b58c7a82f74c5c0bd8285052d05ee0bd93171d7505ee0bd8cbf0312338c1bc8cd883130624227819f19dd05ee0bd837d06fe3d6c1be8189089e3dbc0cfd165266906261a781890699064e0d581e5069e062628d81f682f70df478c4155871e15720a5c17902b903de07b836306de369207bcdaf06b236a200cc01919a20df479d40cd819a03dc1b883651e2104ce0e18ea2825f164c00880f381e604bc66f836b1ed904be1b18ec28047005c01141118c0a084a076c1a9033d033e06780ed19a60d8466f40ed86f60da479e40cf9ec633941b28f46804707540118ca11d2a0d94750402383aa008a046c19b012638ba016cb2d11e20052008c1ab01b9001e00390590022001c0a5814d00a644ac11f401180a6001c0a581ab029a3814008800b0d6604cc0d58e05029a432488d81928023014c003802d02223f2400840538c0a001c0a581ab029a3814025c0df2236009433b8105041d001e0a581b9019e014c0a1860502de04bc0d5808d01da012c003402983560cbc1ce8029080a0694744400782a6055c0d58007251a05548598c85003905560be81550492096c0eb818882ab05ec67a80288097167c02585510c721854003821c81db014c0a5808d035604bc0b7860501be05540ac847501d9055685981551cb1079e3de834e81db181435981ab02de050c0dc847b02b203b4145827f0d6605bc0a181d70312191427a8c2281db05640d5828b0ffe037c33b817b01da104c4a58b55122d02360ea814b0356014c097816f0c0a050c06f815702a601ec046817d03f2079c3ff41f982a6055c0f7807b03cf096c5cd87b4811b06ac2cf804b02de06e406785510c72023430a417d82fa079c1b783591e99079e78783631e5507267448e8d06c63a1a0d9c1d501bd05060a08db4825f04bc0a5417d9ed20eac79c40538366052c029859301be04be0d58e0480a704bc0be87ed0366014c2c9814b02a6002c69981c39d120d7474941b79e763dac1ae8f1c825f052c029800b036606ac3598e05025e04ce06f85490b2a1914066412f80a6052c35981b902f6002c0d98593012204fc2e5814b0366014c00581b902f61acc2c98091027e1b2c296864902ae04cc9938278812301340ba81f880a7052c08881b3025e037c0a98052811b0234048821c80a704440d9814b025e037c0db85cb027e19ec03d8157242e096c0f7805307c106de00686a3022206cc09780df005a01dc1de82d3001a14b4088814b025e037c0d581571fc60a9480e9273003906ce11191650d66181c887931703271914012414b8366164c0a581928367052c302819387fa07120a5d0370aa60f143f68193029606cc09f82ff1052172a0d9c7ed029638140cd81d9046a0a0a0a5c6050295064e85687ed02c505d617280f8829703bc06b41419b560d746d3412f812e44aa088c6050b25040e07586b3065a115c79840eb87f20fb400940738c0a0372001c00301d6000c0398cbb06b23322077c60707f9036e92682cd0086058a068cfbb258502f602685d301f101ce001836506e23c22026c04d00e502c618187c68153060c50140a5857206da007c03900be0e140414007800e003c041409f93ae0ffc4ef408f87ee0fe42cd406780ce166c077801280cf0cbc1f9804c805311cc16d839c802f01d4040834f002e00a42e8808f00ce02f40544067813e020401e80170c66))) (q (q (ReplayFast.packedGroup 6 0x8c528814500be01640818773009900c6001813b1bae0582017c005005637fc0218ee3005b001411880dd0052036c3d28605208100ae0118163007240ea014c005004600a401581c5011a071c35980dd0286013422b832d1d2900ae0158033005a4934017809300e6212c069402f805600cc01187bd010500b66798219005600a401180dd02861acc899922f035a008c0268457049900ae07680298052008c6c6834e805300a488f93170e2900a601181e6804f06141338086803302e401d8197017500160138019005202640024029804e00640bc81ab005200ac187802d0246037a016c30f004b1914012402b8052009c0bc8143005a015c3064029804e00640bc81ab04e64c5c0148143039a0a3c095813101fa02e463a907d00dd00a600c830f02f24c5c13981ab0056028c0b780d502a200a2015c019061e05e498b82730356075c015804d065e0e7419681a51e0d00b6013801902f206ac2118005116900a6197839d009a06941968f12804f055c00c8027005207340eb804e805700ac1874029804e055c0e68153003205e40d58029221202140eb906b203633cc01640298052009c00c8157039a0c3c0d586451dd600bc85782cd00a100be0bc8157039a0c3c32281ab222205346fa81531b7a042477583ad1e3a06dc01785b51eed00a600c8157039a014c014803080a319fc7b5402980a606ac0aa80270032055c0e6830f02f2442404281d72036014419680291e7100b607b802d02fa0e7432c843d1e2d014e00c817901d601460eb8157039a0132027c30f02f206ac015c645009a0fe409940278032055c0e6830f02f206ac051816f01aa054414c804f005607cc30d832f009a0e741d184d1034a009a027c0eb00cd00ae0b780a302f206ac06a82990b9244440ab814d009e33cc307860d00561a0c10f404f82de028c13c811700ba406434485b310de18fc115827705e206f2018c30f0c8a3aaa00cc00100323ab2015c02d24a605f200cc179035601c4123801902ae054c0a6800102de013c07d802b0b9e00c4131820b19e6014c02880a5042201d47748de5064a1f4203ac64f1d51014e6798eaa80570064027807102f205bc0d5824702ae01d40a98053005600c60ea80488057096c0159051044a00c2029c179035602b2027c07102f2014c0b781ab048e00640ab81cd00f6054c00080a7009e02b696185b504f60122027c25b110a3efc0d8804f010a075401681b70c9e05f2053c1ab0002173c3588dbb02d634da038c01902ae073403d807502a605340008179035611ec0498687015a05bc03885211c2a029c2e7818110ba1ac4052808715822b0c55f84d50646453a053c07b02a605340ab81790356096c2f281bf09760ea4964813680e3054c0bc807b00ea05340ab81ab01f6029c0d180b30c2e4b240f484bb08520a6c038821b0a6e09f400e40b3800206ac2e786b11d5102b60bc81ab040a08dc259818e803305e40d5810f003205bc14c841e803305e40ea8107021e02b40bc81ab019a02cc19c808502160062066c179021e037c08580cc821f05e40d58247035205e4131811a821705e40ea8001035604bc085806f1e72336c059836b0315042e0d5817903aa041408380ad0216000432786b105f602cc145810e821705cc08540058182191409780c102f206ac0128141000a075c026839d09ea0cb41fc84431e7211cc31089e0804b05e40c98024828303040bc81ab03ae0014099c04d073a13d419684430476245a097c1ab0132173c14581ab01324b0c0bc834d025e041c3e1811a825f05e404c81cd03564b0c863834d061e19142da8018813305e40d5809302de0a6406a40678016019c097809902662c341138404826704cc4f88291080904ce0a882ef060e427406e40999236258412b8098825f019c0c680c983ae246a033c00b000a019a04cc0c91311019e0b8804c802704fc06e400b83ae002c0bc80dd00ce04fc04c801304ca0ffc0c189f08133019c09780990152166a04cc40b01322622097c3f107e6166a08fcc9f039e3a8a052c0a5196503469309045051e034207ec2d3060e0c14153920b106200f42a480dd02f209cc6e580fc821f047c0878edf06fa3b82087c36b06ca3b92025c03f029e06ac0259059029a38043598c7d04e2043a091c333010a043e3228018807f012c0a681ab020e00fc19c851f021e38bc0918105035e01845d383c1037200fc103812e82473f2428d817a8097053402540f781ee0502012d31722ca0092066ccf30199047e6578cad06c632c2016c02d042d046e08d82fa809304cc0b281c8805b048c1ac836f1dc100ae12c825b05ae4142000c11f005600040d58179005a05ec024819e82f7025c19c402d823e00b401581ab02f205ec0838105010a06cc123855304aa4734304417b8a3a146c08f802d005600040bc81ab04f6072412385530c1217a4042823282473b6c1b18ed6823f00ac01681cd000206ac0bc80b3023e054c0a681230a9646f40bd81ef0ffe3a3a0bdc0a302de20da08fc17904c606ac0bd402d82f2164c0158001005a478c1758077053a03d40c48075029a011207ad1e3035605e412380970672021408b814d04aa041a016c02b035605e40e18e01048e025c2f291b90232041c08280f5012a029c12a802d02b24bc4963811c823306ac0bc8097237217947008153061a) (ReplayFast.packedGroup 6 0x2c00381790006054c0a48107020a07f4044859321523962005c2ed03ea002c03b81d7000b000c0038179011e001420880a88017002c00381790356012c00780b70b9d003e0eb800702f206bc03b800b0356003c16881691021003e194812d1ed1002e003800982f20082002c009000a0c42004c0110621001e0048017007a000c183813f0d66001c2cd91e31c160b4c02a83d5034e2544110895a800f001c04980d3230e002401e801702a2002c0708cf51b1a0bac8f1829d008a002401e8e0b001e09c4009856b0f1d004e004803d060e003c705813f0376000c3248013040604d2007c009007a0c1c0058e0b027e0284993856f004d002e1768007001200f4180911d247a0c1c0a88093002e04fc001800f086205fc0ce91270aea3fe47fd83a70c76002a007c2ed000e002401e8301053e447491e8307096a04fc00181bf0426154c800871b0eba17347c786490017438412e40078012005c01e8307027e000c007800702a2002c67a80e1223a060c2e583e502ce34d2007c009002e461c05c40078052002400b803d0d66000c003807f006a164c0ae800f013a07fc132400f801200f40a382eb23c60a7490e40078012005c01e83070d6604fc001802b000e1e0c00781d708ae02c469f400f8012005c01e83070d6604fc00782cf04520eec0ee86d311cd00ae114802b005a002401e8307027e000c70585cf1a3e43a442380a0805b002400b803d060e1acc09f9187001e0eec16781dd11ce044c094814a8057002401e8307010a04fc00b800305d6478c70581df05a6173c09383d50016385405283e71a2100a6004803d007225c4069822903964bec042825c8013002401580291c16228c8d1402b801243fc06b4029801204ea013c68504b9004e28f923e8013000c009802705d60a3490281df0036058c8f18e0b01420b4c2178593001202e42e5800b18ea02d402a400980120c2c09340278ad6000c042858c802715b4009883d02c1004e010806900420e0c001801301a208342b6828f006e4aec1aa401d808e078200ac01503560074147812105a204943ec9187003b06ac00180dd004e1a8a00ac015024a06ac2a7801d007a00aa013c235064d007609281ab02c60a3c00e80030d45007601081ab0046049400181f10ec20304013828f007a065400e40278356008c3b080c103e200840018fbb221e0c1c00e40218006164a00ec02302ea013419684571e7d00560d58125046a0a02008c13f13120044705895080232d540644005800a004490589508023075c902891b16aa2622002c003000a004406e8307044e055c0ea859301e50016705813f0006001400a8ae90d1e136c16789c710be463c8e9861b0f4e2b843cb81ab22fe43140118ad50b3e1aea002c003051a05b401181d5035603d42e780050b2605f200dc16d0045003e020809b0082027452d40058c4a188c5b54003801e000c14881d700360074322802113aa001403c89d707e6009c4f081870bc626c40148ba11a72021424589c12132188c69b40298042000c148800f000a006c0eb801d0c8a27544eb83f31d5600840eb80030522003c00280e701861ef4014801b003a01e44ea89d707e6009c0c385e3136203a40ed817905e2408c19f82150c060b2c1ca82690af60f82014c2270005009e007800501ce05bc0f180b91a75008600d81d700060a44007800502f203740b7801d13c20b3c010859f0b7a43144ce87950f3a026c7d086f1232e0a540f6402189b605e4118809304860f2c078831b08424534310848120dd007600781830009006e007818d0009003e0eb800305220c3c3bb809502da05e411a841d002e065c385828b003607bc160819b022a11744ed8ac309b6177c311815b0226009a002c003000a05b4007828b0037000c3bb8179083a1c2c06e80170522173c00d80930d6209d436c87bb24d2389409d401b80060a440b681d702f210742e7870b01ba005c06984b70972006c13a83eb07ea1ac416e82610f75006e0bc8017032e01f40728199024e4332007c00302f2037411882350eee005c0cb841d0e160a440cd822f022a1174055800f0b12161c14986030042006c45181810bbe0ee4043815b0946221c22a80630f76188c4e08abd157e064453d401b83360494317400f8336000c0bc8017032e1c2c08a8777046a08bc22e81c109d2025405f841d02764bbc18d833d21fe019418b84a302020394122812908b63ff42cf861b05be19148cb87a70f521eb4397879720221b9423c83c3094a127c33883bf13f500160018291000a003c47e8412801f2f040018291001e075c48b400f818a474c1148962800b000c0b782268007003c002802901ba007401e800301ae18141098c75206e006a00ed317221e42cc002802901de084c2de81b4801f0734007401b8046032c06c400f800a003c1fe8043001f00bc0028023061e003c00e903701d6006c06b80390aba0cdc04184bd0aae016c02e9157027a0be411c8951080a2b5200dd03712e243642b7801a803b003c0028029006200b4011830f004600e4041805d00b60074451852105ae16f417e8329048100b60188039005900c60028029001e035c08880ce801f001401190b321b6003c63e8e011146049482c815e805f001401480dd046a08c40b7802f037e00c4019815d0502016c02183510565010e002808a8067)) (q (ReplayFast.packedGroup 4 0x5441878645000602f4026800109d2108426a844309021664315400b8306001c0c280c480130e8c2c140078002001400181d90002001c00b80d70276003439f90ff2345001e00080170046065c11a81050eee00140018007033604540ec800d08b9001e00080170046065c082801b0eee00140018007006e00ec00481a1023a092c032839710120f1c42681d880130004011877703ae005c08280090002001c01b801700461ddc01d8127021a4aec08281970462002c00c826b01ca153400182f1108e03fa005c001002e008c00380370eee00ec08280af0f962022004c3c70525001e0008017020a018401181970272007c04b8292800300240bc832902f2002c0008006801705e400591651ed60754107400783ae001a005c1790356002c06f8e01023e3852003c005061e000c0039111000a0c3c026800301f200940bb400b801e075c002800302f20c3c88785930015003e0018005002e02040ab859303aa0464024400b800a000c003c091011e0132002c1d7000e05e4001859300260044146800f0016000c00280e3003a3d9c3298ee680274814146800f0016001c0bc81ab00061da42c980852036001400e8f671dce19647b84011801e002c001800501c600747b9400f851a003c00381790006164c01f90e302b2002c8c284c6801f) (q (ReplayFast.packedGroup 2 0x14001822d000a001c00181510016000418784e9096a12a425980f9009a02f4322875f0f4e1eac3d687970d6e0034062809f0c56115c240806d002a27047eb80c70012275415b8226801313641d1800908c61c1a006c00700060544005830f017a1d7c3d78713031a0b8c006806b002a07ac48a400d800e) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30745 : (runProg 6 (evenMask 217) (s30745,get4 s30745 0) p30745).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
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
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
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
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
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
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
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
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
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
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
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
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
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
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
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
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h24 h60 h63 h64 h76 h78 h80 h84 h88 h91 h103 h104 h107 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s30745 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4224 u103 103),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1148,(R Z5287 u103 103),Z1148,Z1148⟩,⟨Z2041,(R (R Z6470 u24 24) u88 88),Z2041,Z2041⟩,⟨Z2868,Z7492,Z2868,Z2868⟩⟩,⟨⟨(R u76 Z185 76),(R Z4524 u103 103),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u20 Z1424 20),Z5517,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u60 Z2245 60),Z6795,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3199,(R (R Z7640 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4694,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5709 u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2435,Z6949,Z2435,Z2435⟩,⟨Z3569,Z7730,Z3569,Z3569⟩⟩,⟨⟨Z776,(R Z4876 u103 103),Z776,Z776⟩,⟨Z1846,(R Z5858 u107 107),Z1846,Z1846⟩,⟨(R u60 (R u20 Z2646 20) 60),(R (R Z7176 u24 24) u88 88),(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩,⟨Z3829,Z7821,Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z35,Z4314,Z35,Z35⟩,⟨Z1254,(R Z5425 u107 107),Z1254,Z1254⟩,⟨(R u45 Z2084 45),Z6524,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z2958 60),(R (R Z7510 u24 24) u88 88),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u14 Z264 14),Z4556,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u93 Z1487 93),Z5555,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2299 45),(R (R Z6822 u24 24) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3311 u124 124) u127 127),(R (R (R Z7660 u24 24) u88 88) u104 104),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z499 76),Z4779,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1735,(R Z5730 u103 103),Z1735,Z1735⟩,⟨(R u113 Z2509 113),Z6989,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3641,Z7748,Z3641,Z3641⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5213,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1871,(R Z6072 u104 104),Z1871,Z1871⟩,⟨Z2744,(R Z7240 u104 104),Z2744,Z2744⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4379,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1329,Z5459,Z1329,Z1329⟩,⟨Z2158,Z6574,Z2158,Z2158⟩,⟨(R Z2998 u124 124),Z7535,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z308,Z4596,Z308,Z308⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5601,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2325 109),Z6845,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3359,(R (R Z7676 u24 24) u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u91 Z550 91),(R Z4818 u103 103),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1782,(R Z5763 u103 103),Z1782,Z1782⟩,⟨(R u49 Z2527 49),Z7019,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3690,Z7777,Z3690,Z3690⟩⟩,⟨⟨(R u20 Z992 20),Z5236,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1957,Z6196,Z1957,Z1957⟩,⟨Z2778,Z7275,Z2778,Z2778⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4442,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z1388 91),(R Z5483 u103 103),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2188,Z6636,Z2188,Z2188⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R (R Z7577 u24 24) u64 64) u88 88),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4633 u103 103),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u29 Z1555 29),(R Z5625 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2358 109),Z6863,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3460,Z7699,Z3460,Z3460⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R Z4851 u103 103),(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨Z1823,(R Z5805 u107 107),Z1823,Z1823⟩,⟨(R u49 Z2579 49),Z7092,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3737,(R Z7801 u104 104),Z3737,Z3737⟩⟩,⟨⟨(R u93 Z1082 93),Z5266,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1996,Z6416,Z1996,Z1996⟩,⟨(R (R Z2834 u103 103) u127 127),(R (R Z7340 u24 24) u88 88),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4230 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1172 u24 24),Z5293,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2045,(R (R Z6478 u24 24) u88 88),Z2045,Z2045⟩,⟨(R (R Z2889 u88 88) u104 104),Z7498,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4530 u107 107),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u91 Z1440 91),Z5535,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨Z2253,Z6803,Z2253,Z2253⟩,⟨Z3207,(R (R (R Z7644 u24 24) u88 88) u104 104),Z3207,Z3207⟩⟩,⟨⟨(R u1 Z408 1),Z4703,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5713,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2473,Z6957,Z2473,Z2473⟩,⟨Z3594,Z7734,Z3594,Z3594⟩⟩,⟨⟨(R u16 Z785 16),(R Z4881 u103 103),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1853,Z5992,Z1853,Z1853⟩,⟨Z2666,Z7205,Z2666,Z2666⟩,⟨Z3859,Z7830,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4331,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 (R u91 Z1292 91) 93),Z5434,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨(R u109 Z2128 109),Z6536,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2966,Z7515,Z2966,Z2966⟩⟩,⟨⟨Z283,Z4564,Z283,Z283⟩,⟨(R u93 Z1491 93),(R Z5561 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2313 109),(R (R Z6826 u24 24) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R (R Z7664 u24 24) u88 88) u104 104),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z512,Z4802,Z512,Z512⟩,⟨Z1751,Z5736,Z1751,Z1751⟩,⟨(R u113 Z2513 113),(R Z7001 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3647,Z7755,Z3647,Z3647⟩⟩,⟨⟨Z926,Z5217,Z926,Z926⟩,⟨(R u109 Z1906 109),Z6118,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2753,Z7251,Z2753,Z2753⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4395,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1344,(R Z5465 u103 103),Z1344,Z1344⟩,⟨Z2162,Z6586,Z2162,Z2162⟩,⟨(R (R (R Z3046 u107 107) u124 124) u127 127),Z7553,(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R (R Z3046 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z321,Z4603,Z321,Z321⟩,⟨(R u29 Z1507 29),Z5606,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2330 45),Z6849,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3386,(R (R Z7680 u24 24) u88 88),Z3386,Z3386⟩⟩,⟨⟨(R u76 Z595 76),Z4824,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1788,Z5781,Z1788,Z1788⟩,⟨(R u113 Z2549 113),(R Z7035 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3708,Z7782,Z3708,Z3708⟩⟩,⟨⟨(R u20 Z999 20),Z5240,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1970,Z6258,Z1970,Z1970⟩,⟨Z2783,Z7309,Z2783,Z2783⟩,Z4016⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4452,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1395 91),Z5489,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2199,Z6660,Z2199,Z2199⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7583,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u16 Z355 16),(R Z4644 u103 103),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5630 u103 103),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2382,Z6871,Z2382,Z2382⟩,⟨Z3508,(R Z7709 u104 104),Z3508,Z3508⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4855,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1827,(R Z5819 u103 103),Z1827,Z1827⟩,⟨(R u113 Z2602 113),(R (R Z7111 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3756,(R Z7805 u104 104),Z3756,Z3756⟩⟩,⟨⟨(R Z1116 u24 24),(R Z5271 u107 107),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2002,Z6426,Z2002,Z2002⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7362 u104 104),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,Z4199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4236,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1193,(R Z5299 u107 107),Z1193,Z1193⟩,⟨Z2049,(R (R Z6486 u24 24) u88 88),Z2049,Z2049⟩,⟨(R u49 Z2895 49),(R (R Z7502 u24 24) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4535,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1468 29),Z5540,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2264 u12 12),Z6812,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R Z7651 u24 24) u64 64) u88 88),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z455,Z4769,Z455,Z455⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5719 u107 107),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R (R Z6974 u24 24) u88 88) u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3615,Z7739,Z3615,Z3615⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),(R Z4890 u107 107),(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨Z1860,Z6008,Z1860,Z1860⟩,⟨(R (R Z2678 u84 84) u124 124),Z7212,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,⟨Z3866,Z7840,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4340 u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1310,Z5438,Z1310,Z1310⟩,⟨Z2144,Z6544,Z2144,Z2144⟩,⟨Z2989,Z7519,Z2989,Z2989⟩⟩,⟨⟨Z292,Z4572,Z292,Z292⟩,⟨(R u93 Z1495 93),Z5570,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2317 109),Z6833,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3323,(R (R Z7668 u24 24) u88 88),Z3323,Z3323⟩⟩,⟨⟨(R Z534 u12 12),(R Z4807 u107 107),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1756,Z5743,Z1756,Z1756⟩,⟨(R u113 Z2517 113),(R Z7009 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3674,(R Z7769 u104 104),Z3674,Z3674⟩⟩,⟨⟨(R Z932 u84 84),Z5224,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1936,Z6136,Z1936,Z1936⟩,⟨Z2769,Z7262,Z2769,Z2769⟩,Z3982⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4404,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1349,Z5471,Z1349,Z1349⟩,⟨Z2177,(R Z6606 u104 104),Z2177,Z2177⟩,⟨(R u60 Z3060 60),(R Z7565 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z329,Z4615,Z329,Z329⟩,⟨(R u93 Z1527 93),Z5613,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2334 45),Z6854,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3424,(R (R (R Z7684 u24 24) u64 64) u88 88),Z3424,Z3424⟩⟩,⟨⟨(R u76 Z605 76),(R Z4830 u103 103),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R Z1814 u103 103),(R Z5791 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2553 113),Z7054,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3716,(R Z7786 u64 64),Z3716,Z3716⟩⟩,⟨⟨(R u20 Z1009 20),Z5245,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R Z1974 u104 104),(R (R Z6354 u24 24) u88 88),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2787,Z7314,Z2787,Z2787⟩,(R Z4027 u107 107)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4514,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u91 Z1406 91),(R Z5495 u107 107),(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨Z2210,Z6696,Z2210,Z2210⟩,⟨(R (R Z3179 u61 61) u64 64),Z7616,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u16 Z362 16),Z4659,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5636,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u45 Z2386 45),(R Z6877 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3531,Z7715,Z3531,Z3531⟩⟩,⟨⟨Z724,(R Z4862 u107 107),Z724,Z724⟩,⟨Z1831,(R (R Z5826 u103 103) u107 107),Z1831,Z1831⟩,⟨(R u113 Z2612 113),Z7138,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3761,(R Z7812 u104 104),Z3761,Z3761⟩⟩,⟨⟨Z1128,(R Z5277 u103 103),Z1128,Z1128⟩,⟨Z2033,(R (R Z6454 u24 24) u88 88),Z2033,Z2033⟩,⟨Z2846,(R Z7370 u104 104),Z2846,Z2846⟩,Z4210⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4245,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1197 u88 88),Z5308,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2053,Z6496,Z2053,Z2053⟩,⟨(R u113 Z2934 113),(R (R Z7506 u24 24) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u14 Z256 14),Z4540,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5551 u103 103),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u76 Z2286 76),(R (R Z6818 u24 24) u88 88),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3304,(R (R Z7655 u24 24) u88 88),Z3304,Z3304⟩⟩,⟨⟨(R u14 Z478 14),Z4775,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5725 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2505 49),(R (R Z6979 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3633,(R Z7743 u104 104),Z3633,Z3633⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4899,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1867 u104 104),Z6024,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2708 113),(R (R Z7231 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3875,(R Z7851 u64 64),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4356,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1322,Z5455,Z1322,Z1322⟩,⟨Z2152,Z6560,Z2152,Z2152⟩,⟨(R Z2993 u124 124),Z7524,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4590 u103 103),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u93 Z1499 93),Z5579,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2321 109),(R Z6840 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3337,(R (R (R Z7672 u24 24) u64 64) u88 88),Z3337,Z3337⟩⟩,⟨⟨(R u91 (R u76 Z541 76) 91),Z4813,(R u91 (R u76 Z541 76) 91),(R u91 (R u76 Z541 76) 91)⟩,⟨Z1762,Z5754,Z1762,Z1762⟩,⟨(R u113 Z2521 113),(R Z7014 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3682,(R Z7773 u104 104),Z3682,Z3682⟩⟩,⟨⟨(R u91 Z979 91),(R Z5229 u107 107),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1945,Z6156,Z1945,Z1945⟩,⟨Z2774,(R Z7268 u104 104),Z2774,Z2774⟩,Z3992⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4426,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1356,Z5476,Z1356,Z1356⟩,⟨Z2184,(R Z6620 u104 104),Z2184,Z2184⟩,⟨(R u60 Z3067 60),(R (R Z7572 u24 24) u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z340,(R (R Z4627 u103 103) u107 107),Z340,Z340⟩,⟨(R u93 Z1533 93),(R Z5619 u107 107),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6858 u104 104),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3454,(R Z7689 u104 104),Z3454,Z3454⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4834,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1819,Z5797,Z1819,Z1819⟩,⟨(R u113 Z2557 113),Z7086,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3725,(R Z7797 u104 104),Z3725,Z3725⟩⟩,⟨⟨(R u29 Z1044 29),Z5261,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1983,(R Z6400 u64 64),Z1983,Z1983⟩,⟨(R u63 Z2804 63),Z7318,(R u63 Z2804 63),(R u63 Z2804 63)⟩,Z4032⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4519,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u91 Z1410 91),Z5504,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨Z2215,Z6726,Z2215,Z2215⟩,⟨(R Z3183 u61 61),(R (R Z7636 u24 24) u88 88),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u16 Z371 16),(R Z4675 u107 107),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u16 Z1612 16),Z5643,(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6918,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3543,Z7721,Z3543,Z3543⟩⟩,⟨⟨(R Z771 u80 80),Z4869,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1835,Z5845,Z1835,Z1835⟩,⟨(R u113 Z2616 113),(R Z7146 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3773,(R (R Z7816 u64 64) u104 104),Z3773,Z3773⟩⟩,⟨⟨(R Z1143 u88 88),Z5281,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2037,(R (R (R Z6462 u24 24) u88 88) u104 104),Z2037,Z2037⟩,⟨(R (R Z2864 u24 24) u64 64),Z7386,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,Z4219⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4226,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1167,(R Z5288 u103 103),Z1167,Z1167⟩,⟨Z2042,(R (R Z6472 u24 24) u88 88),Z2042,Z2042⟩,⟨Z2871,Z7494,Z2871,Z2871⟩⟩,⟨⟨(R Z190 u84 84),Z4526,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u60 Z1426 60),Z5532,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2247,Z6797,Z2247,Z2247⟩,⟨Z3202,(R (R Z7641 u24 24) u88 88),Z3202,Z3202⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4695,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R Z1655 u80 80),Z5710,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u16 Z2453 16),Z6950,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3570,(R Z7731 u64 64),Z3570,Z3570⟩⟩,⟨⟨(R u16 (R u14 Z779 14) 16),(R (R Z4877 u103 103) u107 107),(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨Z1847,Z5864,Z1847,Z1847⟩,⟨(R u20 Z2647 20),(R Z7180 u104 104),(R u20 Z2647 20),(R u20 Z2647 20)⟩,⟨Z3830,(R Z7822 u64 64),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4318,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 (R u91 Z1281 91) 93),Z5426,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨(R u45 Z2095 45),Z6528,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u60 Z2959 60),(R (R (R Z7511 u24 24) u64 64) u88 88),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4558 u103 103),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u93 Z1488 93),Z5557,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2303 45),(R (R Z6823 u24 24) u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R Z3312 u124 124) u127 127),(R (R (R Z7661 u24 24) u88 88) u104 104),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z500 76),Z4780,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1736,(R Z5732 u107 107),Z1736,Z1736⟩,⟨(R u113 Z2510 113),Z6992,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3642,Z7749,Z3642,Z3642⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5214 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u45 Z1873 45),Z6080,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2748,Z7245,Z2748,Z2748⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4380,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1333,Z5460,Z1333,Z1333⟩,⟨Z2159,Z6576,Z2159,Z2159⟩,⟨Z2999,Z7536,Z2999,Z2999⟩⟩,⟨⟨Z309,(R Z4599 u107 107),Z309,Z309⟩,⟨(R u29 Z1504 29),(R Z5602 u107 107),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2326 109),Z6846,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3361,(R (R (R Z7677 u24 24) u64 64) u88 88),Z3361,Z3361⟩⟩,⟨⟨(R u91 Z555 91),Z4819,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1783,(R Z5764 u103 103),Z1783,Z1783⟩,⟨(R u49 Z2528 49),Z7020,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3691,Z7778,Z3691,Z3691⟩⟩,⟨⟨(R u20 Z993 20),Z5237,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1960,Z6212,Z1960,Z1960⟩,⟨Z2780,Z7276,Z2780,Z2780⟩,Z4007⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4444,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z1389 91),(R Z5484 u103 103),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2191,Z6644,Z2191,Z2191⟩,⟨(R (R u60 Z3075 60) u64 64),Z7579,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z351 u103 103),(R Z4635 u103 103),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5626 u103 103) u107 107),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2360 109),Z6864,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3462,(R Z7705 u104 104),Z3462,Z3462⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4852,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨Z1824,Z5807,Z1824,Z1824⟩,⟨(R u49 Z2587 49),Z7093,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3738,(R (R Z7802 u64 64) u104 104),Z3738,Z3738⟩⟩,⟨⟨(R u93 Z1083 93),Z5268,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1998,(R Z6418 u104 104),Z1998,Z1998⟩,⟨(R Z2835 u127 127),(R (R (R Z7342 u24 24) u64 64) u88 88),(R Z2835 u127 127),(R Z2835 u127 127)⟩,Z4194⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4231 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1173 u24 24),Z5294,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2046,(R (R Z6480 u24 24) u88 88),Z2046,Z2046⟩,⟨(R (R Z2890 u88 88) u104 104),Z7499,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4531 u107 107),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u91 (R u76 Z1442 76) 91),(R Z5536 u107 107),(R u91 (R u76 Z1442 76) 91),(R u91 (R u76 Z1442 76) 91)⟩,⟨(R u60 Z2254 60),(R Z6805 u64 64),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3208,(R (R Z7645 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u65 Z434 65),Z4704,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5715,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2482 u104 104),(R (R Z6959 u24 24) u88 88),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3596,Z7735,Z3596,Z3596⟩⟩,⟨⟨(R u16 Z787 16),Z4885,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1854,Z5996,Z1854,Z1854⟩,⟨(R Z2675 u124 124),Z7206,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3860,(R Z7831 u64 64),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4332,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 (R u91 Z1293 91) 93),(R Z5435 u103 103),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨(R Z2133 u107 107),(R Z6538 u104 104),(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨Z2978,Z7516,Z2978,Z2978⟩⟩,⟨⟨Z285,(R Z4567 u107 107),Z285,Z285⟩,⟨(R u93 Z1492 93),(R Z5566 u107 107),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2314 109),(R (R (R Z6828 u24 24) u64 64) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3316 u124 124),(R (R (R Z7665 u24 24) u88 88) u104 104),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z525,Z4804,Z525,Z525⟩,⟨Z1752,(R Z5738 u107 107),Z1752,Z1752⟩,⟨(R u113 Z2514 113),Z7002,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3651,Z7756,Z3651,Z3651⟩⟩,⟨⟨Z927,Z5218,Z927,Z927⟩,⟨(R Z1920 u103 103),(R (R Z6122 u24 24) u88 88),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2754,(R Z7257 u104 104),Z2754,Z2754⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4399 u107 107),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1345,Z5466,Z1345,Z1345⟩,⟨Z2164,Z6588,Z2164,Z2164⟩,⟨(R u60 Z3054 60),Z7554,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z322,Z4604,Z322,Z322⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5608,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2331 45),Z6850,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3413,(R (R (R Z7681 u24 24) u64 64) u88 88),Z3413,Z3413⟩⟩,⟨⟨(R u76 Z599 76),Z4827,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1789,Z5784,Z1789,Z1789⟩,⟨(R u113 Z2550 113),Z7039,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3710,Z7783,Z3710,Z3710⟩⟩,⟨⟨(R u20 Z1003 20),(R Z5241 u107 107),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1971 u104 104),(R Z6262 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2784,Z7310,Z2784,Z2784⟩,(R Z4020 u103 103)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4462,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1396 91),Z5490,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨Z2203,Z6664,Z2203,Z2203⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7585,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z357,(R Z4651 u107 107),Z357,Z357⟩,⟨(R u93 (R u91 Z1580 91) 93),(R Z5632 u107 107),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u45 Z2383 45),Z6872,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3509,(R Z7710 u104 104),Z3509,Z3509⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z4857,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨Z1828,(R Z5821 u103 103),Z1828,Z1828⟩,⟨(R u113 Z2603 113),(R (R Z7114 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3758,(R Z7806 u104 104),Z3758,Z3758⟩⟩,⟨⟨(R Z1117 u24 24),Z5272,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2003,Z6440,Z2003,Z2003⟩,⟨Z2840,Z7363,Z2840,Z2840⟩,Z4202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4238,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1194,(R Z5301 u107 107),Z1194,Z1194⟩,⟨Z2050,(R (R Z6488 u24 24) u88 88),Z2050,Z2050⟩,⟨(R u113 Z2921 113),(R (R Z7503 u24 24) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z244,Z4536,Z244,Z244⟩,⟨(R u29 Z1473 29),(R Z5543 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2279,Z6813,Z2279,Z2279⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R (R Z7652 u24 24) u88 88) u104 104),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z459,Z4770,Z459,Z459⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5720,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z6975 u24 24) u88 88),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3619,(R Z7740 u64 64),Z3619,Z3619⟩⟩,⟨⟨(R u16 Z797 16),(R Z4892 u107 107),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1864,Z6012,Z1864,Z1864⟩,⟨(R (R Z2679 u84 84) u124 124),Z7213,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,⟨Z3868,(R Z7841 u64 64),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4347 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1315,Z5439,Z1315,Z1315⟩,⟨Z2145,Z6546,Z2145,Z2145⟩,⟨Z2990,Z7520,Z2990,Z2990⟩⟩,⟨⟨(R Z294 u78 78),Z4576,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u93 Z1496 93),(R Z5572 u107 107),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2318 109),Z6834,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3325,(R (R Z7669 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R (R Z536 u12 12) u27 27),Z4808,(R (R Z536 u12 12) u27 27),(R (R Z536 u12 12) u27 27)⟩,⟨Z1759,Z5745,Z1759,Z1759⟩,⟨(R u113 Z2518 113),(R Z7010 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3675,(R Z7770 u104 104),Z3675,Z3675⟩⟩,⟨⟨(R Z933 u84 84),Z5225,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1937,(R Z6138 u104 104),Z1937,Z1937⟩,⟨Z2771,(R Z7265 u104 104),Z2771,Z2771⟩,Z3983⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4407,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1353,(R Z5473 u103 103),Z1353,Z1353⟩,⟨Z2178,(R Z6608 u104 104),Z2178,Z2178⟩,⟨(R u60 Z3061 60),(R (R Z7567 u24 24) u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z331,Z4616,Z331,Z331⟩,⟨(R u93 Z1528 93),Z5615,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2335 45),(R Z6855 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3427,(R (R (R Z7686 u24 24) u64 64) u88 88),Z3427,Z3427⟩⟩,⟨⟨(R u76 Z606 76),Z4831,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R Z1815 u107 107),(R Z5792 u103 103),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u113 Z2554 113),(R (R Z7083 u24 24) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3718,Z7792,Z3718,Z3718⟩⟩,⟨⟨(R (R u20 Z1011 20) u24 24),Z5258,(R (R u20 Z1011 20) u24 24),(R (R u20 Z1011 20) u24 24)⟩,⟨Z1975,(R (R Z6356 u24 24) u88 88),Z1975,Z1975⟩,⟨(R u63 Z2795 63),Z7315,(R u63 Z2795 63),(R u63 Z2795 63)⟩,(R Z4028 u107 107)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4515,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u91 Z1407 91),(R Z5497 u107 107),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨Z2211,Z6704,Z2211,Z2211⟩,⟨(R (R Z3180 u61 61) u64 64),Z7620,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u16 Z364 16),Z4666,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u93 (R u91 Z1591 91) 93),(R Z5638 u107 107),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u45 Z2393 45),Z6887,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3533,Z7716,Z3533,Z3533⟩⟩,⟨⟨(R u16 Z729 16),Z4863,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1832,(R Z5828 u103 103),Z1832,Z1832⟩,⟨(R u113 Z2613 113),Z7139,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3762,(R Z7813 u104 104),Z3762,Z3762⟩⟩,⟨⟨Z1139,Z5278,Z1139,Z1139⟩,⟨Z2034,(R (R Z6456 u24 24) u88 88),Z2034,Z2034⟩,⟨Z2852,(R Z7371 u104 104),Z2852,Z2852⟩,Z4211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4246,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1198 u88 88),Z5420,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2055,(R Z6504 u104 104),Z2055,Z2055⟩,⟨Z2946,(R (R Z7507 u24 24) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u14 Z261 14),Z4546,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u93 Z1484 93),Z5552,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2289 u107 107) u124 124),(R (R Z6819 u24 24) u88 88),(R (R Z2289 u107 107) u124 124),(R (R Z2289 u107 107) u124 124)⟩,⟨Z3305,(R (R Z7656 u24 24) u88 88),Z3305,Z3305⟩⟩,⟨⟨(R Z483 u12 12),(R Z4776 u103 103),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1712,(R (R Z5726 u103 103) u107 107),Z1712,Z1712⟩,⟨(R u113 Z2506 113),(R (R (R Z6981 u24 24) u64 64) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3635,(R Z7745 u104 104),Z3635,Z3635⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5209,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1868,(R (R Z6054 u24 24) u88 88),Z1868,Z1868⟩,⟨(R u113 Z2713 113),(R (R Z7234 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3876,(R Z7852 u64 64),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4362,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1323,(R Z5456 u103 103),Z1323,Z1323⟩,⟨Z2155,Z6564,Z2155,Z2155⟩,⟨(R Z2994 u124 124),Z7525,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4591 u103 103),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1500,Z5598,Z1500,Z1500⟩,⟨(R u109 Z2322 109),Z6841,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3339,(R (R Z7673 u24 24) u88 88),Z3339,Z3339⟩⟩,⟨⟨(R u76 Z543 76),Z4815,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1763,Z5756,Z1763,Z1763⟩,⟨Z2522,(R (R Z7015 u64 64) u104 104),Z2522,Z2522⟩,⟨Z3684,(R Z7774 u104 104),Z3684,Z3684⟩⟩,⟨⟨(R u91 Z980 91),Z5230,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1946,Z6184,Z1946,Z1946⟩,⟨Z2775,(R Z7269 u104 104),Z2775,Z2775⟩,Z3998⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4430,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1357,Z5479,Z1357,Z1357⟩,⟨Z2185,(R Z6624 u104 104),Z2185,Z2185⟩,⟨(R u60 Z3068 60),(R (R Z7573 u24 24) u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z343,(R Z4630 u103 103),Z343,Z343⟩,⟨(R u93 Z1535 93),Z5620,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6860 u104 104),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3455,Z7691,Z3455,Z3455⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4836,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨Z1820,Z5798,Z1820,Z1820⟩,⟨(R u113 Z2558 113),Z7088,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3729,(R Z7798 u104 104),Z3729,Z3729⟩⟩,⟨⟨(R u93 Z1070 93),(R Z5262 u107 107),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1984,(R (R Z6402 u24 24) u88 88),Z1984,Z1984⟩,⟨(R u63 Z2807 63),Z7321,(R u63 Z2807 63),(R u63 Z2807 63)⟩,Z4041⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4520,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u91 Z1411 91),Z5510,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨Z2242,Z6759,Z2242,Z2242⟩,⟨Z3195,(R (R Z7637 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨Z380,(R Z4676 u107 107),Z380,Z380⟩,⟨(R (R Z1628 u24 24) u64 64),Z5645,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 Z2397 45),(R (R Z6920 u24 24) u88 88),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3563,(R Z7722 u64 64),Z3563,Z3563⟩⟩,⟨⟨(R Z772 u80 80),Z4871,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1836,Z5848,Z1836,Z1836⟩,⟨(R u113 Z2617 113),Z7152,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3823,(R (R Z7817 u64 64) u104 104),Z3823,Z3823⟩⟩,⟨⟨(R Z1144 u88 88),Z5283,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2038,(R (R (R Z6464 u24 24) u88 88) u104 104),Z2038,Z2038⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7489 u24 24) u88 88),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,Z4220⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4227,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1170 u24 24),(R Z5290 u103 103),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2043,(R (R Z6474 u24 24) u88 88),Z2043,Z2043⟩,⟨Z2877,Z7495,Z2877,Z2877⟩⟩,⟨⟨(R u1 Z195 1),Z4527,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5533,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u60 Z2248 60),Z6800,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3205,(R (R (R Z7642 u24 24) u64 64) u88 88),Z3205,Z3205⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4696,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5711 u107 107),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R Z2456 u64 64),Z6952,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3589,(R Z7732 u64 64),Z3589,Z3589⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),(R Z4878 u103 103),(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨Z1848,(R (R Z5982 u24 24) u88 88),Z1848,Z1848⟩,⟨(R u60 (R u20 Z2648 20) 60),(R (R Z7203 u24 24) u88 88),(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩,⟨Z3854,Z7824,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4326,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1286 93),Z5432,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2107,(R Z6532 u64 64),Z2107,Z2107⟩,⟨(R u60 Z2962 60),Z7512,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z276,(R Z4560 u103 103),Z276,Z276⟩,⟨(R u93 Z1489 93),(R Z5559 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2306 45),(R (R Z6824 u24 24) u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R (R Z7662 u24 24) u88 88) u104 104),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z501 76),Z4782,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1737,Z5733,Z1737,Z1737⟩,⟨(R u113 Z2511 113),Z6994,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3644,Z7751,Z3644,Z3644⟩⟩,⟨⟨Z883,Z5215,Z883,Z883⟩,⟨(R u45 Z1885 45),(R Z6100 u64 64),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2749,Z7248,Z2749,Z2749⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4384,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1335,Z5462,Z1335,Z1335⟩,⟨Z2160,Z6578,Z2160,Z2160⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7537,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z310,(R Z4600 u107 107),Z310,Z310⟩,⟨(R u29 Z1505 29),Z5603,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2328 109),(R Z6847 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3382,(R (R Z7678 u24 24) u88 88),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z593 76),(R Z4820 u107 107),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1786,(R Z5774 u107 107),Z1786,Z1786⟩,⟨(R u49 Z2530 49),Z7024,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3704,Z7779,Z3704,Z3704⟩⟩,⟨⟨(R u20 Z997 20),Z5238,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1968,Z6242,Z1968,Z1968⟩,⟨Z2781,Z7307,Z2781,Z2781⟩,Z4008⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4450,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z1391 91),(R Z5486 u103 103),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2197,Z6648,Z2197,Z2197⟩,⟨(R (R u60 Z3077 60) u64 64),Z7581,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4636 u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1567 29),(R Z5627 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2361 109),(R Z6868 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3465,(R Z7706 u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4853 u107 107),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1825,Z5809,Z1825,Z1825⟩,⟨(R u49 Z2589 49),(R (R Z7107 u24 24) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3739,(R Z7803 u104 104),Z3739,Z3739⟩⟩,⟨⟨Z1095,(R Z5269 u103 103),Z1095,Z1095⟩,⟨Z1999,Z6422,Z1999,Z1999⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z7345 u104 104),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩,Z4195⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4232 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1174,Z5296,Z1174,Z1174⟩,⟨Z2047,(R (R Z6482 u24 24) u88 88),Z2047,Z2047⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z7500 u64 64),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4532 u107 107),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u91 (R u76 Z1445 76) 91),Z5537,(R u91 (R u76 Z1445 76) 91),(R u91 (R u76 Z1445 76) 91)⟩,⟨(R u60 Z2256 60),(R (R Z6806 u24 24) u88 88),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3209,(R (R Z7646 u24 24) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z440 65),Z4715,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5717 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z6971 u24 24) u88 88),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3613,Z7736,Z3613,Z3613⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),Z4887,(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1858,(R Z6000 u104 104),Z1858,Z1858⟩,⟨(R (R Z2676 u84 84) u124 124),Z7209,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,⟨Z3861,(R Z7832 u64 64),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4334,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1307,Z5436,Z1307,Z1307⟩,⟨Z2136,(R Z6540 u104 104),Z2136,Z2136⟩,⟨Z2979,Z7517,Z2979,Z2979⟩⟩,⟨⟨Z286,(R Z4568 u107 107),Z286,Z286⟩,⟨(R u93 Z1493 93),Z5567,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2315 109),Z6830,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3319,(R (R (R (R Z7666 u24 24) u64 64) u88 88) u104 104),Z3319,Z3319⟩⟩,⟨⟨Z530,(R Z4805 u103 103),Z530,Z530⟩,⟨Z1753,(R Z5739 u107 107),Z1753,Z1753⟩,⟨(R u113 Z2515 113),Z7003,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3671,Z7757,Z3671,Z3671⟩⟩,⟨⟨(R Z930 u84 84),Z5220,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1924,(R (R Z6124 u24 24) u88 88),Z1924,Z1924⟩,⟨Z2762,Z7258,Z2762,Z2762⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4402,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1347,Z5468,Z1347,Z1347⟩,⟨Z2170,Z6596,Z2170,Z2170⟩,⟨(R u60 Z3055 60),Z7555,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z325,Z4607,Z325,Z325⟩,⟨(R u29 Z1509 29),(R Z5609 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2332 45),Z6851,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3417,(R (R Z7682 u24 24) u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u76 Z600 76),Z4828,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R (R Z1812 u103 103) u107 107),(R Z5789 u103 103),(R (R Z1812 u103 103) u107 107),(R (R Z1812 u103 103) u107 107)⟩,⟨(R u113 Z2551 113),(R (R Z7041 u24 24) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3713,Z7784,Z3713,Z3713⟩⟩,⟨⟨(R u20 Z1004 20),Z5242,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1972 u104 104),Z6266,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2785,Z7311,Z2785,Z2785⟩,Z4023⟩⟩,⟨⟨⟨Z139,Z4464,Z139,Z139⟩,⟨(R u91 Z1401 91),Z5492,(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨Z2204,(R Z6672 u64 64),Z2204,Z2204⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7587 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 Z358 16),Z4654,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u93 Z1581 93),Z5633,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2384 45),(R Z6873 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3527,Z7712,Z3527,Z3527⟩⟩,⟨⟨(R u16 (R u14 Z684 14) 16),Z4859,(R u16 (R u14 Z684 14) 16),(R u16 (R u14 Z684 14) 16)⟩,⟨Z1829,(R (R Z5823 u103 103) u107 107),Z1829,Z1829⟩,⟨(R u113 Z2604 113),(R (R Z7115 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3759,(R (R Z7807 u64 64) u104 104),Z3759,Z3759⟩⟩,⟨⟨(R Z1119 u24 24),Z5273,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2031,(R (R Z6450 u24 24) u88 88),Z2031,Z2031⟩,⟨Z2841,Z7364,Z2841,Z2841⟩,Z4203⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4239,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1195 u88 88),Z5303,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2051,(R (R (R Z6490 u24 24) u64 64) u88 88),Z2051,Z2051⟩,⟨(R u113 Z2927 113),(R (R (R Z7504 u24 24) u88 88) u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z247,Z4538,Z247,Z247⟩,⟨(R u29 Z1474 29),(R Z5545 u107 107),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u76 Z2281 76),Z6815,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7653 u24 24) u88 88),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u14 Z465 14),Z4771,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5721,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z6976 u24 24) u88 88),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3620,(R Z7741 u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u16 (R Z802 u12 12) 16),Z4894,(R u16 (R Z802 u12 12) 16),(R u16 (R Z802 u12 12) 16)⟩,⟨(R Z1865 u104 104),Z6016,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R (R Z2680 u84 84) u124 124),(R (R Z7229 u24 24) u88 88),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,⟨Z3873,(R Z7842 u64 64),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4350,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1317,Z5441,Z1317,Z1317⟩,⟨Z2150,Z6548,Z2150,Z2150⟩,⟨Z2991,(R Z7521 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R Z295 u78 78),Z4583,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u93 Z1497 93),(R Z5573 u107 107),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2319 109),(R Z6838 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3333,(R (R Z7670 u24 24) u88 88),Z3333,Z3333⟩⟩,⟨⟨(R (R Z537 u12 12) u27 27),Z4809,(R (R Z537 u12 12) u27 27),(R (R Z537 u12 12) u27 27)⟩,⟨Z1760,Z5748,Z1760,Z1760⟩,⟨(R u113 Z2519 113),(R Z7011 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3677,(R Z7771 u104 104),Z3677,Z3677⟩⟩,⟨⟨Z934,(R Z5227 u103 103),Z934,Z934⟩,⟨Z1940,Z6146,Z1940,Z1940⟩,⟨Z2772,(R Z7266 u104 104),Z2772,Z2772⟩,Z3984⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4415,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1354,Z5474,Z1354,Z1354⟩,⟨Z2182,(R Z6612 u104 104),Z2182,Z2182⟩,⟨(R u60 Z3062 60),(R (R Z7568 u24 24) u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z332,(R Z4623 u103 103),Z332,Z332⟩,⟨(R u93 Z1530 93),(R Z5617 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6856 u104 104),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3451,(R (R (R Z7687 u24 24) u64 64) u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u76 Z607 76),(R Z4832 u107 107),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z5794 u103 103),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u113 Z2555 113),Z7084,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3719,Z7794,Z3719,Z3719⟩⟩,⟨⟨(R (R u20 Z1015 20) u24 24),Z5259,(R (R u20 Z1015 20) u24 24),(R (R u20 Z1015 20) u24 24)⟩,⟨(R Z1976 u104 104),Z6366,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u63 Z2796 63),Z7316,(R u63 Z2796 63),(R u63 Z2796 63)⟩,Z4030⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4516,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u91 Z1408 91),Z5499,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨Z2212,(R (R Z6719 u24 24) u88 88),Z2212,Z2212⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7633 u24 24) u88 88),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z366,Z4667,Z366,Z366⟩,⟨(R u93 Z1593 93),(R Z5639 u107 107),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z6889 u24 24) u88 88),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3536,Z7719,Z3536,Z3536⟩⟩,⟨⟨(R Z750 u13 13),Z4866,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1833,(R Z5839 u107 107),Z1833,Z1833⟩,⟨(R u113 Z2614 113),Z7142,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3763,(R (R Z7814 u64 64) u104 104),Z3763,Z3763⟩⟩,⟨⟨Z1140,(R Z5279 u107 107),Z1140,Z1140⟩,⟨Z2035,(R (R Z6458 u24 24) u88 88),Z2035,Z2035⟩,⟨(R Z2861 u64 64),(R Z7375 u104 104),(R Z2861 u64 64),(R Z2861 u64 64)⟩,Z4212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4247,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1199 u88 88),Z5421,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2056,Z6508,Z2056,Z2056⟩,⟨(R u60 Z2950 60),(R (R Z7508 u24 24) u88 88),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u14 Z262 14),Z4547,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u93 Z1485 93),(R Z5553 u107 107),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2297 45),(R (R Z6820 u24 24) u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3306,(R (R Z7657 u24 24) u88 88),Z3306,Z3306⟩⟩,⟨⟨(R u76 Z488 76),Z4777,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1723,(R Z5727 u103 103),Z1723,Z1723⟩,⟨(R u113 Z2507 113),Z6985,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3637,(R Z7746 u104 104),Z3637,Z3637⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5211,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1869 u104 104),(R (R Z6056 u24 24) u88 88),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2731,(R (R (R Z7237 u24 24) u64 64) u88 88),Z2731,Z2731⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4364,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1327,Z5457,Z1327,Z1327⟩,⟨Z2156,(R Z6570 u104 104),Z2156,Z2156⟩,⟨(R Z2995 u124 124),Z7532,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4592 u103 103),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u29 Z1501 29),Z5599,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2323 109),Z6842,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3351,(R (R Z7674 u24 24) u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u91 (R u76 Z544 76) 91),Z4816,(R u91 (R u76 Z544 76) 91),(R u91 (R u76 Z544 76) 91)⟩,⟨Z1765,Z5757,Z1765,Z1765⟩,⟨(R u49 Z2523 49),Z7016,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3688,(R (R Z7775 u64 64) u104 104),Z3688,Z3688⟩⟩,⟨⟨(R Z985 u84 84),Z5231,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1948,(R (R Z6186 u24 24) u88 88),Z1948,Z1948⟩,⟨Z2776,(R Z7270 u104 104),Z2776,Z2776⟩,Z4000⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4432,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1358,(R Z5481 u103 103),Z1358,Z1358⟩,⟨Z2186,Z6630,Z2186,Z2186⟩,⟨(R u60 Z3072 60),(R (R Z7574 u24 24) u88 88),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4631 u103 103),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R Z1552 u78 78),Z5621,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2356 109),(R Z6861 u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3456,Z7694,Z3456,Z3456⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4849,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨Z1821,(R Z5802 u107 107),Z1821,Z1821⟩,⟨Z2575,Z7089,Z2575,Z2575⟩,⟨Z3733,(R Z7799 u104 104),Z3733,Z3733⟩⟩,⟨⟨(R u93 Z1076 93),Z5263,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1987,(R (R Z6404 u24 24) u88 88),Z1987,Z1987⟩,⟨Z2817,Z7325,Z2817,Z2817⟩,Z4042⟩⟩,⟨⟨⟨Z180,(R Z4522 u103 103),Z180,Z180⟩,⟨(R u91 Z1412 91),(R Z5515 u107 107),(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨Z2243,Z6793,Z2243,Z2243⟩,⟨Z3197,(R (R Z7638 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4679 u107 107),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1639,Z5648,Z1639,Z1639⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6924 u104 104),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3564,Z7724,Z3564,Z3564⟩⟩,⟨⟨(R Z773 u80 80),Z4872,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1837,(R Z5853 u107 107),Z1837,Z1837⟩,⟨Z2628,Z7154,Z2628,Z2628⟩,⟨Z3826,Z7819,Z3826,Z3826⟩⟩,⟨⟨(R Z1145 u88 88),(R Z5285 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2039,(R (R Z6466 u24 24) u88 88),Z2039,Z2039⟩,⟨(R (R Z2866 u24 24) u64 64),Z7490,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,(R Z4222 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4228,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1171 u24 24),(R Z5292 u107 107),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2044,(R (R Z6476 u24 24) u88 88),Z2044,Z2044⟩,⟨(R Z2887 u104 104),Z7496,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R Z218 u13 13),Z4528,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨(R u60 (R u20 Z1431 20) 60),(R Z5534 u103 103),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u60 Z2250 60),Z6801,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3206,(R (R Z7643 u24 24) u88 88),Z3206,Z3206⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4702,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5712,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2467,Z6953,Z2467,Z2467⟩,⟨Z3591,(R Z7733 u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u16 (R u14 Z781 14) 16),(R Z4879 u103 103),(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨Z1852,(R (R Z5984 u24 24) u88 88),Z1852,Z1852⟩,⟨Z2660,Z7204,Z2660,Z2660⟩,⟨Z3858,(R Z7829 u64 64),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4330,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1287 93),Z5433,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2116 109),Z6534,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2965,Z7513,Z2965,Z2965⟩⟩,⟨⟨Z277,Z4563,Z277,Z277⟩,⟨(R u93 Z1490 93),(R (R Z5560 u103 103) u107 107),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z6825 u24 24) u88 88),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨(R Z3314 u127 127),(R (R (R Z7663 u24 24) u88 88) u104 104),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R Z510 u78 78),Z4800,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1749,Z5734,Z1749,Z1749⟩,⟨(R u113 Z2512 113),Z6995,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3645,Z7754,Z3645,Z3645⟩⟩,⟨⟨(R u20 Z894 20),(R Z5216 u107 107),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u109 Z1905 109),Z6114,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2750,(R Z7249 u104 104),Z2750,Z2750⟩,Z3882⟩⟩,⟨⟨⟨Z87,Z4386,Z87,Z87⟩,⟨Z1342,Z5464,Z1342,Z1342⟩,⟨Z2161,Z6580,Z2161,Z2161⟩,⟨(R u63 Z3016 63),Z7546,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z320,Z4602,Z320,Z320⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5604,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2329,(R Z6848 u104 104),Z2329,Z2329⟩,⟨Z3385,(R (R Z7679 u24 24) u88 88),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z594 76),Z4822,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1787,(R Z5777 u107 107),Z1787,Z1787⟩,⟨(R u49 Z2532 49),Z7028,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3707,(R Z7781 u64 64),Z3707,Z3707⟩⟩,⟨⟨(R u20 Z998 20),(R Z5239 u103 103),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1969,(R (R Z6246 u24 24) u88 88),Z1969,Z1969⟩,⟨Z2782,(R (R Z7308 u24 24) u88 88),Z2782,Z2782⟩,Z4012⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4451,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u91 Z1394 91),(R Z5488 u107 107),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2198,Z6656,Z2198,Z2198⟩,⟨(R (R u60 Z3078 60) u64 64),Z7582,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z353,(R Z4643 u103 103),Z353,Z353⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5628 u103 103),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 Z2363 109),Z6869,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3469,(R Z7708 u104 104),Z3469,Z3469⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4854,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1826,Z5812,Z1826,Z1826⟩,⟨(R u49 Z2591 49),(R (R (R Z7110 u24 24) u88 88) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3741,(R Z7804 u104 104),Z3741,Z3741⟩⟩,⟨⟨Z1114,Z5270,Z1114,Z1114⟩,⟨Z2001,Z6424,Z2001,Z2001⟩,⟨(R (R Z2838 u103 103) u127 127),Z7347,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩,Z4198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4234,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1186,(R Z5298 u107 107),Z1186,Z1186⟩,⟨Z2048,(R (R Z6484 u24 24) u88 88),Z2048,Z2048⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z7501 u24 24) u88 88),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z232 65),Z4534,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u76 Z1451 76),Z5538,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u60 Z2259 60),Z6807,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7649 u24 24) u88 88),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z447 65),Z4716,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5718,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2484 u80 80),(R (R Z6973 u24 24) u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3614,Z7738,Z3614,Z3614⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),(R Z4889 u107 107),(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨Z1859,Z6004,Z1859,Z1859⟩,⟨(R Z2677 u84 84),Z7211,(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3864,(R Z7839 u64 64),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4336,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1309,(R Z5437 u107 107),Z1309,Z1309⟩,⟨Z2138,Z6542,Z2138,Z2138⟩,⟨Z2982,Z7518,Z2982,Z2982⟩⟩,⟨⟨Z289,Z4571,Z289,Z289⟩,⟨(R u93 Z1494 93),Z5568,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2316 109),(R Z6831 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3320,(R (R Z7667 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R (R Z533 u12 12) u27 27),Z4806,(R (R Z533 u12 12) u27 27),(R (R Z533 u12 12) u27 27)⟩,⟨Z1755,(R Z5741 u107 107),Z1755,Z1755⟩,⟨(R u113 Z2516 113),Z7004,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3672,(R Z7758 u64 64),Z3672,Z3672⟩⟩,⟨⟨(R Z931 u84 84),Z5222,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1925,Z6134,Z1925,Z1925⟩,⟨Z2764,Z7259,Z2764,Z2764⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4403,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1348,Z5469,Z1348,Z1348⟩,⟨Z2176,(R Z6604 u104 104),Z2176,Z2176⟩,⟨(R u60 Z3056 60),Z7562,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z328,Z4608,Z328,Z328⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5612,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6853,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3422,(R (R Z7683 u24 24) u88 88),Z3422,Z3422⟩⟩,⟨⟨(R u76 Z601 76),Z4829,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R (R Z1813 u103 103) u107 107),(R (R Z5790 u103 103) u107 107),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u113 Z2552 113),Z7046,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3715,Z7785,Z3715,Z3715⟩⟩,⟨⟨(R u20 Z1005 20),Z5243,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1973 u104 104),Z6270,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2786,Z7313,Z2786,Z2786⟩,Z4024⟩⟩,⟨⟨⟨Z141,Z4513,Z141,Z141⟩,⟨(R u91 Z1404 91),(R Z5494 u107 107),(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨Z2209,Z6680,Z2209,Z2209⟩,⟨Z3158,Z7598,Z3158,Z3158⟩⟩,⟨⟨Z360,Z4656,Z360,Z360⟩,⟨(R u93 Z1582 93),Z5634,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6875,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3528,Z7713,Z3528,Z3528⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4860 u103 103),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1830,(R (R Z5824 u103 103) u107 107),Z1830,Z1830⟩,⟨(R u113 Z2605 113),(R Z7137 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3760,(R Z7809 u104 104),Z3760,Z3760⟩⟩,⟨⟨Z1120,Z5275,Z1120,Z1120⟩,⟨Z2032,(R (R Z6452 u24 24) u88 88),Z2032,Z2032⟩,⟨Z2843,Z7367,Z2843,Z2843⟩,Z4204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4240,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1196 u88 88),Z5305,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2052,(R (R (R Z6492 u24 24) u64 64) u88 88),Z2052,Z2052⟩,⟨(R u113 Z2933 113),(R (R Z7505 u24 24) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u14 Z255 14),Z4539,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u29 Z1477 29),Z5546,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u76 Z2283 76),(R Z6817 u64 64),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7654 u24 24) u88 88),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u14 Z476 14),Z4773,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5723,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2490 49),(R (R Z6977 u24 24) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3632,(R Z7742 u104 104),Z3632,Z3632⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4896,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1866 u104 104),Z6020,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u49 Z2682 49),(R (R (R Z7230 u24 24) u88 88) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3874,Z7849,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4352,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1321,Z5454,Z1321,Z1321⟩,⟨Z2151,Z6556,Z2151,Z2151⟩,⟨Z2992,Z7522,Z2992,Z2992⟩⟩,⟨⟨Z296,Z4584,Z296,Z296⟩,⟨(R u93 Z1498 93),Z5577,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2320 109),Z6839,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3335,(R (R Z7671 u24 24) u88 88),Z3335,Z3335⟩⟩,⟨⟨(R u76 Z539 76),Z4811,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1761,(R Z5753 u103 103),Z1761,Z1761⟩,⟨(R u113 Z2520 113),(R Z7013 u104 104),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3680,(R Z7772 u104 104),Z3680,Z3680⟩⟩,⟨⟨Z936,Z5228,Z936,Z936⟩,⟨Z1943,Z6154,Z1943,Z1943⟩,⟨Z2773,(R Z7267 u104 104),Z2773,Z2773⟩,Z3990⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4416,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1355,(R Z5475 u107 107),Z1355,Z1355⟩,⟨Z2183,(R Z6614 u104 104),Z2183,Z2183⟩,⟨(R u60 Z3066 60),(R (R (R Z7570 u24 24) u88 88) u104 104),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z334,(R Z4624 u103 103),Z334,Z334⟩,⟨(R u93 Z1531 93),Z5618,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2337 45),(R Z6857 u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3452,Z7688,Z3452,Z3452⟩⟩,⟨⟨(R u76 Z611 76),Z4833,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1818,(R Z5796 u107 107),Z1818,Z1818⟩,⟨(R u113 Z2556 113),Z7085,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3722,(R Z7796 u64 64),Z3722,Z3722⟩⟩,⟨⟨Z1042,(R Z5260 u103 103),Z1042,Z1042⟩,⟨Z1978,Z6368,Z1978,Z1978⟩,⟨(R u63 Z2801 63),Z7317,(R u63 Z2801 63),(R u63 Z2801 63)⟩,Z4031⟩⟩,⟨⟨⟨Z174,Z4518,Z174,Z174⟩,⟨(R u91 Z1409 91),Z5501,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨Z2214,Z6725,Z2214,Z2214⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R (R Z7635 u24 24) u88 88) u104 104),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u16 Z368 16),Z4668,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1606,(R Z5641 u107 107),Z1606,Z1606⟩,⟨(R u45 Z2395 45),Z6910,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3540,Z7720,Z3540,Z3540⟩⟩,⟨⟨Z767,(R Z4868 u103 103),Z767,Z767⟩,⟨Z1834,(R Z5841 u107 107),Z1834,Z1834⟩,⟨(R u113 Z2615 113),(R Z7145 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3767,(R Z7815 u104 104),Z3767,Z3767⟩⟩,⟨⟨(R Z1142 u88 88),Z5280,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2036,(R (R Z6460 u24 24) u88 88),Z2036,Z2036⟩,⟨(R (R Z2862 u24 24) u64 64),Z7377,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩,Z4215⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4248,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1200,Z5424,Z1200,Z1200⟩,⟨Z2083,Z6516,Z2083,Z2083⟩,⟨Z2956,(R (R Z7509 u24 24) u88 88),Z2956,Z2956⟩⟩,⟨⟨Z263,Z4555,Z263,Z263⟩,⟨(R u93 Z1486 93),Z5554,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2298 45),(R (R (R Z6821 u24 24) u88 88) u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3310,(R (R (R Z7659 u24 24) u64 64) u88 88),Z3310,Z3310⟩⟩,⟨⟨(R u76 Z489 76),(R Z4778 u107 107),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1733,(R Z5728 u103 103),Z1733,Z1733⟩,⟨(R u113 Z2508 113),Z6986,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3639,(R (R Z7747 u64 64) u104 104),Z3639,Z3639⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5212,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1870 u104 104),Z6064,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2734,Z7239,Z2734,Z2734⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4378,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1328,(R Z5458 u107 107),Z1328,Z1328⟩,⟨Z2157,(R Z6572 u104 104),Z2157,Z2157⟩,⟨(R Z2996 u124 124),Z7533,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z300,Z4595,Z300,Z300⟩,⟨(R u29 Z1502 29),(R Z5600 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2324 109),Z6843,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3352,(R (R Z7675 u24 24) u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u91 (R u76 Z546 76) 91),Z4817,(R u91 (R u76 Z546 76) 91),(R u91 (R u76 Z546 76) 91)⟩,⟨Z1770,(R (R Z5762 u103 103) u107 107),Z1770,Z1770⟩,⟨(R u49 Z2525 49),Z7017,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3689,Z7776,Z3689,Z3689⟩⟩,⟨⟨(R u20 Z991 20),Z5233,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1949,(R (R Z6188 u24 24) u88 88),Z1949,Z1949⟩,⟨Z2777,Z7272,Z2777,Z2777⟩,Z4005⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4434,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1359,(R (R Z5482 u103 103) u107 107),Z1359,Z1359⟩,⟨Z2187,Z6632,Z2187,Z2187⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7575 u24 24) u88 88),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4632 u103 103),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1553,Z5623,Z1553,Z1553⟩,⟨(R u109 Z2357 109),(R (R Z6862 u64 64) u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3458,(R Z7697 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u76 Z615 76),Z4850,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1822,(R Z5803 u107 107),Z1822,Z1822⟩,⟨(R u49 Z2578 49),Z7091,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3735,(R Z7800 u104 104),Z3735,Z3735⟩⟩,⟨⟨(R u93 Z1077 93),Z5264,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1989,Z6414,Z1989,Z1989⟩,⟨Z2820,(R (R Z7334 u24 24) u88 88),Z2820,Z2820⟩,Z4043⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4523 u103 103),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1413,Z5516,Z1413,Z1413⟩,⟨Z2244,(R (R Z6794 u24 24) u88 88),Z2244,Z2244⟩,⟨Z3198,(R (R Z7639 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4687 u107 107),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1645,Z5708,Z1645,Z1645⟩,⟨(R u109 Z2412 109),(R (R Z6947 u24 24) u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3566,Z7727,Z3566,Z3566⟩⟩,⟨⟨(R Z774 u80 80),Z4874,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1838,(R Z5855 u107 107),Z1838,Z1838⟩,⟨(R u60 Z2645 60),Z7174,(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3827,Z7820,Z3827,Z3827⟩⟩,⟨⟨(R Z1147 u88 88),(R (R Z5286 u103 103) u107 107),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2040,(R (R Z6468 u24 24) u88 88),Z2040,Z2040⟩,⟨Z2867,Z7491,Z2867,Z2867⟩,(R Z4223 u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30745 ok30745)
