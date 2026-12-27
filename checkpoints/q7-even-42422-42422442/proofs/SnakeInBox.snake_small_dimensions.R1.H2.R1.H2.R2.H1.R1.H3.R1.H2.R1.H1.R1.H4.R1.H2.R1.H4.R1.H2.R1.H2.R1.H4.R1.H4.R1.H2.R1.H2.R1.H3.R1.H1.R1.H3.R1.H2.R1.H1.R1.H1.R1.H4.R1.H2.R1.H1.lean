import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s33515 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3440943) (lf 1704120) (lf 286725)) (node (lf 1053937981793255562) (lf 17046986878) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 15772246155) (lf 9372026949020989390894) (lf 15772246155) (lf 15772246155)) (node (lf 16040943819) (lf 1130538760896692312) (lf 16040943819) (lf 16040943819))) (node (node (lf 4899086345) (lf 3309923) (lf 4899086345) (lf 4899086345)) (node (lf 134702859493557) (lf 918834384642424848) (lf 134702859493557) (lf 134702859493557)) (node (lf 135804250415255) (lf 9371954895824997842998) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507192074449) (lf 8707745983091911983112) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 85771907383428) (lf 131954482479120) (lf 85771907383428) (lf 85771907383428)) (node (lf 1564861) (lf 7527091322972686172188) (lf 1564861) (lf 1564861)) (node (lf 16980386013) (lf 136353804124246) (lf 16980386013) (lf 16980386013)) (node (lf 140204310421719) (lf 1044936278015803404) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 88255274414891845003001860) (lf 1135014320561684532) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11953832472922519257092) (lf 7896107275837910876200) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15638241445) (lf 1130537656418992142) (lf 15638241445) (lf 15638241445)) (node (lf 140204310388927) (lf 8707836061681529323540) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 1044949475913433156) (lf 7158066364012550996100)) (node (lf 11142328850567594819598) (lf 1135030262339436640) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130306155323533) (lf 8265060178308352278580) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389501005) (lf 5534653800828964536328) (lf 8389501005) (lf 8389501005))) (node (node (lf 13624500363) (lf 3178869) (lf 13624500363) (lf 13624500363)) (node (lf 65424633258007) (lf 13690830864) (lf 65424633258007) (lf 65424633258007)) (node (lf 66526426882121) (lf 8265105220901695832128) (lf 66526426882121) (lf 66526426882121)) (node (lf 16309182643) (lf 8707836055084459556872) (lf 16309182643) (lf 16309182643))) (node (node (lf 963870385950048390) (lf 918820090991370268) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 499765) (lf 7896107269240841109532) (lf 499765) (lf 499765)) (node (lf 1827031) (lf 9371954913417183887446) (lf 1827031) (lf 1827031)) (node (lf 66528440295513) (lf 1098992667683880972) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 88859811120685952352403462) (lf 12885426211) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127008023044231) (lf 9298122875837170237480) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986798663) (lf 1130531059885998102) (lf 7986798663) (lf 7986798663)) (node (lf 3514795) (lf 972891878788366358) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221601413) (lf 3211591) (lf 135253218738246) (lf 13221601413)) (node (lf 12886327464) (lf 864776894657298448) (lf 12886327464) (lf 12886327464)) (node (lf 123709085556937) (lf 9371954894725486215220) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856929839) (lf 8559955857719852957704) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 112160656171140) (lf 3416479) (lf 112160656171140) (lf 112160656171140)) (node (lf 135802505322663) (lf 1135043453861691408) (lf 135802505322663) (lf 135802505322663)) (node (lf 136354476007624) (lf 117661166649416) (lf 136354476007624) (lf 136354476007624)) (node (lf 139104933028069) (lf 6051198665889813790732) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10478164998020038606860) (lf 1135014318951071772) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4228309039) (lf 8855401011470265925660) (lf 4228309039) (lf 4228309039)) (node (lf 942181) (lf 1130480481410842632) (lf 942181) (lf 942181)) (node (lf 1121531563521933496) (lf 1098979473678565390) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1384489) (lf 963880277192015939) (lf 1384489) (lf 1384489)) (node (lf 57730333745161) (lf 8264961095818015064110) (lf 57730333745161) (lf 57730333745161)) (node (lf 66528037642281) (lf 16845684774) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391763) (lf 13959987236) (lf 3391763) (lf 3391763)))) (node (node (node (lf 9597689991) (lf 3490135) (lf 134154915053656) (lf 9597689991)) (node (lf 8929043885775664726162) (lf 864786790262095888) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426915254295) (lf 9371846809433940754486) (lf 65426915254295) (lf 65426915254295)) (node (lf 140203773452463) (lf 7969741112153366380552) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1543675923) (lf 92369915805712) (lf 1543675923) (lf 1543675923)) (node (lf 136901614280873) (lf 7527055294175667142684) (lf 136901614280873) (lf 136901614280873)) (node (lf 2056413) (lf 131955086458956) (lf 2056413) (lf 2056413)) (node (lf 66528440148023) (lf 7305586270103599759372) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1843357) (lf 810743601377476654) (lf 1843357) (lf 1843357)) (node (lf 175926223028284) (lf 98967321215016) (lf 175926223028284) (lf 175926223028284)) (node (lf 1597603) (lf 16845438984) (lf 1597603) (lf 1597603)) (node (lf 14020088513050138345532) (lf 114361558532116) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 11342749833) (lf 1117004868713644108) (lf 11342749833) (lf 11342749833)) (node (lf 119310502109321) (lf 9371864819434403758126) (lf 119310502109321) (lf 119310502109321)) (node (lf 128108474212521) (lf 1130537660042870852) (lf 128108474212521) (lf 128108474212521)) (node (lf 3309861) (lf 127554489745446) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204357) (lf 3277107) (lf 1108004267937939544) (lf 1204357)) (node (lf 7315169293) (lf 1008923977362178134) (lf 7315169293) (lf 7315169293)) (node (lf 12249052438445024641036) (lf 7527091336166825705524) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1941613) (lf 1130534363923857512) (lf 1941613) (lf 1941613))) (node (node (lf 110512261111941) (lf 3309929) (lf 110512261111941) (lf 110512261111941)) (node (lf 103915996881045) (lf 1135007169977434128) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804653068487) (lf 112163071557696) (lf 135804653068487) (lf 135804653068487)) (node (lf 16175177961) (lf 7969885227341442498568) (lf 16175177961) (lf 16175177961))) (node (node (lf 1237015) (lf 139646432993296) (lf 1237015) (lf 1237015)) (node (lf 1564851) (lf 9150404801462079504412) (lf 1564851) (lf 1564851)) (node (lf 16980353181) (lf 136354475212896) (lf 16980353181) (lf 16980353181)) (node (lf 140204310323383) (lf 7305793435686459179020) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 810740302977712260) (lf 918834390481076278) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 112713432342661) (lf 9371846801737359360040) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547845) (lf 101165002874900) (lf 16443547845) (lf 16443547845)) (node (lf 1148555359906676926) (lf 134150351650836) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 4630585349) (lf 3375425) (lf 8707836088069808390212) (lf 4630585349)) (node (lf 12819226791) (lf 1117024657037197347) (lf 12819226791) (lf 12819226791)) (node (lf 8707854109071898132676) (lf 123157382692916) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127639757) (lf 7969624018563054534664) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1140957189) (lf 3211639) (lf 1140957189) (lf 1140957189)) (node (lf 11437512784544503578646) (lf 1135019264605519888) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510288969) (lf 8855446067257749012544) (lf 6510288969) (lf 6510288969)) (node (lf 66528306159669) (lf 8707908112678497615880) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 5972860937) (lf 13087506460) (lf 5972860937) (lf 5972860937)) (node (lf 1024061) (lf 8265060165114212745244) (lf 1024061) (lf 1024061)) (node (lf 1585320401457348696) (lf 9372062999808240975958) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1693419988130267224) (lf 8707836057283482812428) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 100616656707719) (lf 963875879145463872) (lf 100616656707719) (lf 100616656707719)) (node (lf 8486466154191170060422) (lf 9298167911833444024360) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577798375) (lf 1130538756467507222) (lf 16577798375) (lf 16577798375)) (node (lf 3211529) (lf 118757322850326) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7231862348606289805445) (lf 3375433) (lf 1062977069367787624) (lf 7231862348606289805445)) (node (lf 16107700392) (lf 1008892084880637968) (lf 16107700392) (lf 16107700392)) (node (lf 123159329734856) (lf 9372080995515052818484) (lf 123159329734856) (lf 123159329734856)) (node (lf 7584210991) (lf 7231799291609604079624) (lf 7584210991) (lf 7584210991))) (node (node (lf 1140973575) (lf 3539325) (lf 1140973575) (lf 1140973575)) (node (lf 9076653869361651925142) (lf 6715371533333206204444) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1007709) (lf 138551887888456) (lf 1007709) (lf 1007709)) (node (lf 1135043461982863588) (lf 7305577262904345001996) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12684861581) (lf 810740302842593320) (lf 12684861581) (lf 12684861581)) (node (lf 12953575599) (lf 8855446047466539712540) (lf 12953575599) (lf 12953575599)) (node (lf 1990885) (lf 1130493675550572552) (lf 1990885) (lf 1990885)) (node (lf 1121530463204868280) (lf 1107999867072856078) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 57727112224777) (lf 1135017070347386952) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147973) (lf 105564793733166) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751456828358694338600) (lf 138004280049768) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3424537) (lf 135250937036836) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10134610055) (lf 3490139) (lf 135255500439656) (lf 10134610055)) (node (lf 11363464594523139899412) (lf 1008901980485435408) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 103366625961301253300994070) (lf 9371864823832450269238) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1144046262788374702) (lf 882806691161735176) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 14161191059) (lf 105564055535632) (lf 14161191059) (lf 14161191059)) (node (lf 1116994424628740264) (lf 8855220867485170778140) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1728715) (lf 9298122895628379537484) (lf 1728715) (lf 1728715)) (node (lf 69826975162423) (lf 9076473701182937939980) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 303139) (lf 1008901984982138926) (lf 303139) (lf 303139)) (node (lf 1581247) (lf 7379517376979811090472) (lf 1581247) (lf 1581247)) (node (lf 7852597349) (lf 101164465217548) (lf 7852597349) (lf 7852597349)) (node (lf 1139548161054703836) (lf 12349243412) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12416524425) (lf 14362001475) (lf 12416524425) (lf 12416524425)) (node (lf 128107132035209) (lf 136351119769646) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835670185) (lf 16845930564) (lf 136904835670185) (lf 136904835670185)) (node (lf 3227943) (lf 972885284000301124) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204359) (lf 3506485) (lf 15973417070) (lf 1204359)) (node (lf 1351139265865924620) (lf 1117010368419266646) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 114912724082885) (lf 8265006135112823734324) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742797) (lf 16846258284) (lf 7315742797) (lf 7315742797))) (node (node (lf 109962438189190) (lf 3162479) (lf 109962438189190) (lf 109962438189190)) (node (lf 9002857885867424759972) (lf 1080969471201902608) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061571222) (lf 9298077853035035983936) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986913395) (lf 972891877848842248) (lf 7986913395) (lf 7986913395))) (node (node (lf 5838659591) (lf 878294296783290396) (lf 5838659591) (lf 5838659591)) (node (lf 2056371) (lf 105563585773596) (lf 2056371) (lf 2056371)) (node (lf 8523620447) (lf 138554572243056) (lf 8523620447) (lf 8523620447)) (node (lf 9372063017957968363702) (lf 936857583540027404) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1026919682161262724) (lf 963870381587324982) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1026930679425286276) (lf 117659019165736) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892455) (lf 1130531059751780372) (lf 1892455) (lf 1892455)) (node (lf 3219847) (lf 91269531746326) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 3506497) (lf 129755526299716) (lf 4630683653)) (node (lf 96218744414351) (lf 1144046259834699888) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854107422429315212) (lf 139650057355316) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127590605) (lf 828740405888663560) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5167620109) (lf 3375481) (lf 5167620109) (lf 5167620109)) (node (lf 101717107957911) (lf 16107044880) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709622509769) (lf 9298239982621621616704) (lf 123709622509769) (lf 123709622509769)) (node (lf 68727329300533) (lf 129751499767816) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 153937533648904) (lf 1008895937198424092) (lf 153937533648904) (lf 153937533648904)) (node (lf 12685058205) (lf 9371864809538799108124) (lf 12685058205) (lf 12685058205)) (node (lf 193520556802136) (lf 9372026976508780085344) (lf 193520556802136) (lf 193520556802136)) (node (lf 136905775456473) (lf 127552744914956) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 127005875364007) (lf 1080969474624847936) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259987013) (lf 7379508373079091216430) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 138001058676774) (lf 16040911047) (lf 16040911047)) (node (lf 3244301) (lf 130851950936086) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617319431) (lf 3457357) (lf 16376266868) (lf 2617319431)) (node (lf 7717953587) (lf 1144000075715018768) (lf 7717953587) (lf 7717953587)) (node (lf 7718232147) (lf 8855301946572114755638) (lf 7718232147) (lf 7718232147)) (node (lf 8523735087) (lf 8707538817509052563464) (lf 8523735087) (lf 8523735087))) (node (node (lf 11745222791) (lf 3441023) (lf 11745222791) (lf 11745222791)) (node (lf 106115288719541) (lf 7895963154052764991516) (lf 106115288719541) (lf 106115288719541)) (node (lf 778267) (lf 9371909869724328706120) (lf 778267) (lf 778267)) (node (lf 1135041812513980596) (lf 8707529812508821061644) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1237135) (lf 918841537642201128) (lf 1237135) (lf 1237135)) (node (lf 1564855) (lf 9150666010240467468316) (lf 1564855) (lf 1564855)) (node (lf 1990887) (lf 1130512367248523272) (lf 1990887) (lf 1990887)) (node (lf 1007723) (lf 130851414065166) (lf 1007723) (lf 1007723))) (node (node (lf 101716168335525) (lf 13690830915) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912455614601) (lf 9371810776238875213870) (lf 114912455614601) (lf 114912455614601)) (node (lf 132506789404873) (lf 138005085356148) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375389) (lf 108862791794726) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355901063) (lf 3440993) (lf 13355901063) (lf 13355901063)) (node (lf 101716973740197) (lf 864790088797028368) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038389123694614) (lf 138550679928886) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 62129856946281) (lf 1044936277747367944) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1220629) (lf 112163272884240) (lf 1220629) (lf 1220629)) (node (lf 499763) (lf 6715425576528734748700) (lf 499763) (lf 499763)) (node (lf 1810525) (lf 9298167931624653324364) (lf 1810525) (lf 1810525)) (node (lf 136905775538391) (lf 828753600296828940) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1351843) (lf 1135002774548742190) (lf 1351843) (lf 1351843)) (node (lf 581699) (lf 7527136365566029725736) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 138002669076492) (lf 7315693637) (lf 7315693637)) (node (lf 9335178535360133824700) (lf 8560172037099036901396) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8560118005452542083208) (lf 16107044899) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8560226109437932765320) (lf 8855401021365870575662) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9150634525732254580904) (lf 16845946950) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3457321) (lf 972886383511928902) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1335435) (lf 3473719) (lf 7969885260326791331908) (lf 1335435)) (node (lf 61026049777679) (lf 1080987068958376032) (lf 61026049777679) (lf 61026049777679)) (node (lf 112713566560397) (lf 7896107282434980642868) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194637) (lf 1130538762775740532) (lf 7584194637) (lf 7584194637))) (node (node (lf 11476770955) (lf 3457393) (lf 11476770955) (lf 11476770955)) (node (lf 9002857885867424645268) (lf 918844280247222288) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1777753) (lf 131954281152576) (lf 1777753) (lf 1777753)) (node (lf 16443662547) (lf 1098992667415445512) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429642899) (lf 878307490923020316) (lf 14429642899) (lf 14429642899)) (node (lf 4362575925) (lf 9298023790048298139676) (lf 4362575925) (lf 4362575925)) (node (lf 15101321431) (lf 139654889193596) (lf 15101321431) (lf 15101321431)) (node (lf 9372058511608756486326) (lf 108861046964236) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 56628540203047) (lf 1135014320695902262) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821732469624815622) (lf 138549740404776) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274535) (lf 1130494776001740822) (lf 7047274535) (lf 7047274535)) (node (lf 3350935) (lf 1044936278686892054) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074084997) (lf 3195205) (lf 8560262136579375169606) (lf 11074084997)) (node (lf 12953444521) (lf 756690501989793808) (lf 12953444521) (lf 12953444521)) (node (lf 1504262754990112838) (lf 9298122882434240004148) (lf 1504262754990112838) (lf 1504262754990112838)) (node (lf 1135039063399416012) (lf 828743704423596040) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 85771370446980) (lf 3187075) (lf 85771370446980) (lf 85771370446980)) (node (lf 135802102669479) (lf 1135030259721961488) (lf 135802102669479) (lf 135802102669479)) (node (lf 123159866687688) (lf 112163608428616) (lf 123159866687688) (lf 123159866687688)) (node (lf 13724936103172250566708) (lf 5460875833932270125068) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 221195) (lf 1080949679992627228) (lf 221195) (lf 221195)) (node (lf 1564735) (lf 136349911810076) (lf 1564735) (lf 1564735)) (node (lf 15101305041) (lf 9298276037806919712880) (lf 15101305041) (lf 15101305041)) (node (lf 136905641238713) (lf 936839991487938574) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8486322024707362447522) (lf 1144021520621748288) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57729259986953) (lf 9371756733043346669614) (lf 57729259986953) (lf 57729259986953)) (node (lf 15503777959) (lf 1130531060959739942) (lf 15503777959) (lf 15503777959)) (node (lf 3408145) (lf 8707610890496253411364) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4764852231) (lf 3457359) (lf 8781713147352444665944) (lf 4764852231)) (node (lf 12148170899) (lf 1134999473395925008) (lf 12148170899) (lf 12148170899)) (node (lf 1089988771729391762) (lf 7896107283534492270646) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 140203907735783) (lf 7969732104954111623176) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1224988445433233416) (lf 131954482479139) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 136902151184567) (lf 9371702679952213475356) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584825608356753915930) (lf 9372026963314640552008) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 66528440377431) (lf 6051207673089068548108) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 1826959) (lf 1080971124227833896) (lf 1826959) (lf 1826959)) (node (lf 2089151) (lf 9372062967922403770396) (lf 2089151) (lf 2089151)) (node (lf 1925315) (lf 1130533257969762312) (lf 1925315) (lf 1925315)) (node (lf 2056427) (lf 828752501322055700) (lf 2056427) (lf 2056427))) (node (node (lf 15637749927) (lf 1008918479804039244) (lf 15637749927) (lf 15637749927)) (node (lf 119311039013061) (lf 8855337970971087274030) (lf 119311039013061) (lf 119311039013061)) (node (lf 132506789388489) (lf 1130522266879852612) (lf 132506789388489) (lf 132506789388489)) (node (lf 3490077) (lf 8560262118987189125158) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4899020807) (lf 3539297) (lf 4899020807) (lf 4899020807)) (node (lf 134702322573477) (lf 1116991671687872528) (lf 134702322573477) (lf 134702322573477)) (node (lf 122610110881991) (lf 9150548930943806783542) (lf 122610110881991) (lf 122610110881991)) (node (lf 202317723697256) (lf 7305793433487435923464) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 3556941829) (lf 1597456) (lf 3556941829) (lf 3556941829)) (node (lf 516139) (lf 8264952078723155656732) (lf 516139) (lf 516139)) (node (lf 8389369933) (lf 9298276018015710412876) (lf 8389369933) (lf 8389369933)) (node (lf 140204444672183) (lf 91268860657676) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1351717) (lf 12080144436) (lf 1351717) (lf 1351717)) (node (lf 1630403) (lf 8855301938875533361192) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 16845471756) (lf 6778560549) (lf 6778560549)) (node (lf 14093884496544902398014) (lf 972891878654148628) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 7181033515) (lf 16644595832) (lf 7181033515) (lf 7181033515)) (node (lf 1663051) (lf 9150593962542034059310) (lf 1663051) (lf 1663051)) (node (lf 109412288176133265261412394) (lf 1130531064315183192) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3506477) (lf 127557308973160) (lf 3506477) (lf 3506477)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457327) (lf 1044953873154637912) (lf 77978150488493595035746308)) (node (lf 2885984269) (lf 17046683715) (lf 2885984269) (lf 2885984269)) (node (lf 1053954476615417994) (lf 9298276001523035996206) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040943787) (lf 14496522328) (lf 16040943787) (lf 16040943787))) (node (node (lf 4899282953) (lf 3342691) (lf 4899282953) (lf 4899282953)) (node (lf 101716973625493) (lf 12214255632) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116164807) (lf 9298239977124063477814) (lf 135804116164807) (lf 135804116164807)) (node (lf 16175194345) (lf 8781532959386884407304) (lf 16175194345) (lf 16175194345))) (node (node (lf 98966516703378) (lf 136347495456784) (lf 98966516703378) (lf 98966516703378)) (node (lf 1548467) (lf 100066027552796) (lf 1548467) (lf 1548467)) (node (lf 15101304989) (lf 138552827412566) (lf 15101304989) (lf 15101304989)) (node (lf 140204310421687) (lf 1062950676525318156) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 99517145063557) (lf 1144013272338382900) (lf 99517145063557) (lf 99517145063557)) (node (lf 97926681079912863791333380) (lf 8265042157312772997160) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 16845488142) (lf 16443613413) (lf 16443613413)) (node (lf 1148555360443678942) (lf 118757188632596) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1089541) (lf 3473723) (lf 1062963874422947908) (lf 1089541)) (node (lf 11745452199) (lf 1135030259721961539) (lf 11745452199) (lf 11745452199)) (node (lf 130306960629957) (lf 9150503893848021368884) (lf 130306960629957) (lf 130306960629957)) (node (lf 110016824881924623630630988) (lf 828739306377019400) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 909820592747806859) (lf 3195253) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 65424633159703) (lf 1008918473160097808) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401673) (lf 8855401031261475225664) (lf 5973401673) (lf 5973401673)) (node (lf 9224480056519836713138) (lf 9002983960264349253640) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1543675913) (lf 918841536836894748) (lf 1543675913) (lf 1543675913)) (node (lf 4094074909) (lf 9371846795140289593372) (lf 4094074909) (lf 4094074909)) (node (lf 2089183) (lf 9150666042126304673878) (lf 2089183) (lf 2089183)) (node (lf 66528306077785) (lf 1107999866938638348) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 100617059377319) (lf 12886237248) (lf 100617059377319) (lf 100617059377319)) (node (lf 1035945575462789314) (lf 9371909852132142661672) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986798631) (lf 1130533258909286422) (lf 7986798631) (lf 7986798631)) (node (lf 3547567) (lf 1044949472826425366) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074183301) (lf 3260743) (lf 1044953874765250648) (lf 11074183301)) (node (lf 16107552936) (lf 900805692213133328) (lf 16107552936) (lf 16107552936)) (node (lf 132505178579145) (lf 9298239976024551850036) (lf 132505178579145) (lf 132505178579145)) (node (lf 69826572574823) (lf 8707529810309797806088) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1171471) (lf 3441021) (lf 1171471) (lf 1171471)) (node (lf 135801968320663) (lf 1144050653250650128) (lf 135801968320663) (lf 135801968320663)) (node (lf 778333) (lf 123158724870216) (lf 778333) (lf 778333)) (node (lf 139104933028021) (lf 6124985642184786214924) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10537312397) (lf 1144003926019784732) (lf 10537312397) (lf 10537312397)) (node (lf 8523341879) (lf 9150548916650155622428) (lf 8523341879) (lf 8523341879)) (node (lf 106994141370981130044981282) (lf 1130481580922486792) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1121531563521802424) (lf 12349194254) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 22542605918217) (lf 1080973869248479267) (lf 22542605918217) (lf 22542605918217)) (node (lf 12101460469257547055112) (lf 9297978763947629002798) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 108807751488355205487820872) (lf 138001864130628) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3277079) (lf 118758262374436) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10134560903) (lf 3211609) (lf 135254426697816) (lf 10134560903)) (node (lf 1482805) (lf 900815587817930768) (lf 1482805) (lf 1482805)) (node (lf 65426781003847) (lf 112162400469046) (lf 65426781003847) (lf 65426781003847)) (node (lf 1144046262788374758) (lf 8560036922513145774088) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 82814444134824463330082835) (lf 98966985670672) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 136902151184553) (lf 95667980976156) (lf 136902151184553) (lf 136902151184553)) (node (lf 1827027) (lf 136353133035596) (lf 1827027) (lf 1827027)) (node (lf 69826975260759) (lf 936831195260567564) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1843393) (lf 864786796906020910) (lf 1843393) (lf 1843393)) (node (lf 175926223028284) (lf 8264952085320225423400) (lf 175926223028284) (lf 175926223028284)) (node (lf 8929278100447367282850) (lf 666609712476880908) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 114852565098911132447113276) (lf 1044936278552674324) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 15637749925) (lf 1135019269370642508) (lf 15637749925) (lf 15637749925)) (node (lf 128106595131529) (lf 117659421818926) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803273) (lf 1130538759554515012) (lf 136905372803273) (lf 136905372803273)) (node (lf 3326245) (lf 135251071254566) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335429) (lf 3375413) (lf 14497022040) (lf 1335429)) (node (lf 1351112876378849292) (lf 1080981565829988387) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 12249124496039062568972) (lf 8264961099116549947444) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 68727060930667) (lf 16846225512) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 92368171745412) (lf 3342697) (lf 92368171745412) (lf 92368171745412)) (node (lf 134702859460773) (lf 1144014369366392848) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804116066455) (lf 7896125303430559924288) (lf 135804116066455) (lf 135804116066455)) (node (lf 16175177937) (lf 8560181037701221892104) (lf 16175177937) (lf 16175177937))) (node (node (lf 3691175955) (lf 139651063988240) (lf 3691175955) (lf 3691175955)) (node (lf 1564843) (lf 9297978754052024352796) (lf 1564843) (lf 1564843)) (node (lf 1826911) (lf 138553498501216) (lf 1826911) (lf 1826911)) (node (lf 140204310192311) (lf 7969876222341210996748) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1026919682362613922) (lf 12214362166) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1026932878649893058) (lf 112161460944936) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16443547813) (lf 1130511268542185492) (lf 16443547813) (lf 16443547813)) (node (lf 9408965512754617893054) (lf 135249863294996) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2483134469) (lf 3408193) (lf 118760409858116) (lf 2483134469)) (node (lf 11745419407) (lf 1117024662070427760) (lf 11745419407) (lf 11745419407)) (node (lf 8117504253868195217548) (lf 131953475846196) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104396091621) (lf 8559919828922833928200) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1946296333) (lf 3252619) (lf 1946296333) (lf 1946296333)) (node (lf 11437512780695877238806) (lf 1144026463994478608) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8120967257) (lf 9150593972437638709312) (lf 8120967257) (lf 8120967257)) (node (lf 68727329415221) (lf 8781695088973470040072) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 153933104447496) (lf 963856087936163868) (lf 153933104447496) (lf 153933104447496)) (node (lf 8389107741) (lf 8855355975473992138780) (lf 8389107741) (lf 8389107741)) (node (lf 1585320401457348696) (lf 9372081014206750490710) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 136905775554793) (lf 9076770938758344933388) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 127005875314855) (lf 963877535526600768) (lf 127005875314855) (lf 127005875314855)) (node (lf 1035945575395639430) (lf 9371954888128416448552) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257863) (lf 16845553686) (lf 15638257863) (lf 15638257863)) (node (lf 3227913) (lf 8707908120375079010326) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1105927) (lf 3539273) (lf 15570960488) (lf 1105927)) (node (lf 1466419) (lf 1080949679992307728) (lf 1466419) (lf 1466419)) (node (lf 131955422757064) (lf 7527136373262611120182) (lf 131955422757064) (lf 131955422757064)) (node (lf 8523735147) (lf 936831194992132104) (lf 8523735147) (lf 8523735147))) (node (node (lf 3154255887) (lf 3359103) (lf 3154255887) (lf 3154255887)) (node (lf 9076626847213796245654) (lf 7379454319987958022172) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761883) (lf 139651399532616) (lf 761883) (lf 761883)) (node (lf 9298276040563618513076) (lf 936830095748923404) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14832345229) (lf 864783498371137576) (lf 14832345229) (lf 14832345229)) (node (lf 1581247) (lf 9150593952646429409308) (lf 1581247) (lf 1581247)) (node (lf 1876163) (lf 1130494775062216712) (lf 1876163) (lf 1876163)) (node (lf 1024123) (lf 13959806990) (lf 1024123) (lf 1024123))) (node (node (lf 1333088032240467976) (lf 1144024264971190339) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 110514274869385) (lf 7896071250339426730030) (lf 110514274869385) (lf 110514274869385)) (node (lf 108807751488355205487591464) (lf 138004548485228) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3473689) (lf 114361558679590) (lf 3473689) (lf 3473689)))) (node (node (node (lf 11208351879) (lf 3318163) (lf 135255768875116) (lf 11208351879)) (node (lf 11363716799950764785700) (lf 1080959575597105168) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 103367511432038939215151126) (lf 123157516910646) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1144046262788341934) (lf 891813890416492552) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 12013723795) (lf 109955994902544) (lf 12013723795) (lf 12013723795)) (node (lf 1116998273120780456) (lf 9150368772665060474908) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 2056403) (lf 9371909871923351961676) (lf 2056403) (lf 2056403)) (node (lf 69826975031351) (lf 82472767504396) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 319523) (lf 1008913530592428078) (lf 319523) (lf 319523)) (node (lf 1581245) (lf 100066832859176) (lf 1581245) (lf 1581245)) (node (lf 7047258181) (lf 101164466003980) (lf 7047258181) (lf 7047258181)) (node (lf 1139548161054703804) (lf 7305793440084505690132) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 15637881001) (lf 14362894422) (lf 15637881001) (lf 15637881001)) (node (lf 128107668906121) (lf 138550143057966) (lf 128107668906121) (lf 128107668906121)) (node (lf 9150666052579048063176) (lf 1130537660177088582) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3260711) (lf 1044942878038360132) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1335431) (lf 3359031) (lf 16376070260) (lf 1335431)) (node (lf 1351139265865875468) (lf 1135024766928781398) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 130306155323595) (lf 9298023803242437673012) (lf 130306155323595) (lf 130306155323595)) (node (lf 68727060930661) (lf 1130537662861443182) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 109962438189188) (lf 3285391) (lf 109962438189188) (lf 109962438189188)) (node (lf 9002857885867424759956) (lf 1116998268757737488) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076770979996205891734) (lf 9371864829330008408128) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986896979) (lf 1044949471886901256) (lf 7986896979) (lf 7986896979))) (node (node (lf 5838921751) (lf 783715955829489692) (lf 5838921751) (lf 5838921751)) (node (lf 2056363) (lf 7896071240443822080028) (lf 2056363) (lf 2056363)) (node (lf 778327) (lf 139654083887216) (lf 778327) (lf 778327)) (node (lf 9372063017957968232630) (lf 7969885229540465754124) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1368103) (lf 1008906383028650038) (lf 1368103) (lf 1368103)) (node (lf 1026932878448541828) (lf 123156577386536) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449944167) (lf 1130534358286712852) (lf 7449944167) (lf 7449944167)) (node (lf 3293443) (lf 882806692101259286) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630814725) (lf 3522881) (lf 972891882009591878) (lf 4630814725)) (node (lf 131403384971407) (lf 1144050653250650179) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854109071898083468) (lf 8265105214304626065460) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298240007368016167116) (lf 936826796945555464) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 81000833945388945089052676) (lf 3424633) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 135802102669491) (lf 16643981328) (lf 135802102669491) (lf 135802102669491)) (node (lf 136904298930391) (lf 9372026958916594040896) (lf 136904298930391) (lf 136904298930391)) (node (lf 13724936103172250681444) (lf 130851011411976) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 153937533632520) (lf 1008892084880957468) (lf 153937533632520) (lf 153937533632520)) (node (lf 16980091061) (lf 117658213859356) (lf 16980091061) (lf 16980091061)) (node (lf 15101321433) (lf 9298276029010826690656) (lf 15101321433) (lf 15101321433)) (node (lf 136905775456441) (lf 129751768203276) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 127005338427527) (lf 1080971125838446656) (lf 127005338427527) (lf 127005338427527)) (node (lf 40136939708425) (lf 8264952088618760306734) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911015) (lf 1130511269750145062) (lf 16040911015) (lf 16040911015)) (node (lf 3211535) (lf 134150485868566) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4764803079) (lf 3490125) (lf 16510484598) (lf 4764803079)) (node (lf 7717969971) (lf 819747494782369808) (lf 7717969971) (lf 7717969971)) (node (lf 5839151123) (lf 9150449851752004452406) (lf 5839151123) (lf 5839151123)) (node (lf 110621361578709332567834670) (lf 9076473698983914684424) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 95667109314694) (lf 3473791) (lf 95667109314694) (lf 95667109314694)) (node (lf 101717107974313) (lf 8264898035527627112476) (lf 101717107974313) (lf 101717107974313)) (node (lf 680011) (lf 8855446071655795523656) (lf 680011) (lf 680011)) (node (lf 1135043461982748852) (lf 8781316788803793485836) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1564823) (lf 1008898686447255592) (lf 1564823) (lf 1564823)) (node (lf 17114325175) (lf 9298239962830412316700) (lf 17114325175) (lf 17114325175)) (node (lf 1892547) (lf 138002669043720) (lf 1892547) (lf 1892547)) (node (lf 2072827) (lf 936831195797438484) (lf 2072827) (lf 2072827))) (node (node (lf 128104447402149) (lf 13691805772) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668906183) (lf 7527172397661583638574) (lf 128107668906183) (lf 128107668906183)) (node (lf 136904835915977) (lf 1507355) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391773) (lf 1071971071664439334) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13356032135) (lf 3473761) (lf 13356032135) (lf 13356032135)) (node (lf 101716973740181) (lf 918833285130780688) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441748167) (lf 139650191573046) (lf 119311441748167) (lf 119311441748167)) (node (lf 1657386792662171752) (lf 1071957875511640072) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1946329107) (lf 286736) (lf 1946329107) (lf 1946329107)) (node (lf 499755) (lf 7527082315773431414812) (lf 499755) (lf 499755)) (node (lf 6510321741) (lf 9371954907919625748556) (lf 6510321741) (lf 6510321741)) (node (lf 136905775538359) (lf 936839991353720844) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1368227) (lf 1144009973803499566) (lf 1368227) (lf 1368227)) (node (lf 614467) (lf 105564391079976) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 1130533258238197772) (lf 7315693605) (lf 7315693605)) (node (lf 2089087) (lf 7969885233938512265236) (lf 2089087) (lf 2089087))) (node (node (lf 1400875) (lf 16107044931) (lf 1400875) (lf 1400875)) (node (lf 8560262138234951729288) (lf 9298122879135705120814) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9150666052579047833768) (lf 1703963) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3375405) (lf 1044943977549987910) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1597579) (lf 3506487) (lf 8560181070686570725444) (lf 1597579)) (node (lf 11142328850567594852390) (lf 1117015863829921888) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 130305886871693) (lf 8265042163909842763828) (lf 130305886871693) (lf 130305886871693)) (node (lf 68726792429645) (lf 16846323828) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 13624254603) (lf 3482023) (lf 13624254603) (lf 13624254603)) (node (lf 1499191) (lf 13422362640) (lf 1499191) (lf 1499191)) (node (lf 53332287348809) (lf 136352327729216) (lf 53332287348809) (lf 53332287348809)) (node (lf 16443662515) (lf 1107999866670202888) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282159239) (lf 900805692213452828) (lf 12282159239) (lf 12282159239)) (node (lf 532541) (lf 9371810766343270563868) (lf 532541) (lf 532541)) (node (lf 17114603743) (lf 8855446079352376918102) (lf 17114603743) (lf 17114603743)) (node (lf 2039929) (lf 972891878117277708) (lf 2039929) (lf 2039929))) (node (node (lf 88858040197222780681601030) (lf 1144021519950659638) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127008023060679) (lf 139649252048936) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986864231) (lf 138001058545686) (lf 7986864231) (lf 7986864231)) (node (lf 3416479) (lf 12349259798) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221568645) (lf 3293509) (lf 118760544075846) (lf 13221568645)) (node (lf 16174669993) (lf 783712100156669968) (lf 16174669993) (lf 16174669993)) (node (lf 1504253957554880526) (lf 8855446060660679245876) (lf 1504253957554880526) (lf 1504253957554880526)) (node (lf 1135037413930598604) (lf 7231790284410349322248) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 918820095354028164) (lf 3219847) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 135802102669463) (lf 1117024657037197328) (lf 135802102669463) (lf 135802102669463)) (node (lf 136354476007638) (lf 8265060189303468556360) (lf 136354476007638) (lf 136354476007638)) (node (lf 139104933028083) (lf 828740406157099020) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1286173) (lf 1080971123422527516) (lf 1286173) (lf 1286173)) (node (lf 4362592311) (lf 138548935098396) (lf 4362592311) (lf 4362592311)) (node (lf 15101272273) (lf 9372063014101892137072) (lf 15101272273) (lf 15101272273)) (node (lf 136905641107641) (lf 114361558482958) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 8486285992611741450374) (lf 13423108168) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57730333745221) (lf 7379517380278345973806) (lf 57730333745221) (lf 57730333745221)) (node (lf 9076870068535266164902) (lf 1130533259983028262) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457297) (lf 91270471270436) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2617434119) (lf 3539279) (lf 9003074076237361938520) (lf 2617434119)) (node (lf 16308936883) (lf 1144006672784883728) (lf 16308936883) (lf 16308936883)) (node (lf 1761367) (lf 8265042165009354391606) (lf 1761367) (lf 1761367)) (node (lf 132507192058031) (lf 8707601867903835865096) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 149534722342924) (lf 89620666875920) (lf 149534722342924) (lf 149534722342924)) (node (lf 136901614297257) (lf 6641611578635998052380) (lf 136901614297257) (lf 136901614297257)) (node (lf 1827037) (lf 9372081006510169096264) (lf 1827037) (lf 1827037)) (node (lf 66528440377399) (lf 6124994649384040972300) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1827007) (lf 1134999476013858856) (lf 1827007) (lf 1827007)) (node (lf 1581121) (lf 9372080982320913285148) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 1130534357481406472) (lf 1925283) (lf 1925283)) (node (lf 2072701) (lf 90169885884436) (lf 2072701) (lf 2072701))) (node (node (lf 101716168335497) (lf 1080976071694614604) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107132035269) (lf 9371846805035894243374) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789388457) (lf 1130531062973005892) (lf 132506789388457) (lf 132506789388457)) (node (lf 3522845) (lf 8707836071577133973542) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1140924421) (lf 3162467) (lf 1140924421) (lf 1140924421)) (node (lf 134702322573461) (lf 1135006070465789968) (lf 134702322573461) (lf 134702322573461)) (node (lf 122610110881943) (lf 8855446061760190873654) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507192107241) (lf 936856483759947784) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 99516339626131) (lf 117653516083216) (lf 99516339626131) (lf 99516339626131)) (node (lf 516123) (lf 8855247889082935050268) (lf 516123) (lf 516123)) (node (lf 6241755165) (lf 9372062994310682837068) (lf 6241755165) (lf 6241755165)) (node (lf 136905775440087) (lf 882806691430170636) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 3557105701) (lf 1008905279020367907) (lf 3557105701) (lf 3557105701)) (node (lf 1663171) (lf 9298023796645367906344) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 101164599435278) (lf 15906709733) (lf 15906709733)) (node (lf 14093884496544365527102) (lf 1044949472692207636) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 11745452171) (lf 16912769148) (lf 11745452171) (lf 11745452171)) (node (lf 630859) (lf 9298167915131978907694) (lf 630859) (lf 630859)) (node (lf 16040960235) (lf 1130533263338471512) (lf 16040960235) (lf 16040960235)) (node (lf 3522861) (lf 129756332228716) (lf 3522861) (lf 3522861)))))) (node (node (node (node (node (lf 1106053) (lf 3506479) (lf 1071975470918910040) (lf 1106053)) (node (lf 7315218469) (lf 17047249022) (lf 7315218469) (lf 7315218469)) (node (lf 1679437) (lf 9372080992216517935150) (lf 1679437) (lf 1679437)) (node (lf 15772246187) (lf 16846094424) (lf 15772246187) (lf 15772246187))) (node (node (lf 79791760605864921497911300) (lf 3178857) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 134702591025317) (lf 1080963973643681808) (lf 134702591025317) (lf 134702591025317)) (node (lf 118211661586583) (lf 109964048269376) (lf 118211661586583) (lf 118211661586583)) (node (lf 16175194321) (lf 107761266884616) (lf 16175194321) (lf 16175194321))) (node (node (lf 98966046916740) (lf 138549404860432) (lf 98966046916740) (lf 98966046916740)) (node (lf 1548459) (lf 7896026204447548293148) (lf 1548459) (lf 1548459)) (node (lf 16980353229) (lf 139652339056726) (lf 16980353229) (lf 16980353229)) (node (lf 135805995245751) (lf 1107986672799105036) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 125906229469349) (lf 878307492667850806) (lf 125906229469349) (lf 125906229469349)) (node (lf 11953940559313576148996) (lf 8855337967672552390696) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906676933) (lf 1130485979774369812) (lf 15906676933) (lf 15906676933)) (node (lf 1148555360443678910) (lf 8707908119275567382548) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 872488965) (lf 3506491) (lf 13960249412) (lf 872488965)) (node (lf 11745452175) (lf 1144037461594194016) (lf 11745452175) (lf 11745452175)) (node (lf 121509793800333) (lf 9298077846437966217268) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104396091627) (lf 7231754255613330292744) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1155085) (lf 3277173) (lf 1155085) (lf 1155085)) (node (lf 11437260579116744491030) (lf 1080976068271767568) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8120901719) (lf 9150548936441364922432) (lf 8120901719) (lf 8120901719)) (node (lf 2007157) (lf 9076770936559321677832) (lf 2007157) (lf 2007157))) (node (node (lf 5972877333) (lf 10940022812) (lf 5972877333) (lf 5972877333)) (node (lf 8389107765) (lf 112160655638556) (lf 8389107765) (lf 8389107765)) (node (lf 1843297) (lf 9372026971011221946454) (lf 1843297) (lf 1843297)) (node (lf 1693419988264583256) (lf 13959790604) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 96218610196615) (lf 12885450816) (lf 96218610196615) (lf 96218610196615)) (node (lf 963880284776317062) (lf 8855446054063609479208) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 6912794663) (lf 1130534358420930582) (lf 6912794663) (lf 6912794663)) (node (lf 3383707) (lf 13959872534) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221666949) (lf 3293511) (lf 1062968273274765400) (lf 13221666949)) (node (lf 16107700398) (lf 918820090991050768) (lf 16107700398) (lf 16107700398)) (node (lf 132506252353741) (lf 9372026952319524274228) (lf 132506252353741) (lf 132506252353741)) (node (lf 8523751535) (lf 81372987424776) (lf 8523751535) (lf 8523751535))) (node (node (lf 1140973579) (lf 3473789) (lf 1140973579) (lf 1140973579)) (node (lf 7010591510958326464662) (lf 1144052852273938448) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761939) (lf 131954818023496) (lf 761939) (lf 761939)) (node (lf 136905641205941) (lf 828743704692031500) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12684861589) (lf 1144021518205829148) (lf 12684861589) (lf 12684861589)) (node (lf 8523341871) (lf 9298122869240100470812) (lf 8523341871) (lf 8523341871)) (node (lf 1892581) (lf 1130484879457419272) (lf 1892581) (lf 1892581)) (node (lf 9187586568371679461560) (lf 972891878251495438) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 57727112241189) (lf 1080973874818842696) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455614661) (lf 9371765740242601426990) (lf 114912455614661) (lf 114912455614661)) (node (lf 108807751488355205487820840) (lf 138001998348358) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3375385) (lf 8707908128071660404772) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208302727) (lf 3359067) (lf 9003074085033454960744) (lf 11208302727)) (node (lf 29140480991253) (lf 918829986595848208) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426780905495) (lf 8265060179407863906358) (lf 65426780905495) (lf 65426780905495)) (node (lf 9372026984762366017710) (lf 8707610875103090622472) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10134659219) (lf 107214463729680) (lf 10134659219) (lf 10134659219)) (node (lf 864792845495992488) (lf 7895990175650529263644) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1827019) (lf 138552156323916) (lf 1827019) (lf 1827019)) (node (lf 69826975260727) (lf 7969669056758351577100) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 15101075613) (lf 918829992434565166) (lf 15101075613) (lf 15101075613)) (node (lf 21475369022) (lf 9371756729744811786280) (lf 21475369022) (lf 21475369022)) (node (lf 1876069) (lf 666609718919331852) (lf 1876069) (lf 1876069)) (node (lf 139104664527069) (lf 1071957876316946452) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 101716168319113) (lf 1144026466477916236) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107668971721) (lf 123156980039726) (lf 128107668971721) (lf 128107668971721)) (node (lf 136905372803241) (lf 13153894427) (lf 136905372803241) (lf 136905372803241)) (node (lf 3162407) (lf 891820490707484740) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597573) (lf 3391797) (lf 15570763880) (lf 1597573)) (node (lf 1351139265865924644) (lf 1080981571400237142) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 12249124504285601153036) (lf 7527136372163099492404) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 68726792478797) (lf 1130534364192292972) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 109960357789828) (lf 3539307) (lf 109960357789828) (lf 109960357789828)) (node (lf 134702322458773) (lf 918839882200645648) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061571270) (lf 8265060184905422045248) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16175145169) (lf 9076689871766028861448) (lf 16175145169) (lf 16175145169))) (node (node (lf 5838659603) (lf 756690501989851164) (lf 5838659603) (lf 5838659603)) (node (lf 2056383) (lf 9371765730346996776988) (lf 2056383) (lf 2056383)) (node (lf 6510338135) (lf 139653010145376) (lf 6510338135) (lf 6510338135)) (node (lf 135805189939383) (lf 8560172032700990390284) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1026913085091496068) (lf 13087719478) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 918844288368394372) (lf 8265060171711282511912) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15369543845) (lf 1130512368053829652) (lf 15369543845) (lf 15369543845)) (node (lf 3187075) (lf 90170020102166) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 3440961) (lf 8707908145663846449220) (lf 4630618117)) (node (lf 16040452263) (lf 1135039060579942512) (lf 16040452263) (lf 16040452263)) (node (lf 8707800064226900869260) (lf 136351522422836) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057823949) (lf 8707493781512778776584) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 42333143965709) (lf 3277175) (lf 42333143965709) (lf 42333143965709)) (node (lf 11437512784544503480342) (lf 14362001424) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8120901705) (lf 9298167925027583557696) (lf 8120901705) (lf 8120901705)) (node (lf 68727597867061) (lf 127552476479496) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1261056275651919880) (lf 963877533110681628) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 12953559221) (lf 9150503880653881835548) (lf 12953559221) (lf 12953559221)) (node (lf 193520556818524) (lf 9150666047623862812768) (lf 193520556818524) (lf 193520556818524)) (node (lf 136905775554777) (lf 118756651761676) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 127004935774343) (lf 1008911880586788928) (lf 127004935774343) (lf 127004935774343)) (node (lf 1646665) (lf 9372026945722454507560) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 16845668388) (lf 15638257831) (lf 15638257831)) (node (lf 3293449) (lf 127553416003606) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1006706695) (lf 3375437) (lf 15839395948) (lf 1006706695)) (node (lf 3691421747) (lf 1116978477548142608) (lf 3691421747) (lf 3691421747)) (node (lf 131956429430988) (lf 105565330604086) (lf 131956429430988) (lf 131956429430988)) (node (lf 7449960495) (lf 7969669054559328321544) (lf 7449960495) (lf 7449960495))) (node (node (lf 9961448974183116652550) (lf 3383707) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9076653869361651826838) (lf 7527028272577902870556) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778323) (lf 8855401035659521736776) (lf 778323) (lf 778323)) (node (lf 1135043461982863540) (lf 7969660049559096819724) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 14832607389) (lf 900812295390167080) (lf 14832607389) (lf 14832607389)) (node (lf 17114341567) (lf 9298167905236374257692) (lf 17114341567) (lf 17114341567)) (node (lf 1876131) (lf 138001058430984) (lf 1876131) (lf 1876131)) (node (lf 1040507) (lf 8707836058382994440206) (lf 1040507) (lf 1040507))) (node (node (lf 1333122667058085896) (lf 1144024269602144328) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 119311039013063) (lf 8265006131814288850990) (lf 119311039013063) (lf 119311039013063)) (node (lf 108807751488355205353373736) (lf 138004682702958) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3490073) (lf 12349390886) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13355835527) (lf 3375457) (lf 135256305746036) (lf 13355835527)) (node (lf 11363716799950764785684) (lf 1135002771930857488) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 103367511405016791359471638) (lf 131953610063926) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1144045712696983726) (lf 114361558433800) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14161207443) (lf 109964249595920) (lf 14161207443) (lf 14161207443)) (node (lf 1116998273120764072) (lf 9297942725255005323292) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 2056395) (lf 8855446073854818779212) (lf 2056395) (lf 2056395)) (node (lf 113038991888536552793096246) (lf 828752500785184780) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 352291) (lf 1080959579020197934) (lf 352291) (lf 352291)) (node (lf 1581241) (lf 7896026211044618059816) (lf 1581241) (lf 1581241)) (node (lf 7047258149) (lf 138001058463756) (lf 7047258149) (lf 7047258149)) (node (lf 1139548161054572732) (lf 936856484565254164) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 15637749897) (lf 15033172035) (lf 15637749897) (lf 15637749897)) (node (lf 8560262142083443769540) (lf 139649654702126) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9150666052579048063144) (lf 1130538759688732742) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3309863) (lf 13154844740) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597575) (lf 3408183) (lf 16510287990) (lf 1597575)) (node (lf 1433647) (lf 1144031966183538774) (lf 1433647) (lf 1433647)) (node (lf 114912724082829) (lf 9371810779537410097204) (lf 114912724082829) (lf 114912724082829)) (node (lf 68727060930637) (lf 1130538762373087342) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1006739467) (lf 3375473) (lf 1006739467) (lf 1006739467)) (node (lf 9002839869819446395028) (lf 1135012667535654928) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061472918) (lf 117660629778496) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 111830139851395719213236274) (lf 1062963870396416008) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10256777044238822162438) (lf 878301993364799516) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1126004373065187498) (lf 8265006121918684200988) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 8523604055) (lf 138555109113976) (lf 8523604055) (lf 8523604055)) (node (lf 9150697582724241866934) (lf 8560181039900245147660) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 30239724216359) (lf 1080971125167358006) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 131952670539816) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 1130537656821645332) (lf 7986815079) (lf 7986815079)) (node (lf 3318163) (lf 891813891356016662) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 1044949476047650886) (lf 9463472261)) (node (lf 131403384938639) (lf 1144052854756982908) (lf 131403384938639) (lf 131403384938639)) (node (lf 5033746447) (lf 8855401024664405458996) (lf 5033746447) (lf 5033746447)) (node (lf 1135039063399416036) (lf 8559928836122088685576) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 112710479093899) (lf 3449251) (lf 112710479093899) (lf 112710479093899)) (node (lf 135802505339063) (lf 16912449552) (lf 135802505339063) (lf 135802505339063)) (node (lf 136903762043081) (lf 9298276011418640646208) (lf 136903762043081) (lf 136903762043081)) (node (lf 13724936103172250681396) (lf 134149546344456) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 237595) (lf 1008913529384468508) (lf 237595) (lf 237595)) (node (lf 16980091037) (lf 123155772080156) (lf 16980091037) (lf 16980091037)) (node (lf 15101321425) (lf 9372063005305799114848) (lf 15101321425) (lf 15101321425)) (node (lf 136905775325369) (lf 130851279847436) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 127005875298439) (lf 1135012670153392192) (lf 127005875298439) (lf 127005875298439)) (node (lf 57730333745223) (lf 8855247898978539700270) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781959) (lf 1130512369261789222) (lf 16577781959) (lf 16577781959)) (node (lf 3244303) (lf 135249997512726) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1543626759) (lf 3539277) (lf 8707908156658962727000) (lf 1543626759)) (node (lf 92487031301390908245950482) (lf 864783491727163408) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16309215443) (lf 9298023804341949300790) (lf 16309215443) (lf 16309215443)) (node (lf 140203907735787) (lf 82472499068936) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9346855575561) (lf 3506559) (lf 9346855575561) (lf 9346855575561)) (node (lf 136901614297269) (lf 8855193845887406506012) (lf 136901614297269) (lf 136901614297269)) (node (lf 679963) (lf 9298167929425630068808) (lf 679963) (lf 679963)) (node (lf 2023543) (lf 9076464693983683182604) (lf 2023543) (lf 2023543))) (node (node (lf 1826967) (lf 1008913530189774888) (lf 1826967) (lf 1826967)) (node (lf 1564847) (lf 9372026939125384740892) (lf 1564847) (lf 1564847)) (node (lf 1892515) (lf 1130522262853320712) (lf 1892515) (lf 1892515)) (node (lf 2089211) (lf 8559964871516177481748) (lf 2089211) (lf 2089211))) (node (node (lf 12416524455) (lf 1008918473160097827) (lf 12416524455) (lf 12416524455)) (node (lf 119310502125705) (lf 109962840309806) (lf 119310502125705) (lf 119310502125705)) (node (lf 136904835915945) (lf 2056376) (lf 136904835915945) (lf 136904835915945)) (node (lf 3440925) (lf 1098992669428711462) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7305658333200028598407) (lf 3490145) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 134702591025331) (lf 12080021520) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804250415315) (lf 8265105215404137693238) (lf 135804250415315) (lf 135804250415315)) (node (lf 202317723713644) (lf 1107986672530669576) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 3556941843) (lf 1335312) (lf 3556941843) (lf 3556941843)) (node (lf 499739) (lf 98966515908636) (lf 499739) (lf 499739)) (node (lf 8389402717) (lf 9150666036628746534988) (lf 8389402717) (lf 8389402717)) (node (lf 140204444672231) (lf 7969741114352389636108) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1400995) (lf 918833290969448500) (lf 1400995) (lf 1400995)) (node (lf 680003) (lf 7896071247040891846696) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 1130537656284774412) (lf 7852564549) (lf 7852564549)) (node (lf 14093884496544902529118) (lf 8560181044298291658772) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 385067) (lf 16107724912) (lf 385067) (lf 385067)) (node (lf 8560262142083443769480) (lf 9371909855430677545006) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9150666052578913616040) (lf 1704059) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3391789) (lf 13289062470) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1335443) (lf 3522871) (lf 108864805060676) (lf 1335443)) (node (lf 11142328842320922066958) (lf 1117015865977405536) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 130306155323589) (lf 112162266251316) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389501029) (lf 16846340214) (lf 8389501029) (lf 8389501029))) (node (node (lf 11476787339) (lf 3506545) (lf 11476787339) (lf 11476787339)) (node (lf 30239992635415) (lf 1008916274136809488) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769431) (lf 138551351017536) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577880275) (lf 13959757832) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429642887) (lf 900827138327379996) (lf 14429642887) (lf 14429642887)) (node (lf 4362575901) (lf 7527172387765978988572) (lf 4362575901) (lf 4362575901)) (node (lf 1843423) (lf 9150593984532266614870) (lf 1843423) (lf 1843423)) (node (lf 66528440393833) (lf 1044949472155336716) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 88859811084653856798556166) (lf 918839888039215168) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118210990497927) (lf 8265105207707556298792) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449927751) (lf 1130511268676403222) (lf 7449927751) (lf 7449927751)) (node (lf 3449251) (lf 107762206408726) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000375941) (lf 3342661) (lf 127556637229126) (lf 10000375941)) (node (lf 16174817455) (lf 810733698323546128) (lf 16174817455) (lf 16174817455)) (node (lf 1504262754990112782) (lf 9150593965840568942644) (lf 1504262754990112782) (lf 1504262754990112782)) (node (lf 1135039063399366860) (lf 936830095480487944) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 112159649513604) (lf 3375485) (lf 112159649513604) (lf 112159649513604)) (node (lf 135801968418983) (lf 1135039055815114768) (lf 135801968418983) (lf 135801968418983)) (node (lf 136354006221000) (lf 9298077857433082495048) (lf 136354006221000) (lf 136354006221000)) (node (lf 136905641320629) (lf 78074720927756) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10478020865789331144716) (lf 1116978477548462108) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362592303) (lf 139648446742556) (lf 4362592303) (lf 4362592303)) (node (lf 1013431976714764496) (lf 9372081028500401651824) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 136904835801273) (lf 972878684111962126) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 8486322021408760414342) (lf 13422362691) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 48933166948361) (lf 100067235512366) (lf 48933166948361) (lf 48933166948361)) (node (lf 1908841) (lf 1130537658029604902) (lf 1908841) (lf 1908841)) (node (lf 3490065) (lf 1098979475154960420) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4764917767) (lf 3359063) (lf 129756868477016) (lf 4764917767)) (node (lf 12282388627) (lf 810743593928343568) (lf 12282388627) (lf 12282388627)) (node (lf 65426915254343) (lf 8855337975369133785142) (lf 65426915254343) (lf 65426915254343)) (node (lf 140203907735727) (lf 90169080578056) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 149534722342920) (lf 85766403489808) (lf 149534722342920) (lf 149534722342920)) (node (lf 106115288703145) (lf 6715398554930970476572) (lf 106115288703145) (lf 106115288703145)) (node (lf 1810643) (lf 117661435084876) (lf 1810643) (lf 1810643)) (node (lf 69827109511255) (lf 828744804203675660) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 122058542596238) (lf 1135014319756378152) (lf 122058542596238) (lf 122058542596238)) (node (lf 175926223028284) (lf 7895990182247599030312) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990851) (lf 1130537656016338952) (lf 1990851) (lf 1990851)) (node (lf 14020088513050675347516) (lf 91269397528596) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 128105521160359) (lf 1080976068271767619) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912455598217) (lf 112161863598126) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835899593) (lf 1130533261996294212) (lf 136904835899593) (lf 136904835899593)) (node (lf 3178789) (lf 118758396592166) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4899020805) (lf 3195235) (lf 4899020805) (lf 4899020805)) (node (lf 103916265447589) (lf 1144013269854748688) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415303) (lf 9150593966940080570422) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507192107217) (lf 7969876220142187741192) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 99516339626117) (lf 123156241842192) (lf 99516339626117) (lf 99516339626117)) (node (lf 417835) (lf 9297969746852769595420) (lf 417835) (lf 417835)) (node (lf 8389369885) (lf 123159664394326) (lf 8389369885) (lf 8389369885)) (node (lf 136905775440055) (lf 114361558466572) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 3557072901) (lf 1008905283517022260) (lf 3557072901) (lf 3557072901)) (node (lf 1728707) (lf 9371810772940340330536) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 1130511268139532302) (lf 16443580645) (lf 16443580645)) (node (lf 115457101795695841518534718) (lf 13959856148) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15772016811) (lf 16912449603) (lf 15772016811) (lf 15772016811)) (node (lf 15772262603) (lf 9371954891426951331886) (lf 15772262603) (lf 15772262603)) (node (lf 15906726091) (lf 1130534362850115672) (lf 15906726091) (lf 15906726091)) (node (lf 3359023) (lf 130855843856494) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 1138821) (lf 3522863) (lf 1098997068683182168) (lf 1138821)) (node (lf 7315218445) (lf 1008923975214694486) (lf 7315218445) (lf 7315218445)) (node (lf 59928551661581) (lf 7084369478396991160372) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 1130533264412213352) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 110512261111943) (lf 3211625) (lf 110512261111943) (lf 110512261111943)) (node (lf 134702591025301) (lf 1116992771199516688) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116164759) (lf 8265042170506912530496) (lf 135804116164759) (lf 135804116164759)) (node (lf 132507057856721) (lf 936857583271591944) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 98966516703364) (lf 138551552344080) (lf 98966516703364) (lf 98966516703364)) (node (lf 2056381) (lf 8264961085922410414108) (lf 2056381) (lf 2056381)) (node (lf 14832738461) (lf 131956428636256) (lf 14832738461) (lf 14832738461)) (node (lf 140204310323415) (lf 12349177868) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 125906229436549) (lf 900819985864613942) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907840344261) (lf 9150485872852442087464) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676901) (lf 1130494775867523092) (lf 15906676901) (lf 15906676901)) (node (lf 1148555360443547838) (lf 127553281785876) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 8560262135479863541828) (lf 2483101701)) (node (lf 16040452267) (lf 1144037463741677664) (lf 16040452267) (lf 16040452267)) (node (lf 130305886822541) (lf 117659824472116) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057873101) (lf 936825697433911304) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1140957195) (lf 3309941) (lf 1140957195) (lf 1140957195)) (node (lf 11437512784544503578662) (lf 1117004865827602448) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769417) (lf 9371909865326282195008) (lf 66526963769417) (lf 66526963769417)) (node (lf 68727597867123) (lf 118756383326216) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5972877321) (lf 10469531676) (lf 5972877321) (lf 5972877321)) (node (lf 499741) (lf 7896125283639350624284) (lf 499741) (lf 499741)) (node (lf 1585320401457348696) (lf 9298276023513268551766) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1693419988264484952) (lf 8560262104693537964044) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 127005338443943) (lf 13087801408) (lf 127005338443943) (lf 127005338443943)) (node (lf 1035937878814244998) (lf 9150593959243499175976) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040927463) (lf 1130537656955863062) (lf 16040927463) (lf 16040927463)) (node (lf 3178761) (lf 8707836062781040951318) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221798021) (lf 3342663) (lf 14497218648) (lf 13221798021)) (node (lf 131954281660584) (lf 10469212176) (lf 131954281660584) (lf 131954281660584)) (node (lf 132506252353737) (lf 9372062981116543303732) (lf 132506252353737) (lf 132506252353737)) (node (lf 69826572574767) (lf 828744803935240200) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 25839664226311) (lf 3506557) (lf 25839664226311) (lf 25839664226311)) (node (lf 9076653869361651925158) (lf 6420223628153316507676) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761931) (lf 136352864600136) (lf 761931) (lf 761931)) (node (lf 139104664461493) (lf 7231790286609372577804) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14832345237) (lf 878297596123529256) (lf 14832345237) (lf 14832345237)) (node (lf 12953575607) (lf 9371909845535072895004) (lf 12953575607) (lf 12953575607)) (node (lf 1925349) (lf 1130485978969063432) (lf 1925349) (lf 1925349)) (node (lf 1121531562716496056) (lf 1071971070053826574) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 57727112241161) (lf 1117002666804314179) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502125765) (lf 7527136368864564609070) (lf 119310502125765) (lf 119310502125765)) (node (lf 108807456308923179341512744) (lf 138003206307928) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3408153) (lf 127554355527716) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13355786375) (lf 3391835) (lf 134155988795496) (lf 13355786375)) (node (lf 64324987297813) (lf 11677319184) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215151174) (lf 9150503894947532996662) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1080995317913796782) (lf 91268592222216) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12013707411) (lf 100060054863888) (lf 12013707411) (lf 12013707411)) (node (lf 1116998273120780468) (lf 8264925057125391384604) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 2056415) (lf 139651667968076) (lf 2056415) (lf 2056415)) (node (lf 69826975162455) (lf 8559964867118130970636) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 15033958556) (lf 13087653934) (lf 15033958556) (lf 15033958556)) (node (lf 21475369020) (lf 7084369471799921393704) (lf 21475369020) (lf 21475369020)) (node (lf 7315726437) (lf 1130494775330652172) (lf 7315726437) (lf 7315726437)) (node (lf 139104664527037) (lf 1098979474081218580) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 128105521160357) (lf 1144026468625399884) (lf 128105521160357) (lf 128105521160357)) (node (lf 119311039013001) (lf 131953073193006) (lf 119311039013001) (lf 119311039013001)) (node (lf 132506789159081) (lf 13154345028) (lf 132506789159081) (lf 132506789159081)) (node (lf 3211559) (lf 114362364133444) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138823) (lf 3424565) (lf 15839199340) (lf 1138823)) (node (lf 1351139264657915916) (lf 1117010363385823299) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 12249124504285601103884) (lf 105565196386356) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 8389501035) (lf 1130537662727225452) (lf 8389501035) (lf 8389501035))) (node (node (lf 900812293645844612) (lf 3195245) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 6936804533563976614036) (lf 12885426192) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8191327264458147414166) (lf 8855355995265201438784) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1085498367919587536) (lf 108860778528776) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3691175943) (lf 756694358065217564) (lf 3691175943) (lf 3691175943)) (node (lf 1466539) (lf 7527136358968959959068) (lf 1466539) (lf 1466539)) (node (lf 794719) (lf 136355548954736) (lf 794719) (lf 794719)) (node (lf 9372063017957968363734) (lf 107761535320076) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 8412526037914533249156) (lf 963870386754863158) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412634141899923931268) (lf 9371864816135868874792) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041038983332) (lf 1130522263658627092) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3195139) (lf 9076545764274534137878) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483200005) (lf 3473729) (lf 127556503011396) (lf 2483200005)) (node (lf 16040452239) (lf 1144046257687216240) (lf 16040452239) (lf 16040452239)) (node (lf 8707854109071898132620) (lf 138550545711156) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104396091597) (lf 76974940848136) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5167521805) (lf 3342711) (lf 5167521805) (lf 5167521805)) (node (lf 101717107957927) (lf 15033171984) (lf 101717107957927) (lf 101717107957927)) (node (lf 12691900407449987498056) (lf 9371954901322555981888) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 66528306044981) (lf 9003074032256896827400) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 153937533648916) (lf 1008892084880695324) (lf 153937533648916) (lf 153937533648916)) (node (lf 16980123837) (lf 9298077833243826683932) (lf 16980123837) (lf 16980123837)) (node (lf 193520556818520) (lf 9298240000213807661152) (lf 193520556818520) (lf 193520556818520)) (node (lf 136905775554745) (lf 8707908114877520871436) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 100617059360903) (lf 1008913531800387648) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166964805) (lf 6715425586424339398702) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577847527) (lf 101166210138139) (lf 16577847527) (lf 16577847527)) (node (lf 3326217) (lf 129752439291926) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1543577607) (lf 3391821) (lf 15973613678) (lf 1543577607)) (node (lf 3557187603) (lf 1134992876326060048) (lf 3557187603) (lf 3557187603)) (node (lf 131956429430984) (lf 8265006136212335362102) (lf 131956429430984) (lf 131956429430984)) (node (lf 8523735143) (lf 8559964864919107715080) (lf 8523735143) (lf 8523735143))) (node (node (lf 11745222795) (lf 3408255) (lf 11745222795) (lf 11745222795)) (node (lf 9076653868811560468630) (lf 92369446043676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778315) (lf 9150548940839411433544) (lf 778315) (lf 778315)) (node (lf 1117027414004498612) (lf 8559955859918876213260) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 990895282651824268) (lf 918826693899681832) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12819292335) (lf 9371954881531346681884) (lf 12819292335) (lf 12819292335)) (node (lf 1925351) (lf 1130511267736879112) (lf 1925351) (lf 1925351)) (node (lf 1007731) (lf 118756785979406) (lf 1007731) (lf 1007731))) (node (node (lf 1333122667058069512) (lf 13691543628) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 128107132035271) (lf 9298023799943902789678) (lf 128107132035271) (lf 128107132035271)) (node (lf 136905372803303) (lf 134152767569947) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522841) (lf 7969876236634862157862) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11208417415) (lf 3408225) (lf 11208417415) (lf 11208417415)) (node (lf 11363716799950764670996) (lf 1144009971319816208) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 103367511432038939215052822) (lf 136351656640566) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1974385) (lf 972878683709308936) (lf 1974385) (lf 1974385))) (node (node (lf 945853788350218387) (lf 112155286855696) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 516157) (lf 9371729701549977747484) (lf 516157) (lf 516157)) (node (lf 1126021967398977738) (lf 9150593979034708475980) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 140204444672243) (lf 7969732107153134878732) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 417827) (lf 1116988376039227438) (lf 417827) (lf 417827)) (node (lf 565315) (lf 8264961092519480180776) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 1130512367516958732) (lf 7852630117) (lf 7852630117)) (node (lf 1139548160517701820) (lf 7969876226739257507860) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 128105521160329) (lf 15033983072) (lf 128105521160329) (lf 128105521160329)) (node (lf 7969930299079227113608) (lf 8265105211006091182126) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8855486620552901755048) (lf 13288562758) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3326247) (lf 114362498351174) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204363) (lf 3424567) (lf 936857587298123844) (lf 1204363)) (node (lf 61026049810471) (lf 1080987066810892384) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886871749) (lf 109963242962996) (lf 130305886871749) (lf 130305886871749)) (node (lf 8389533805) (lf 16846274670) (lf 8389533805) (lf 8389533805))) (node (node (lf 9597722763) (lf 3408241) (lf 9597722763) (lf 9597722763)) (node (lf 9002857884217955877012) (lf 1144019866924613648) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798001593970114710) (lf 123158187999296) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577896691) (lf 1071971069651173384) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159251) (lf 864780749122306076) (lf 12282159251) (lf 12282159251)) (node (lf 1548349) (lf 8855301932278463594524) (lf 1548349) (lf 1548349)) (node (lf 1040479) (lf 139654620758136) (lf 1040479) (lf 1040479)) (node (lf 9372063017957162926262) (lf 9076689873965052117004) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 30239724199943) (lf 1116992771199623222) (lf 30239724199943) (lf 30239724199943)) (node (lf 5839069255) (lf 136350717116456) (lf 5839069255) (lf 5839069255)) (node (lf 7047274567) (lf 16845537300) (lf 7047274567) (lf 7047274567)) (node (lf 3326211) (lf 114361558548502) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10000343173) (lf 3178821) (lf 13960265798) (lf 10000343173)) (node (lf 8781505959233624260750) (lf 1144052856904466556) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7449665551) (lf 9150548929844295155764) (lf 7449665551) (lf 7449665551)) (node (lf 1080994218402152652) (lf 78074452492296) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 112710479093893) (lf 3539321) (lf 112710479093893) (lf 112710479093893)) (node (lf 101717107859607) (lf 17046683664) (lf 101717107859607) (lf 101717107859607)) (node (lf 136904298930377) (lf 9372081002112122585152) (lf 136904298930377) (lf 136904298930377)) (node (lf 13724918087124272316468) (lf 135249057988616) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 221203) (lf 1080953531236483100) (lf 221203) (lf 221203)) (node (lf 1135012671898681500) (lf 131951865233436) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 15101305049) (lf 9372081019704308629600) (lf 15101305049) (lf 15101305049)) (node (lf 136905641238745) (lf 82472901722126) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 6715398561535624495238) (lf 1144019869408149568) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 48933166964745) (lf 9297969756748374245422) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781927) (lf 1130522264866586662) (lf 16577781927) (lf 16577781927)) (node (lf 3375377) (lf 828753601907441700) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2617368583) (lf 3359055) (lf 127557845188696) (lf 2617368583)) (node (lf 12282405043) (lf 11274616848) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 109963377180726) (lf 14430134419) (lf 14430134419)) (node (lf 132507192090799) (lf 828752500516749320) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1224988445433233416) (lf 3539327) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 106115288719529) (lf 9297915703657241051164) (lf 106115288719529) (lf 106115288719529)) (node (lf 614427) (lf 9298239987019668127816) (lf 614427) (lf 614427)) (node (lf 69827109511283) (lf 81373255860236) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1564815) (lf 1080956280485314600) (lf 1564815) (lf 1564815)) (node (lf 17114325167) (lf 9298275991627431346204) (lf 17114325167) (lf 17114325167)) (node (lf 1990891) (lf 1130531058946473992) (lf 1990891) (lf 1990891)) (node (lf 2056435) (lf 82473304375316) (lf 2056435) (lf 2056435))) (node (node (lf 11342766217) (lf 1008918477656555596) (lf 11342766217) (lf 11342766217)) (node (lf 128106595147913) (lf 8265042160611307880494) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803301) (lf 1130512371275055172) (lf 136905372803301) (lf 136905372803301)) (node (lf 3473693) (lf 13960003622) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (node (lf 99517816152213) (lf 1080962874132037648) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748119) (lf 8855401025763917086774) (lf 119311441748119) (lf 119311441748119)) (node (lf 202317723713640) (lf 12349145096) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 3557007381) (lf 548880) (lf 3557007381) (lf 3557007381)) (node (lf 516147) (lf 7896017197248293535772) (lf 516147) (lf 516147)) (node (lf 6510321693) (lf 9372026965513663807564) (lf 6510321693) (lf 6510321693)) (node (lf 140204444672215) (lf 8707610877302113878028) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1466531) (lf 12080930868) (lf 1466531) (lf 1466531)) (node (lf 1614019) (lf 8265006128515753967656) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 9395462156) (lf 7852564517) (lf 7852564517)) (node (lf 14093884496544902529086) (lf 108861583835156) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3154468875) (lf 16643981379) (lf 3154468875) (lf 3154468875)) (node (lf 8560262142083443753096) (lf 8855446057362144362542) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449976939) (lf 2056400) (lf 7449976939) (lf 7449976939)) (node (lf 3457325) (lf 118761215950936) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1597587) (lf 3359035) (lf 972891881875374148) (lf 1597587)) (node (lf 11142328850567594852366) (lf 1135030259721961507) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 114912724033677) (lf 7896125296833490157620) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315693645) (lf 5460866824533992112136) (lf 7315693645) (lf 7315693645))) (node (node (lf 13624270987) (lf 3424627) (lf 13624270987) (lf 13624270987)) (node (lf 65424633258023) (lf 1135017065582231568) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510288983) (lf 139650862661696) (lf 6510288983) (lf 6510288983)) (node (lf 16577880243) (lf 8560262102494514708488) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429905047) (lf 918823944650850332) (lf 14429905047) (lf 14429905047)) (node (lf 8389140541) (lf 109961632350236) (lf 8389140541) (lf 8389140541)) (node (lf 17114587351) (lf 9298167937122211463254) (lf 17114587351) (lf 17114587351)) (node (lf 66528440393817) (lf 1062963870664851468) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 88859811120682653817520134) (lf 918841539252813888) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127007083520135) (lf 8855401018067335692328) (lf 127007083520135) (lf 127007083520135)) (node (lf 7449927719) (lf 1130522263792844822) (lf 7449927719) (lf 7449927719)) (node (lf 3482023) (lf 108861718052886) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074117765) (lf 3162439) (lf 129755660517446) (lf 11074117765)) (node (lf 16174817449) (lf 819740897712504848) (lf 16174817449) (lf 16174817449)) (node (lf 1504262754990080014) (lf 9298167918430513791028) (lf 1504262754990080014) (lf 1504262754990080014)) (node (lf 1957999) (lf 7969660047360073564168) (lf 1957999) (lf 1957999))) (node (node (lf 112160656171146) (lf 3391869) (lf 112160656171146) (lf 112160656171146)) (node (lf 135801968418967) (lf 1144046255204073488) (lf 135801968418967) (lf 135801968418967)) (node (lf 1117015867454570696) (lf 9371864833728054919240) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 139104664576181) (lf 5534689831825006821388) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10478164998020038606868) (lf 1134996726765027356) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8523358271) (lf 8265105201110486532124) (lf 8523358271) (lf 8523358271)) (node (lf 843877) (lf 9372081032898448162936) (lf 843877) (lf 843877)) (node (lf 1121531563521933528) (lf 1071957875914293262) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 8486322024707295297670) (lf 13423370312) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259970569) (lf 7896026214343152943150) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642313) (lf 1130538757541249062) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522833) (lf 12349374500) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4765048839) (lf 3473751) (lf 130856380121176) (lf 4765048839)) (node (lf 16308953267) (lf 819750793317302288) (lf 16308953267) (lf 16308953267)) (node (lf 48934106488855) (lf 9298059833138968330294) (lf 48934106488855) (lf 48934106488855)) (node (lf 140203773485231) (lf 828753600028393480) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 149534722326536) (lf 107212852920336) (lf 149534722326536) (lf 149534722326536)) (node (lf 136902151184565) (lf 7084333436405832597532) (lf 136902151184565) (lf 136902151184565)) (node (lf 1810635) (lf 123158993305676) (lf 1810635) (lf 1810635)) (node (lf 69827109511223) (lf 7231799293808627335180) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1581213) (lf 1144006675268616232) (lf 1581213) (lf 1581213)) (node (lf 175926223028284) (lf 8264925063722461151272) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990819) (lf 1130538755527983112) (lf 1990819) (lf 1990819)) (node (lf 14020088513050675216444) (lf 882806691967041556) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12416524453) (lf 1080976073842098252) (lf 12416524453) (lf 12416524453)) (node (lf 128107668906181) (lf 8265060175009817395246) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835899561) (lf 1130534361507938372) (lf 136904835899561) (lf 136904835899561)) (node (lf 3195173) (lf 8707908129171172032550) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2751602697) (lf 3260771) (lf 2751602697) (lf 2751602697)) (node (lf 103916265447573) (lf 864791188308672528) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441649815) (lf 9298167919530025418806) (lf 119311441649815) (lf 119311441649815)) (node (lf 16175194349) (lf 8560172030501967134728) (lf 16175194349) (lf 16175194349))) (node (node (lf 810733704834072708) (lf 131948912074768) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 94905178124558540946620442) (lf 7084369465202851627036) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101305037) (lf 131955757547606) (lf 15101305037) (lf 15101305037)) (node (lf 136905775308983) (lf 972878683977744396) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 6778429477) (lf 1080962877555081268) (lf 6778429477) (lf 6778429477)) (node (lf 11953940561512800755778) (lf 109962437656616) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15638241477) (lf 1130533258372415502) (lf 15638241477) (lf 15638241477)) (node (lf 140204310388959) (lf 8560262109091584475156) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 15771984011) (lf 16913031292) (lf 15771984011) (lf 15771984011)) (node (lf 13758980235) (lf 9298239972726016966702) (lf 13758980235) (lf 13758980235)) (node (lf 15906726059) (lf 1130537661385048152) (lf 15906726059) (lf 15906726059)) (node (lf 3408175) (lf 135253890367606) (lf 3408175) (lf 3408175)))))))
set_option maxRecDepth 524288 in
private def p33515 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47261e485eaa38f0ae40de51c586de00a41c251c38bf6199a8e0c67b0b4e199a8dfc45b237b0a6c09051b386ee46ca8ddc1fd062946e60149196a36f05ac2d182a3033d46ce02291b2a36b05ac2d2819ea23716b488d51b387be0e428d8c143007a44fa8d7c3710b4211741cc51ad83d2024284ac005002a42528d5c143235300148d3c0110201469641c8840a34721ac3f651a189ca10a28cfc2270d1d11ee2ab866c88ef11ec23b84eea33b17248cdc8b9110946662ab86c8a32f0dbc2ba8384892b1c4432f85628927124c2718494a1eb01cc87a51958d2e16242b151938b1245228c8c3772129456e01e814322b51fa615187e8a31b168423283988f5b21ac3d642cd80c6023a165c2cb06120b32455c57d0e7217c23f4c16b23191ed606687e911561ed28c7c47f075146362cc805b033d462e34b872f0e290e8e1bc83a28f87224c3e1518983de461e1f58090853301b41d3429585320c0c14a50d780e6435a8c2c47d0745460e27084db06a61e1a8c0c0350116003c05e517f8df2445a369c171007e0622366c0e501fd18f636985490d9918e631e85470c7145f618383010f1145ee22084ff086545e63a584f9015e44dc310821122ef23143fbc89b0fed1fee41a87faa2eb165c2e4517383ea087a8b8c58d032145be04b80b8a2db16243654f1f8c3202bc78f41bf86a20d540df516b869e0b127a3c0cb0c923d1a846c21f0e9a42328b3c0af1651222e413888a8feb459c3fa516981ca041238bc09701791c4e38985510e2d459e46088cea2cb16dc0df516386ee13fc1c951618c2a41328afc5210919205e45a8816a2bb1c4438782c3091d456e04b80ba914722ec45151598026158a8abc37100be0e62452c8931149455612b8314a2a70114080515182e616cc2b1514f81da11dc22c514d94ea1ab455a514b90f62212844c74b211145261bb83e100760e428a3c5630eae1a7427748c38b4e17b245fc33d06bd1e6e45f879b10de14aa459c8c30e4a1e763ce88b2a28b0c7c3ae438386de0e0a45cc8b9107d1d763a5875ca287018c04646998eae1a6427751418ad60eec2e4513f81ca0402060c52306b21e2205fc0bf000e0302899d1330a5544f63aa851f0e161e1a89dc34d0eaa1bbc3c3510f867a443a89cc74d0dba1dd289bc3290c421d8289ac52d22670d8c898c87510ee20c23b7c755069a146c3c385af065e14043b785fb020d103e28d912e8817102c263840ea25f1d541a68788a25b14143b7512b8c8a413a083c7530eda1dbc34b85830ac5040e0818009020d024e0b880390b160a140f2818e8123024c00280908f2301141c6478f80061e443c751298c02100a893c0170136048424384ee875701c41d551258eaa1bbc3c384e30d45448e296877b2243421443647c9916a1f221d5c379091616d41d5511f86ae1e2a88ec57f0715446e0b982b703ba06f288cc17303aa0adc0de511786a61e1288ac25f0629444e12b82c6a2230114082510f863e0d8a886c8b91109442e83880af165944260728120a20f0c6c83f478b8eaa1e2a1d2c3790749229e2c284230725224645c88908f2b1e544535105890a13ba881c8870fbf22ec3ef43a588fe0f341d25101879e43fe2d590fa8fc7039c18a47998f321f8a114c22904460c5287ec379074943ee1bc83a6a1eb0de487a50f984f2162c34d86d0a123161c31b4859a122216287bc755037e16cc2db878aa1eb16e41d350f38b6e06f2878c173037d43be09d8166a1db155c36550eb8b6a43a61bc83aaa1cf434429650e586f216e41d550e382e616e40df50e189fe110421547b191561ec242bc8cd10ad437e27f842aa1bb140486dc33321b31d4c3b74839917620e286bc5b903792176466885ca1ab1f4c437479f8f3e2162869c8c10fe94346843886e90c321dc43047e1907621ac3f04863907222ec43147858eaa1e12867c8391176221a866c6ad064a1d7a865c5fb0c69430e36f90c29197232c33a50c9901e22d446150c78b5e198a862c5a90bd517d62a287108be717cc2a285f4a187170485c50c18aa2155c33150bf8a8a151c33150bda0ee231a85dc5af0e2142e632290b5216f19dc465c8cb119a225244cc79f1131427e193909e917b421445e50b58e9a145c3228774a15b0c8c85642f185e20aa2859c2cf061e08da858c17502ee0c5283fc74d0c8a41fa857c3ff09dd425e3a59096a15b1d2c27e86ad0ebd42ae19d9098a15320ac3e9c8c10fa51ef684d835e8f431e843de50a790562036460880ca14b0dec1be84eea1470ca427e9074a143185c108509f89fa185c3b0509d826a13f409f509ba10e20aa3d2c74b0652185c33a8895112e1e943cd8857117e1d84841c4c321052eee19e833b1775426612682a8a12f13f43af50958b120e42849c7dd10f722e43f2466ba0f60d92334c6690a9e19aa419c35f0f471e8c41948078f46201a3c6c78d10f6150a846d08d0ef5424644d88d2a11f087c846c8d31007226c40147fd919a1ff2845c18303e1422633a8761112e421e46088bea10b23344655083898e10f2840c543110a22e443d507f867e145c3bd907d86c641ee46588cd105141e618e813506c602ac418814120ef1e843ec5075826a02ac0a080db20e71f4c46087b8a0e302ac0588aa686cf143c296436586ce0bbc1b2453187fa10a2297c531098614ba837c33b06c9) (ReplayFast.packedGroup 6 0x63a943c4db09214a162a290faa50700e40475281907a1e640c0527f80722092893d127073149f62c0818ca4f70f9c04852798d1a17ba1d3c067074d49de01c8188a4eb00e4045527380c2479a8ebc017020946fe1e8808ca37b00cc8df8180886716640e3819c885b10b426f8432a1e321ec87891b5002e46f2878c5a500be21ec8eb819c846b08d42d990f0a1e708d4879527186a20b22903c05d240d49be35d8562a4cb17fc932526d8a561f04437526b83fa158a934c4610dd9499e301926581320802931c38524c3433c2e1525fa17e230a92ec5a70af619ec2f6525b80ce022a92cc51d0a79495e10a8242a4ab0d4c18a5253a1821c62928c5010ed1493e2c28632a49b16c487442b185620482915c56b2455492e8e58314a49313fc214524786020b3a922c1ed0121490e01d8067011949060189196a3ef096407751a58b521cac8fb45cd84ba03ba2e5d1a5073114fe2e6853f0b9548c644285c2a433019c87e50a180ce4282904c7150e1e0d448edc52302b9468e1ff80a2a1670d3c859519580061fb21c0c839070145e68bc856b006246364438839242945e62b585c6a2bb1c742e25139a34646d289bc7490d2e1d1a893c8470fde067287bc22d21e716cc0dd50cd8b720ea2850c5ab0751427e0079126a0eb429490c44958b5e1252466c5b722b906f60ea81bc91830c9c83a48b5807a48c2456c32922f1227e0b990f691371d64277489386524282446c37721e5220e01a922891030184914487f876a4822160c57b058121de1bb919490eb017c8ed486b86e246323b7c74b226d103e3b7840e90d3145489c413f826a04fa3b1c74b0ec506060b48180828304d40a0413d826a04f21bfc36f06fd0e061b78380834305ac0d0419b82d6066a1ccc371073106760b5819c8eef1d343bb477d8e9a1df23bcc74d0ef11dd63a6877490cf1d2c84f48358e9643323afc74b0ebd1d863a587608ef71d343bd438587760e1240ec83510391f6e41a87da8f9f20d43e747bf906a1efa404c8771011214e43b8874904f21dc42947cd90ee1f323cbc8270f2d1ebe41387ae800721ac001484590d62112428c89b10a11fc644d87f08f77226c3dd4695916a1a52407c8b5101d1f0646087c08f2723043c940e39182038a427c8c1109d136646684d890272334409425591260952432c89311591a5644f86948bf322342fc45439106150a411c8810a85208643f854289b3219426c480990d213623e0c86709b10bfe41182fe8f27208417f425590120952071c7c101c5000e3c980028f2f1e5c001523f8aae18d291ec5b1074548ee03191e0a36b017c8da51d3876e474a14cc379053106fe0b981bea2e305c48b8514f86fa453a8bec51b22f944a61bd9128a25b1d4c896479186ee1e421d2c0710749229e1bb88a6a23b0ddc88e511980de4462351c7570d4508060ba82008f071d543c147878eaa1e1a3c4c7550f1106ee0b981ba837305cc0dc440386f6100a0c8c1710321063e0b8818e831705c40c5418d82e206320dbc173036d0e361bb838c87270ddc1c946078eb2181a3b6c7530ed91dae3a9876a8ed31d4c3b443a986f20ea2130c17704c111661be8458831305c40c447718ea61dc284bc32b212d0e3e1bb838e87170ddc1c542af80de0aba891c5b52245446e037911aa27b0d4c89e40c18eaa0302871c07321c548e62cc82c2a1e7107c1c742c3877643ca0edc1db21ad067e2cc816b0586067a91bc6710b8548d601d83cb011d48ce03390fa870b00c41c25231828603fc00b80b8a45f16c487d522b8b2a0b0c3f4510d80ca48aa3f2c5970fca44348ba482580c6022a3ecc7d905fe21dc41251bf84c6041241fc06503b6471a3f7c8270fdd1f960b583710fca20fc0cf91bf073148b61ff842ea457075c045522983d2022a913c061011948960459223800e034a8a5d14b0b8d488609080090115487e2d785fb0ac543ce0189141219e0e12161d14b0b910abe0b982c321e506f60b981bd03760abc11451c782e6471a8c2c5b523090e161b7856b07094876854835ca40f0dc4903521b8b6e0ae48c552198d3213bc0768458a42f0cc40b3521586de0e12909c16b033d484614d86eca41f0ccc18a520d845a4592905c0d501094596037817305864592904c5690e4645d286bc17321ad481e22f8398a1af0adc86b520580da43a28e3c5b7238d439603990e491171ebc44585c6a3b3222c3d7448989124762901c7ef0a86209c441518f80e2463a891c37900e2122c1d448bb8a22448a447c8bb111d480601b808ea36715fc8d951ff8076023240fc8cd103e0bfa8fec36d049147262d591c8a3f7089c18a51f986620c528fbc6970e1d47d62bd85fb0cf618da8f9c333051d47c601b808c874f0de42d583d7074d47be0b990d6915f1bb445787eea3db1bfc16551eb8dfe124a8f4c1ef01210e461bb8390a3cf00dc04551e58a8e199a8f1c4e909ca12328f0c0350115477e01a808ca3bb0aec175427384fe09cc18a518f8b560de41e9918ea3b70dc4151918d236a468e8d18844884b109420c84eea39315fc8e451d9890613ba8ebc21501a547563778562a3a7014c8d742c183b21a242f642bd857a0b0418a51d1879217ba457c827115d21f645d887d0a8520ee0b981bc8f2b1e5441d51cf8b560f248e6c57f0be1025e04b80d2a39700f40a180990171)) (q (ReplayFast.packedGroup 6 0x5082a16c5110a5550ae28684f70a5550a632e80c0853f42143bd877709a20a7c40f5427893e14ba890c52b22421de2960c52325815096361876aa84713f40a05421815a0502a0fc3570cba1e12a0ec4630f81475637a91d4a8370d6429180c10f0e19648ea51db86b2476aa0cc03903c24d3aa0bc03f0321108e20b842309dd46362cb80290ad60ab48ba84a50b964852156c02923190aae15682f70555194e2fb8652a82b039c34d443380a210caa09c56b23721c8c93051bd8fbe46f2a08c045072548de2b39236a213018c884540f8bf616c4331540d8b2a1c742e4540b84ce0602a04c4b50e8d501e00290faa80b077c9e25403a12a43eaa00c1df0525452e8a5819ca50315e4019919704ce4a028acc01522b14ffe2b58382a7b30f149ec53fda1ce1d829fdc03f269d4fe621080bea7ef1a242bd8636a7eb1a242bd928ea7e716bc33347b1806e04023d5c5810d1a078c2f740b381661ec43d553e38b124f8a946c68d03d64a329f8c03501754fbe2b381c70b8d4fb627e832b0ec14fae415835ca7d31fdc4175071a0e229329f3c6f709194f4e2c2803b07ba4f4a3f0c7e1070547062fd91c094872a640588a42a7cb1aec35153e387b20e2a876d0ed0c690a36021828ca7c3155c31d488b80a6222a9efc05307314f762fd9150a7b70ddc1bc83f2a7b316149e953d78bf61e229eac5950e4217229e9c41d071d4f462a7863aa79f02ac53353cd87be1cf42f853cb983a03dc59246818d02112a9e4c407077e0e0a9e3c1f50e9a084495e87f3210a1ff43be829f04354f16142818aa78702c40a053c18c4e18b42b152db89e602c40a092db27514efe27a9314a77b148437f811f09214eee19a85092706436435d93a6a773178c37d839b0cb6069c2dd53b786c24ed640b882ca7671d6430084eea76313dc97653af8232047401053ad8a221d3409a84f70f810a36146937ca7570ddc1bd8428a75313cc99853a78c5618942b152e18d7e1b1c2b150818a224b84890852a8c3f01fc06f46118c3e1844840508d83ea032c84653a58a1a144465353a38aa2151436753a187ee0fbc2d590e890bf1e7c42f508d868a1944846539f816a00829cec62f08614e6e27b938aa5c30d0c970539989ee4e2c86a852aa72f143c9cac4f72716435429653938a5e036c9c8c7bf10f14e3e2e8839b07d94e3605b814e842713a42728490841f084c179820ea7170c9c0558140a713113c2165387a0423a4c1d99034a10342042e353858bfa100a9c1c3350ed94e0627c92cf266d4cd62849334a6ff0c6c99c4fb99cb63f140e38fb8a6fb162c0c8537b86ae4de637b93778a3e1e1a3b7c4f30f361dba9bac1a305954dce32e936ca6e3185c99642bd857a07c29b7c51b26db0d5c3c4536b8ca2087a9b4c35f26cf41ec3bc53658a0243629b1c5b703714d8627a8834a6bf07d4456535d88ae03ba9adc0af1e654d6619790d8a6af1374248535580d606da9a9c0b104214d4628f912e84df0c840bd826ea69f161c0c6534d8e321d1a403c21f100e10f2980c0f126014d2e27c8760a6931a7422c53478b0e062a9a2c6f90f0d4d0e0bd820d26830bf4135533f8c8e1dda99ec7fd043d4cee2c585870ee14b8628892e0a67307d410853378c4213e43b15335866a4362999c4f90edd4cc61fd840ca65f1b0c3b6532d867e4cae322851711954ca60d7916aa64f000c41153058a2a4c12992c33f0ef14c8e3288f50a60f145c9835321a5b211aa97cc8cb0cea133c97c8896a63f191c3bd531d84ae0a4a98dc4e5085d4c6631e9006a62f1ef43af41a983520b1298ac35f21361d82989c64511954c46274842ea61f14043b650c9864a43243af530d8b120e3a985d0850ef54c263d188b6a60f19143bd53058dba1de2981c5c10cf14c063528292a5ff065415352fd87f610f297dc8031031232e465877aa5f3213c20652538b5e494a97bc49d0a5d4bd62d7870ea5e716d41d152f18a2e0fec97552ef8ca21dea976c0f7027d4326864826ca5d71dec42c843ca5d3145c97152e78c422d4a468c79d11a1202640488d4a5cb1bac3bc52e386864b8636f8778a5bf093440f4409a5b6102296ed0bf0b4e17ba403c80710b54b6e42887d6a5b3218446a52d78b6a48ca96ac827118d4b4e2c5818aa5a3100c27752cf918a4b36428840ca5971f4c3e3418980860622964c58103154b1e03890fca1430f5c85051d18afe4742962c5a50339483e36786c904ae483a961d2af062908d6035823485ff087c40182fea5830d643c352bf8a361e1a879c06b21e54af640f87f304214aa601f818c8b1b163495441e78086079a8dec57923794aee18a869b8d36098295cc58d008e063295bc06f056e20ea0c7c0430b160a340c752b5878e0e42959c58d008e0e4a445c5970772009c2b6888aa563080418a52af8c060802956c0e908b1482e2ab85470d9d0136012804d24154aae07282830209435e0e890d6a553011c1c8488b91160212953c007080511e623c847309dd4a9620884eea54708ac04b52a186da059a94fc21908654a7629d84b8911b15fc1ed888ca53701148c8488d8082223294cc03d0171079e0f38581252f0a0c0c7529580e243fa949c68d07b617ba948c3fd0c0d4a3e2d585eea51b1cf41f285f2837b4a340de854503194a3613e8188a447488c046528b88b614ec25f52898b16) (ReplayFast.packedGroup 6 0x1d549608717273e19fc342949f070e10b29cfc331216252ec2b1945d13b11c5e12c825b066242c40a590a50ac61764a77824103e20224043939f0e2d53be0c28240a9db01bc0dd54e9a9d20302a75c42f0852050c1c386c9052553a6a748166a97b07d4a5e9450a9d3148c32c865528c60d4c12b8755066242c418a8201003602740ae811f09764b04a3685d904821a140c2947f0b12531aa73c0fb01fa0082a72c8512661538e3528724a9c31254a148d0c913f13e43109468892b1254122406ba2ca227c03591daa3cb15148f24235846a227c037815ca9bf087ca6ec80329b720bca174495892a030468654d9870e51faa6ac30f060a49aaa65c1a5010e07c2a38c3f328e20fd2a63c30f060a0a428fcc0cf00411dfe35294d4892b3434614847506ae1984a63849525821dfca6585490a9615348fc94d90e2a53742c3857b052a0924117822d03e202243aa816702ba051ca6d54dd849206142f0858ea9b3095c1ab875529b147e62a6854b0a921dfc33083570eaa162c2be8249045e08b411381f1011247e438a816702ba141ca6dd3af090e42ba8fcc75504ae47e2a65c65f0cc218fc1ab87552996096ca6cc22723f1535e12d86a2a9ab185c3ae44959a1a30a423a8494a9a70a4414994d180860632a66c33b06c5125632f94cd0c6a160c2c3857b0e920a5424a84b50df20924117822d03e244248ed54cf825e1f3441854cd86ae4494a63865f0cc218fca6585dd0d8a163c0c28248a9970c7c3aa85232992532c2b190a50c2e13c484454cba162513c1988930a993285c50c8562a98f18e42268ced0c2e4132676d45d19d9449612d86bd2249531621883d9085d530ea588392a983096401044958d8a1d0223acc291a1a125423a942901822f3431f80cb06b2196432a935f191a110c4d78755297e18b42ec8387085a090493381df213e0a042c754bf979a07d44d689af0eaa148c1ac92c1297651b458a8c4f28a20d04a5ed33d0fa1120e42787b888eb3434614849508ea50a424180c10c5a189c3aa86590a460d64960816729770cc428390b1214a158c12d869d29730c54a5384ee89070d944159087090552de052814ea96b1f24098546d8e1251b2a59c1fb004152c6a3f8005007643a41fa489b8f4220c2241d33319bd11d618f8d0d18521254a14824105a6525c1ae882b0fa652c4a4f844304820b4c0f482e10bce52cc1ac850727560cc43aa90b10a461e2c241889b062a529c2178475016a0802a53c3fd07fe080244dc30f2522529a241c5b50e0e12ec1fa44758a9e155c3c5889b0e2a11d424183f4a967527c221850727560cc412085e70eaa195432c94a906b2427e85894a706291c5e05e8717213e0572a58d451166952be0fd8236a95b01041fb526ba16249ac18a54ab862a52a69338201014210baa53c27504e2096c2c78562a94b00fc93e54a380fe51aaa50c0cb1781525e19e9496a93f517466f549d80da0fcaa4dd45d1719526633f80c0a92f0cec5e05495a2b2158c00d80d2a927096c18a5491966a508466f548f8a92151438a548d80de227aa45cb8d28422b4a4b5c0cb12d5522603f8ba6a90f01041c95485802e0482849d0930301520e34e8562a9031084226547f87ee0fb403390e8a7b701940db51dd80c2476a24ad479048a4774169875506ae07a40f5852325820304113822f02ba485c1d585af21620c5412d871509020fcc9ed83f5092a51c61c3844ca3bb51c43aa82eb02ce095c1a983310a464b04060831523ba180c0ae947d813a0802a38c3570eaa0bac0b382570662148c96080c1062a4774a38547b84e20c52a3cc2e1049151de2918782a8eb03c4084812aa8e74d2c66f547184660572a37c6610ac551b63818562a8d7032c06e5469815e4cc2a20c6212881519e05780daa8cb518433a511f8a46447aa31c6f92581518631f80c0a8bf5144a2bc7d328ad517618f9333115a232417c8832a8b70d4418a5459821204c2a2bc82b06c95156065821ea69718549a55453a8921d82a28c4fd2715163e1c3858ea89f219c27e90bd271551362b1944503620b1aa25c617201d512646487a306c9511e03f8130a88b1bcc37e8562a887044c0985441815e08428fcd1f902cd49c612b9270a82702bc30f41d18cae196c2b141bd83a206f245dc74d117546361d8918ca81b0f04a0953ef8b324fba9dfc31f277d4b6e19392da83a7074c93e531f868a4c7a91bc593246d502e2b4940ca79b15dca05508d8a2e42329cec50527394bb62bf93cca53f0c8c97652938afe4a4a445c1c911151d46028929e8e9f00c490a42b181d60ac234ac74f0d2917e63a885f881c704dc071425582de0952a1fc32727854b961a192e4a84b0ccca1254238656508a951c06b254550162c59404a58b017c96253c58b164f128e8c5ab23a1505e1de91b8a66f0ca499b52b5808a4ad28c2c37923090b062d682c090d7017443554158b0e505aa08c27b28294e0e2c49410a6cb0cbc9b251718a124e0a866c0732199011e0239170a43f0d34897921f0f0d50f6279852ca6834d0410553c389f64f0a989c511262550ee27b8323095614ac86a93b0a6030cac27e87d3210e04fc9809096a2d7068c8b552e58a2a4b92a1cc6f30dfa4f02a1bc515067e1b74a1ad36706c950ce28d83530f0d50c627f84450a7950be18d835c8c231864308542189f6))) (q (q (ReplayFast.packedGroup 6 0x313a90fc51310ae2174269c43d09a611aa8b7cbfb289e2fda847cbfb29fe2fda841c5e30e911dde3bb81669e3f00148b74ebba8a2342a4b5d09b212d24d61a280cb26d51dde19690830ea61afc3638777069a03049608523216216bc4b58935243e4b848968655017e2ca42268f1f169125ae3bb908301824b0431f832d069a1d4c36386bf0d862f944b581f52b921ff406593f3043e180c1a0920f18d525ae06092c10b5e1d4c196834d21621b1c35f951f0caa02fc970949512d602ac75d4777a1061b0c1a5908f15ce2d3c5a581f5068a4cdcae195991692087c40188d3267e556c3bb8b07167e1b54aa9c2572aa5570e196951f017e2ca40578f06a66f032c573508fa1060cb45f280cb03ea4cdcae1938b1a0e34342618647068a423c98f55c383ea1f443fe8d071a1a0d14323821ea66f02aca8f9491047e1f5c3dd80d700fe2e4a851c07f16bd420eae190a321062d345a487a5819619243d25083ab86428c05595d31a5e032cae388570c92420c46050a3865a0d2cae687552162148cae186a5225e4b0411f863f0caa1a1432c867f10ee428c5a68ad303ea032c03f9337165210b4052926701ae0c543db82570ffa2c1cabbc341043d428e68580ab064e07d4a2887d10fae1ff43fb820b019655dc10e81c32145574e35294f2ab9b570cae695d1a11a2d3aa20c4c30ef54cde194933722ee5102ae7c521023e0572ae6d5c30d4a53cc8468d36ab970d041a28c80ab931fcc3e88327015652441088609225952461939490ab8f1edc06d54f3a9e65142ae2d4e90415570e35295beab031f6cac055c1815655daadfcbfb15ce53cca5f55bd8b0615f434755bb81562d32adcc0ab169d56de09a87d88f0b19643c2552d8caa54b2adac0ab0fae1fdc10755b38fae02ac0fa87f7041556c63dd80deab5f032c7a155ad8a464292ad5c0cb01b54be61a2864725f156a62de81f0ab4f41cc06f52cba59604caad2c82523c201941674ef383863bca975c51725d5568e0d98236836b4b8401081b502365622a90c7532582030429185af2a414cfe1a0933eab430a1c0a7559f8aa6156433151a7a3ce00dc8d3559d8b661992acdc5ad0bd956665a4864715cd54fe19594209f1f1bac089953f1f1e206c39787cd052e03c4095559788aa1bc435e94d6ab2b1bac0898e52ab27139c0ae559187d20242ac7cc7d0dba31d2ac6c07f1cd9562e1d88e86ab13095c16255879cea391c1518e5ea3bb018c8ee558580fe5284abb5507865613f4a835583824a3912ac0c8c90ec5227683b889caa8b551473347cb8f761f2aabfc31509da028aabec101051d55ee2d48710aaf311642775577a84641cc06b5575868a4c12ab9d54116dd09de13b8314aae306547e655438ca2550a912c0612449550e3bb88d31006550aab7c6470cd24042ab6c081190d55aea9e956980c60482ab3c2c70daa1df2ab2c06f21ed558e031806102b948860319220aac3019441d555faa2e4f6e9ed8e7683f30eb42e441f78212042c0ae80c303f2087c2a181f70f2d06a608d81a88f8b204c3e2555d904a22040ae555b8a2a4c7aaacc0f1093204caaabc10902b9550e3289542aaab1bfcaa9c11f059155462568d08aa9f0c7caa6c33f06c6552e414908525dd552637286e924631e34918554780fe02045c155459cba0714756554381960882aa0c07f1ced54fe08986eb055501ae291835900d554f612c80e5051d545ea8b8c7eaa770c7c3af55398e161e2aa9bc6c322e154d62688778aa67029409e5531a43a04f299fc6df267d085e10b8776aa5f145c3bc552d8c4e4a42a7bd4f7041554ae2d78718aa53035473b53dba7b63f329ebc2950526161c18493d70c6d54663fe80c10c7e5462a93c6c5030a0a52a0dc0c10caa506a9f5c31b21a64faaa92c84f2661548e10886090c3244b46795521a14a041a0c1c183051d19063188770846b4874a10406b80d608d4a3b41f983f2190410f551f8c5e44b2a8ed4dd2a31546e18e9420aa332fec0fa9454aa2f2ea40ca8bfaaa2b41fc63d52ef8a2e4bbaa89c5e90e9154463dd882f06b9543e26e84e90861428e8518ad2aa1b05dca60550ba8522eaaa84c4071fcd541e3b090bd2845541626d931aaa07141c66f429f853e086aa80c89b01b953fea278ae6a9fb185c0fa820ca9df1b5496054eb8f421fe2a5fd45115cd52ae125881e842f0bf410b82a6a95313f419594f3027d47e606891f89af7125423a8c291a1a35eca148bcd26be3234221835304ae1d5406594ab0c7e195432c81670662141c18a94a90c5a52faa55cbcd26be3234221946306a6095c4d689af0eaa51dc38487032782059c1988507062a529ca754d7b892a34346148475285235ea96ad33325aa227a9c6c0fd271935ee5e6935f191a110c627834103ea0d64194874b0eaa032ca7a8b150662141ca7780c10c7e195410f87ff1af61e4c33f824b295553ee316858ea9df0d642918241018208d432c86550c7e179c5e680cb26be3234221867f297e53bc2c7858903e210b40438096a9f348ec0ae54f782f20a3aa7ac0cb214553ce85e9096a9e34dfca74c7f70fad5386a288b068e2f2b9ca108bde892b059c6868c2908ea1254a7094e901824e7c19883590a461d5432a8717062a08040078017013a02840ae812109de121c960539f8a0e527a38bc25b06b2148c11a86590caa) (ReplayFast.packedGroup 6 0x1efc646938d0bb60924a148caf135e0d5419884832be2044c7c78657044a056444095eb1a8e0c5232bc35502ba139c32b4f8f8122321caca84a3072e4bcc39a8e888caf044c2f184430cae392c089910d1f1e3e8a32bc67f044e195c32d909e9f1f1a3c11b9419061e3f040e28f8e8f7f02bc44f88550f7e187aafed49f192d579605e814e8543176c75d8249285234341508c4f28ba39dc63280911c8f110c80042a18bb6059c1508b7712a62554af28365271a39dc4148825210a57c49728b9c8543176c1aa8167066239dc6ea80912162178c723836528ba20a4415882f210e1fc415088250ef34e3466f42a1a10a374c1a183290e963e6c28b87790daa0a8c15087410396207c35295fb840a1d72723c16725aa32349c688250906044c72380912bf6110c7cb55fb991a46040578edc9d77176c11c815f2bf256ec5a68ba90c3e1ee43e98ebaabf3057c2ed823d1a0e513c59a55f78f76187aafad44f15a557ce03f8ba4a96f0cc406191f901ae03eca5b44838bb60d544d78ca10a42057406195f1191a227c2419466abe30d54290815d01a2033c9c695eb004203ec9ae55ef969634b4ad0945129d2224aabfc02123f207ecabf532982364ca2af6c5830c6957ae12c831102ee10149c6933723f1061e07e8187052957a619f85172bcf41f43bd55e5a5aa2e32a35c28f28d60632af1c5870c6953268dd8291030a5322af0d44f1951577e12b86c50d7a51328ddc759237557762a78634aba7046c08b8020a9271d5ca4954b9a9722ea2ad0c0ab16954abe199932e8fc31f840c04f1f9e3e025a04ec09d255d555e03f8ad2a97701fc5bb5327a3c200d400780b897af01fc5b745db97ae1d4c19994bb264e176aa6ed0b12a41176e5eb94bb06661d4c2ed94dd04ae0d4418a850906664cd48b892652b41548628493352a4217ec06055558a0a44b43149520a2cf02ac8b355198186555a5ebd4bb02be176c5eb82d304812f5ea5d815f29ba2f5c656831b292e0d74a8c882897af176ca5d815f29ba1dcc198826308ea2f5c0fa83292aaa525c1ae88290ffa5152353c6a70f195156060863f28a95736198939f01fa00d40a75555a976057ca6e87730bb6098c23a833117ae07d4ab688ad191a4e349cf824501821a1474e539fa3ba02329c6c50706624e325ebcbcd06524e7c5eb54dd9a1a52ec0af94dd211a2ff45e68bf9178254761b28829210a4ba2a79d1e723c2053aa6ed4bb02be176c1708240a9774a842ed54b9a9e62b4a96cd2d908cd51d622b84ee83070cc407e8182a7af1f24097477f8efe341a9a2c3512aa927664eb89d900414cde852850713b145dea3592a9051d1dde999917727ad176e3bb83312ba61d542ed93278a124cd41ac80c1216217eca9045dbab9a176c12247b786a64d122edd5cd0f6e574c3aa87730eee0cc4131852306b20304960863f0caa1964a5c806b29ba125499b8507297609042ed818503e247749c6808c97af2f5c9938081105e20b43dd87c901ba037c06180a523b651d40a754dda92e547299bc495266d52e606086590caa0cc43aa835921624b042918257227a1c0c18a8201002e006c05084590ac613bc0a3946b851e162c1495337a66e07d419e863f29ba515299bcbdf17ae227c057808110aa1efc06f47b7ab9a0914ae68cad06522f340fa874b2ba61d543b987770662098c6bd80cb26be3234283852306b20304960956d0c7e51ac3db87fd043e087417d834103264cdc6279589297244f408b870308b1552e19f954b06c9576e9f48210abb3055483a55d780e20482ae9d5d31a1957561a280cb0ca2145c1fd8806a9ef0cc4052814329ed574e8468be483530d440d4545b84ae516aae6c15f0eed556e148831502f207cc1065543926a34c2a48c2910b0e534a9ebc0af0c42083a97cc07f17514276a5383148eef059c84e83330eee1dac3b684db0a0a550c97c912f27ae47d42fd82430c6e0614148825704b201ac3d881f0a5f3524484e877706661db42828b292a862d24278876b0c122b9c5a780af25f1550e3bb909d06661db426d876b2ab642743bb83330ed618aca48876d0a0a2ca405780bf15ce2d3c11f868915a6534c12b8b07032a550c3a08b4b0dbe3c12aa1c3450daa550aae4c5050c5e1dc2a48cbe5213a0ccc3bb876b0eda18242829490aab719fc8975491864e02ac0fa949129cb53a41085441a9ca1f5a84ed09d16690a7e5a68b490c2e0ca40fa8b4f068a191c1a5829f043e1ffc401908711a651043b0429f8c8e1d2c19481f501865724842829f2ab62c1cae78b3eab93185c44a8674853f0d143fe829eab8f574457355c386b6059aaccc33f06c54c9ea4b835ca13b42740b341978332065c993558580fe04caa55c7d126d74214977c34525dd085e1a090851026085c40f509da6d60cb43bb94ab04ae0a44149817901e24274add83272b09427619595b3213953fe05581f5041552ae9b594ff065a1ddc68581f501560c9c09a874b28a21f443eb87f70416224c0bc8c7b05220d04a5554ffa6d60cb43bb94ff04ae0a44149817901e20c9c055958583ea571409e54ff865a4dac11f87771a1604d43a5832b015607d4a2887d10fae1fdc10581790522092c40f83412b0a2dbaa5fc06101154dae84780ab26d55256290815ca6d72feca5f87d70f7608fc30f8b5ea66f092c12b881f0682)) (q (ReplayFast.packedGroup 6 0xb0616080e10bb61dfc0af834906661d4c12b831503f646ec85882390452089458a9589058e573c5038155022e328464385510a8a1bf42d485b508b212ec66983f3257201141474cd38256334c2829167089a3c6a669c75326b213bc31b84131e8a3c6c06a8e90994344fca354c87866600349708bd78526010c1484b15a53245da4aac159214a47e23e1c14322ed0b063bf80e106660b043b691710a0a459c05f8779889a3c92160c15f05811d96007800501790b062ed80e104721b0c3bf82c12b7256840558b071692430c56942c18efe176c07082390d86255478380bf27f24c9c21382c124ba503c1f88a18858303843bf85db06920ccc11c87c304b61b0c4aa876504b20c3c3a990b1017e4fe499388ad084e106c31492e114320b0411b815902a213bc22c839b07e216f42d495731a0e561ca4487791a190b068f782c107e12866260812b1fed1f0e0af85db0692038419982390ea60c5411287c3140e285e78395291e85281e8d3847492ab0384199912d017e459c78348ad8036003405c47c3a49645da3bfc23d0bb51de636f90b888eb51ac01c828e830f578458a412baaa2330a08dd0a9285d0456afa8ba481c3342c2ed812b069e095cafc847505a6059c1248331022a03843aa85230cba0c54a3b82250576057208ac34f056e285a070c1872bf204ac23a816705a6176c08d8c9706ca20a441790850f7603840a88155023e045ca2e88ad2a062e4c66f807f271a195c04580211ac24292070c1670662176c1a78257059e1b54070945d2a0604540ae822529261c3c5c9855319be01fc9c68555296d0456285877881c30cc41a782570536085422d95cf044a08bc18a8dab1c2e37045c9805b0b3e06843f587c3022a038403f877f1b2d22b65128a1b286e281a08dd5f90256176c1a7825701a2046c0ae82cf0a161b5464b8365105242143bcd3251a1911d6afc92170bb604ac12b9329030e57e41a7816708ea068c8b58183058e054408f8117092a1de42af85550e1d1de63bc870f0aba52cca4947798aa616bca57802088eb57e409585db04ae059c1a793291432375411483152b1207cc0fd8155022e22b499b87790041061eafc921702560b54afc85db04ae059c0c3916b0476055416a834f04ae068c16386f30dfa46ec23a8291052653240b881852bc6051c2b190a50c2e384223ac2d5069e095c16386f3237657b4362944b08e9061e2ed834f05aa095c9948a19030e00344aa808b2a81286600590b112a6022c03f8d4c942f08acac98228830f176c12b82d526520d3c8dd81672bbe534c0c3829301f6050cabf477fa3ce358224ac75523f6030223ac34f1432285ca26412b8256342a150c0af01bd04ae75d81670bb604ac24a877f192e0c7c1b28829105642148438475054234345eb951485434e34202835506621d5429192c1018242c499b82a1044e19848ed865729264ebc38a4bd79d7604ac24a8c970efe0d9441490851a1a0c7c83f92e91a5911d618f82630c7233b49a58c6519de185c0408761201e32ec26192e308e92206262846a8eff176c131823b17ae5224a5d8365105242149748d7b2a8d12562ed8ebb02560d540b3833104c61dfc11d88810ee61d5496080c1216208bc113866123b6524c38a8c87092a113ca2e95032b9a3a72643c5db135e32849c68c86910331ac2ed8ebb02ce1dfc11d8c97038208541318cd31c8e22040ea81eb03d2077c71b8e671d5a397402b85990ada06743f387df030202a40178e2f02863912723cebb0bb61dfc11d8167192e0d94669833b105242141aa83311cee37540eb81e121623f347238e8d1a19391e9c68405066205440aa8e469d1b3e6c151952e9c8f195c031953d266e0082669c6391d1a33b40f486171d611dfe75d812b192e0bac1248e770122391ca4f412b98d63aec0b3812b05c2176c11d83311f463e3c18f833b06c620ac843877f213e10141aa826319a6343424a87550a464de496080c121624cdc32f91d50972177c3a44cd382ce0c7c19d83631056421c84f938d080a20a484285db06aa0cc497280811baa42c4669815102aa195c99b93af26e2346a669cf9b024e41fc8058d1b096a334a84fc31f28e633b27d1cc6b1d76059c7d1812a85430d54198822505413e8e2ed823b1f1e0c7c19d8363105620b484387c90efe0b8473b81ed03c21d24aac82949f1f0b842ed8355066226bc4d68f8f195e1d5489293792582030437a822d045e089c32f91db062a158c12c85df030a55a40f84f8f8bb608ec654861706864caa746c6391942512c6764ca19952323419480af269656c446242a1abd60c52095c5db1d760924a14812b00ee2f5ca5d8d0d0652566419d8829210a4b9415085170ef618fcaa3807f0bc6110c67e895312aa1a3cacb84b52782120e1cd83f4854301fca4d412b98d63aec0b382490542176ca14848306ca20a4417882d210a1eec3e4945d2bfa34342ed88810cae4e34283835506624b94650810902aa20940958d6101e242c499b814f275e029430f8b9c99434b941aa8ca091034e341aa8331044a0564af588811ac20c52650c15d0a4233f2643c657275d120e4d68b770f7e176c124942902ce26bc6578c8d271a120c0a888250cae4ebc65086eb1f1e321c96384a3072e3a2439a8e8c9f1f178c2218e9b07561cd41fa465783f602d48d1448382ce) (q (ReplayFast.packedGroup 6 0x1ab40658341049a07d4194874b01824b0431f86d5043e1ffc400880d210e1e4c40b826b09aa132c09b8139054e05f40bf86950ec6183c0cb42f7818218fca2887d5101e1f443fe832914321ab407b826d05fa0bdc1268bc12942087a50cd4f517f1232e17182d71f46572c0fa95d10f7f0ca43a5813528a21f443ed881f119209348568c7c85d3160c87641b781ee09b208acba915a613f49c587d3105604541b28b76822b04545d48ad309fa4e2c3ed88c90fae1fdc3e88813015603845b1834b036e2dbc50c82e9049a232c3df8bab258250a49bc86d5174a2e74449811305f20aa23dfcb6316de0934569874b064613f409a8343103e08143b041b781c22d8c56984fd27161f6c46482d91e3504560db8ba915a613f49c587d310561f5440787d10ffa03845b183230f7e03dc08a823d16be07d458a893517552c56a3180c1174e18fc35680cb04da289e17b821e8f7f09045bb82492b32542a110c0e1044230fc5a695bb064603dc69a813c8443088411e80e11c6e33b45a4861719524d1c8074221836e03843df8221187e2d3469792f901ee289ca31913d258234cc68f86d50b82129409987cf116e1c9a513c0e1187e03dc97c8bfb1a5e34dc323866901963cfa3bec6d51a3e14543be4221836e03845138b1515f22d2461e946325822d2c3818220987b2d24ab78b4e962b06dc07084fd162a518c89e92c10e0630f468d8221291203dc73b91dd2185346eaf98d2d1a3603dc94f84a5259530f661d8c3d186601fc2e084a51cee40348c3900a962b289c0708b1509fa4a7c51387d70f76528a861ce7723ce3da279fcf3f1eca49cc7394b15987655bc6204a2781c2289c5d942218d5a17048098b152019087611082f90439427e0708af9289e30ea3dfc0e10f7e30fc5fd8b4d2b760c8c7decf451e3f1fe483b8e3181ee04f23dfc1b701c2427c57c8ae71262555c0bd908d169e518c96080c116961c2433f86550d0a1ab406587bf16523ef42168f1f264e38c27dec04710ee3ef284fd09f19db03840bd80ab19d9428e3ed88c92159427e0708bb300fe032cae04fa397f21ab4adf4f8f8d4a1d0a7a2c17b29fd3c6e8568ba6836f06dc0b34ebba76e42aa0dbc36b036d3a3627e929e9ccf1a0c0604e47aa7e42f49a541b7972606dc0b341b986864c1a0dbc0e1036e30fc5a68c7f2b760934191817b01ee06e409e4ced9e0e1b4c7df41b7836e08f46768e37049a03847239557195249dc73b4e4782f6232e19288cb28a138de0708af91af702aca288d35abee1f5a676c0e118162c1c63d94e10c2e05ecada4a1d839240320dbc1b725f2557a465c0f703731f544078268836f31ac0db80e1119628743568a27032a3f349ed9363037216b43a09488944f2b9c85180f71cee3da48f38037002203fa50ec0e1143a2eca465d013036f1a94a5c86a501c206dc6058c7f29c22c1c192817b01561f5c3ea87f7101e4d020dbc0e125a606dc3528ced119630fc656824d02f60c8419d835d214e09aa465c6a5195203845139429119533b6352823d119632a60bd8fbe9197038461f8af9187602ac30b88ca836f28640db8166943303845b18b5f17522dbc569824d12ab07d4194945106821d2cadb41b786d2038465481b714320c944aa8bc129c22c1c0bd95b2943356eca8b817b1de21b4c7db49558d4a0384ab88954836f06e40db8a190a9e003c1004ca981c2321e61f8af929ea2eca58ac57d0d95289e6208c11067e304457c896b863e25ac1ae4955976625545734a1daae24d54ad74a19a6aa06dc037815d0022139c95d49af80120044045495581ee093427e90c8919713f419595812845225e01f92888fc3139421546b9807e00f414746b58d6a563c64046b58d6a34d43708d208d6b1b7c3758d1c8a831ae42a086b48eff3bf473680d51e75176e19f93068b3f0c6c10642c1a8020a5a0dac65f28dd03862ed80e105821dfc0da823b06661d4c1aa90b12a4245c436193350c1214243638897038208541318365105620bc869889911964e343f0814f050e09ec07d828d1e0e0c5411489551f7e089c0548fcd1e8640442cf8057033a1f9c68386790fbe15b40c047e1880a182413180a502861084213820f141207cc18a82751ed228647f6802f075a15e43f048cb8c6e11348dd82752001225e1aa89af195e32a43228517119619d417c82ef0686225c62790d304ae0b4c0d4916b022e060ca7b957e94130c6c10841b581c21d4c3bf91710d8e176c1aa86bf0d86321c90781f3266a182419990b12a4214240da8287029e029458a8a0917560c6c10894eb0c3d2826070877f266a18248b886c3066614240da8287029e029458a87530d8e176c1aa86bf190e483c0f9833f285e0c6caed41b58bb603843a9877f22e21b1c1aa86bf0d86321c90781fb0666095c8dd90b12a4214243e18b15029e03f407d8955036a573c5138a1d286e2822643c2c10492176c070877f058245c436182eb162a0ccca8f875306aa42c4a909335190e1a2c6768d7b2a3a3c1c0578c649af7334c6794ced99de334e0578efc990f1dfc07083330ea6176c1608355216245c499a86c305d62c54a8f9521230255cc643868b2a3a334a643c68b190d334eac68baa990f52247364b158582325a3bfc16705830db42ed834901c20b043bf815f06661d4c8589555017e459c503c44d1df9) (ReplayFast.packedGroup 6 0x4294a4184ee940f1b043b540c7818e059a130c75521625552110c0eb030d031e063832f0ec61d541a690b12aaa02fc8b3836d140d061e34f8260818f570c06381871959031e06381c104412d2e28b80cb169534c611882ce9a5f05ec5bb4d2d8b061b4268dd07d25c9234646887269a0f0c6483f4c7b871210c2569c0f716691d8e3b18ad318f633b60af8248990f040c76b4c7b95a647f463d4c81a5a64d1c3b5422186da088263ed1e7006e00440824c7b818e03840bd8103166a02ac07b8f590da63b12569c1c115a5316e18c826c95a7343456991071a0d30f68429306842f42143a69535042d30ee22b80ef062213ba5fcc5b5228d2fde0fa83210f252e961f391f096c7020462d4b4b8ca24bf25a4c55108f52c5600391d695a7031c0af8c96944753349da82aa943f0b6c1634a198b121b3a4aac09f08051ffe00b801101a5134610f88070ffe13443c9493386824b7a497c32b1c8d232e01e80fe91271a8422b8260903b09341354817867e579a40ace9d10233df40918fa4900315542ad86628fb3005c00480ba8f9b005c05d47bf863256623bed21d253d1d8e0708c288ebb034c0ae47178c5e1da20bfc37102fd1abe19d833f19011aa603b81792b5119ce1bb837b115a4e7217bc50505ed031e0638166869318243528770818f031c59a41978d2e1c42063c0c7047a065a063c0c7032e0d2411c80ab064e2e945c6948b09f617e630c944086930cbc1a487532162555407085f90ce608e45b1467381560c9c197912d0c120be478f82108bf317e411c8baa8bf30cbc896860901c217e49958c3a8bf302ac1938e31065e14143b686a5225a182405583270fae1f543fb880f04220bf40db44d5865e1db217bc63105c71b043b442bd86a654e2153c505225a1db4314863124dd0a862d58562848700140694197832e059a0fbc3512b9d065e063832f03ee1d4c1a590b12aaa02fc8b38243032d099606588c084870384060823f0d0a2b4c5b1810301ee3b2a0cbc0e1018e0cbc0fb8753069642c4aaa916704860db40cb424395f230ec5d982a718420c9c0ccd33929d24f0a0cbc34b018e0cbc0fb82430ea642c4aaa9167018218fc96080e10642065c5738bf70e2e2f7c0cc87d70c322f043dd87f71132083c15082110ce605e403b81f30b7a0af20cbc3210696031c0fb832f0ea642c4aaa916703ea065c5a48b2904ca08443fc87a10467032ca33419786960cbc3a990b12aaa02fc8b380e101ee065a0fbc23303ee08fc569429f8d2e4e8c38841f786da0c9c09a80c7065e08cca8f916701c208fc5b18b5f1756522c0fa874d068a07da119c2332b8d09963048619225a2ca2119c0c7065e038419380ab04662d8c5af8ba503ea03dc09e87d70fee08443048619225a2e32119c0c704ca08ccae58bc106862ff2119c29f06da08ca16bc7d902790a7e19780e1187631045d98c0b0c8e0a9c0fa80ab064e04d410893c70ff2130c83b938a846702ac19380e104662f040ccc24d065e03dc09e87d5101e0662119c1f501560cbc119829e84cb031c05580e104ca0b5c620834517650b5e17c8327065e0a7c1a28bf701ee04f43eb87f70422182430c912d17bd0a7e193829f1a61099616b80ab064e04d4197834b01c2099461d8c411766191c3a681f5054e084495e87f30ff2092c84287fd20ee086c9c581930986559a153c6090c3244b46104265865e02ac193826517fa34c40fa829f81ee04f43eb87f72a45099616b832f01560c9c09a80e10e9a03dc09e87d503ee203c17e819983321a9413641998eda14140cc42338e9a02ac193813501c207d471881f7865e1f443eb881f0fee0844105860904ca44b40ccc0bf032f040c762417f80be4654962417da7ae1f5209bc11523b5031e0638166822b08bc122409d84660272063c115026e08fc0cb8c7f02fe2d34add80e1187e0c8c12680f71a6604f43ea880f04d205f413686a90d5e1f4440987fd210a34bc1a580c7047245ba063ca23143e07d41a0933f1a6e148c06092c10c7e1b5410f821b0552031c0cc81f6832f0b5c5a695bb01c230fc07b8f07116a3da20bfcb4d2b7605fc63f82e3032e08e45fd419781c20d040fa8c3f049a0c8c09a80f7027a1f4440f8d6b116a36220bfcb4d2b760b8c11c8bfb02fe08fc697417f83ea518c69b80e1187e0c8c09a834b0c8e05fc3e88e3082ff0d143a690850ffa207c10d824b03264d143be82c6826f045409b817f032e08e4573823f01c22be45a586ad06520a7c5a4913d2582185c59f86d50eba12944594197847208fca2887db119245bc0fa95ef215a427a0bfc13728c6045411c817f15ce08fc14f417f822a08fc09b94510fae1fdc3e887fd0156518c84781f51126550a09cd0a31d1904de08a823901c2321c11c813717822c1ca7081f501561f5c3fb8893047e31ea09bc2a7065208e426a874b0696093417b8ae7125e24cc0fa8341047e2d2414f861700d6030496093790c7e1b5459f81130552205440e90d3210e1e4ca7e84d7099604dc09c8daf02fa05fc2fc87630d56065a17bc24d0472255411f908e854f08e41538bc1160e07d417b95cb0f7d0a9e11c824d047e0a9c7d195cb03ea1f3414f42a785ee2b9c4978933054d1f36194874b026a1f64a2846958f9a204226ac0e10472321c11c82e305ae232c17b8ae7125e24cc58382a79696))))) (q (q (q (ReplayFast.packedGroup 6 0x16a441e87a710f61eac783888d20011eae3cc87330b521eac0e0929320011eae962821502a23d0c21b900120220f6c8e087ab201e08247df483da00220f4aab41e383c6529241ec88d25263c1c0e0804c8f5f049c7cd47998e6640043998fed0e62402c39590132abe39dca0b883d0f321ebc014953d0aea1e542d4868d24ae17bc3d581c103b23efc9e681811f9a3da41318051010a049c7cd88b502a2285a92bc7331fda1cc4805872b2026557c73b9417106e22e4a9e8795079e17a47fa925722ae3f3409382af1f35495e73b80530d1a505c41b887b08be3e6c1578fcd0b4a495c7df94d11cee559e0948f68a4af070c92b819caabf1ccc3ca85a92ab3400493cc3e924f1555e0a88f42a2af16948ab553d8e663fb4398900b0b520eb4aab527983da49e2a25d025075e40da2a0c7310e66402c2a0857f0e6654f23cad5590a83177c2ee8b7f0e6616047df872b0e6616042bf944b02f6159438d90131fda3efc01985410f2a4852a25c7330af6512caaf5367867e14549b393d0a4030194900555faab217742eb8cc4aab31cc4399857f0bba3fb42d4900b2aaf0ebc1de8e7724663fd2aaac3010606448c86682c4aaa3113c823554789c614f2aa1c44f200154f673b83bd1fd954e627f91a10a7954d6197876aaa5f13f429390d1212d521e288831f290d54a6459953aaa4f1b0ca4555238c8a0d9ca90c675113221caa8bc4f7148d5456255852eaa17540c1b05509865e547aa81d09f1061540674c817b1f8153fe1ad9194a9fb16ac1d154f7a2625662a7ac629252153ae18c8360893b143424e852aa9d30d1489054e1866a54828c6c05323194f3601793cca7630c8c9d854dd804e3f023f2c05f0fc943c603490f0a6830c849a0534386424d0a9fec4f527f953262548c84a43b0c7490e54c18dfe1232985c511261614aaa5dc33f067a0cec5e254b989522dfa9e3c37902e64f1aa5bc3290ebd52ce00b8100a9430c9c0a0521da43a05029fcc57f27f1527e2c48392a17b42f4999549b801e001405c52558b72158a74fc42724a939ae2548a9a83ff07fc3034e699cd20ec47354e7da03239f2744c511226939f673e8e891d3d522e1998770a6174c2c43654898a22521e19f9134a90b14bca41d13106c951ee0748100a8e714243b8547187e20ddc1c38562a8df0cfc45d5419810204c2a07c3bf203d230627b88c0a8034c0443753f980820e4281cc5110a59409e18e8140a033406481383b320713a261d88e88a0330ee41df9018a7c313cc64453db89e62f729ebc4f513fd4f4618f9598a1470cc4a73950d21454f1e2dc93c0a76f420454051998b06466431d539d8afa160414853898afe0e429c0c4f51939329636f86eb19494d8e24f8c94a6ab0cfc8935337893e340a995c4f709e62c9298bc6df16094bfe27b8acea5f313cc4e951218a224482965c25925954ba62a493e0a5bf18ac3178392a5970c4412d9578a5870cc4a868293052205c4a7352bd8a0e10a295dc54527a14a6627a84f709e62cba944c4f509ee2cea7fdd5091ff549ce3e9943ea4df40cc82183b91d2149762c2838aa4ab1614a43524b86120c0414b5239806e0a5a90bc0672505483e13e947aa3f71d5412b92549f6f05440774e5fa01a3edc0e281c91cbd3ede72b81c71f6d475e2c486c8998f12ac2548cc6a32b14940b3517789ea13cc648516f8662459e85894c10629451e2a885450d913f2e0ca8fcaa24f0c7c98b50eda10e4cca864c4ab1935430e1a092fea15b13d42798ce4a147053c01084dd01dd427e429852e916322c442e8466a11f127c2558d00a0fb54041b24f3d9e7a39bc06a8efe9f47003ca424f598c420ca49c04f3f823650fa78fc33f1e3741f4982426186b209823fad3390fea4c7a0ccc0b10c32066275dc36d1eb1086e0fa821a9d334ae49a386d30859391e2bd90ca9c6f162c3654e319a161ab46144daf82864e2269ac58b0da12d8e2c381908ec7005c12e92c2892b0b84a9342bf86b21d5419a94dc818f34d40638248829b0d64a3193790241031e69a876306b2148c06092c1048a0384117815d029a031c110c2bb05cd031e3b183591a6a091429180c1045e057496080e1044212540638b631b5d088615f82209b5f052450b4b638ec634d412292c106b2148c060822f02ba038406381e116c638c41108dae9c631d8c1ac8523018234d4122822f02ba4b0406382bf1b5f125419a814921963efc7838209201d2d8e0f6876325820d6429180c1045e05741d5822d042a07042d7854916c61c5422d848120163d0c7e6900d1fea0ed402b8599224d2d8e3b183590a460304117815d018e40042a6854b089e113404486572ba505363b18d35048a4b041ac8523018208bc0ae83ab0212197c07085af0daa031c3aa946326f2088424a8317029a05148528e310bbe36bc0ef81e90e6a1cbca38844f1f82391c71b8b629c8f3a4c71e8e871d223a6413383b5183538de040956d1b12306a718c6ef23aa456400e81209b5f1d8c9608d3501c20d6429180c1048a08bc0ae946304421254063814926f2285cab480090bbe1d8c9608d3501c20d6429180c1048a08bc0ae9463044212540638145029a4de438d865f045a07043aa91dd011a55a400b80ed09de100c1c3900107ce3f347f6900d1ed248e48054d8986763aea69ac15f018d090e00382429a67) (ReplayFast.packedGroup 6 0x26bc08240018dae0e54000866f1baa0dfc1568df9175a0fca156c37f1baa000433785a10dae012c71b83e71bd20ab46ab8d5d0ad61c742e18887110a20e445c95b310d63514adb8d46855b00046f486d71c161684025856b055a18321bfcdd5000238141bf8de88c1b19bc02589510b850dfe411856b0cde3364ac98a0b1c6e16841b8804b06fe230c6a18d5d1a8a1c74930924086ff15ac02595930a8a161c95b837f1aba383c6de91c5219e4fba1bfc56b0d221c742e188871072228cad0921506fe1acc3068d589a872dfc03f8a9a99b3139c36a84eb072a125c94e4ccda4fe0fca5d6c0391bb215ac2d0804b012637fc38e85c3110e221441c88b92b6621ac6c792ab1b3d28c63ac8755045a5672505c03907ce0b32000c0010dae382c7028e171bd22544abf8e110eaa42fc2b5804b2b26282c9548d79080e4ffc41b88391172221c43591751b5628c45d695651b812eb60e388251ac128c63ac8757001a00e48a88a2b9ac228a60e38dc09417564c011818c92a325443294001904600043388890800300042a288231c0a25442d086d70096564c32995570b86221c6ea88391186270e70d8de92b66365a461c043252d208e36b8e0a8003230c000882312a338dc6ea48d9aafe372a411c1710eae1d642b186d71c161d5402583710b421b5c3299557112219c44118a2b096a2712448d57f1c21000636b8587000238443388e0a80031b5c2c586530b0e15942d0804b0002381c2e18885117221ac21b8da302a235fa000c6d70b16194c2b285a106e2012cac985f70002376c6f085c30d22221c442887d117205ac43584371b6636746be822b29d9000636b88c30b16194c02580011a1e12d466246539c1606ee38e8e1a8003162c2b288c30dae012cac98e0b0bee16841b887550b86221445c889110d610dc000878d0d22369c6c0806911b21b8c66c8653175a0f9c10a8d5d037624060e38dbc91b333349ef83e71ab900062d085c3110e20e40008a2913864ffc25b84050899230e2d086d50dae0e541b8804b2b26139c2758df91bb212342b588c30b0e162c6fd8dff0ce217dc348871d0b86221c442887d117205ac514886b1b6e1d1495b8d9e918715ac02587590eae1d540b88563104655fc6fd48238ce217dc46c8a31141a1b7437192308daf4a0c1f28d5f0b020dc4ac987532afe1a3448088c30bda566c2c885a912a225646a985f71a86208c36b8de31c3238046df941702d6343c68886a7106d208e2b8856f1bc11b5e2fb84e7072a13ac2d4848d0b221d54702837108ba474c6918d251416211436b88229aa713ac2738395091a383c6fd8d5320d5350e94183e50b02357cabf95930d1a230c2f685a912a2350c3a987550c8a257667386151a3125663ab87530d91254602595931bbe37f47068e15005215c48e988411072465c3a78e13031e364a480cd430d1a55fc9418d5f0b02564c3ac87570ea605c42e985631202256432294a52ada257403f895092bb1d4c30a807f12b955b6483861511e152963ac87552b7d25663aa8a049203240403f8958a37337a48dc8e1aa5071a346a1844aa40719243288cd89abf564cac88d609aa71c7c22e8d009a87354cac984ed09c255fca5284308097350c02583ad0b1a55b26adc73d0981354eac984ed09c210ac9fd84289a870eb4ac9809082ff05ac0bf4bc5ab264ae25dfc71b0eae1d546ec8bbf2b62378a5dfc71b0e3a370cac78de08097012c1d6858d1bd1012e1bc8759062613b43ab84e7061a13843aa831102e20dbcae5856b077e354c92a8bf90ac616442d89283009601c403680670742351c16782371a86352c6af8d5b054608640b58bbf178a068432586e324054a0eae583bf075a3584ac992829aa7572c1dd83bf075a564cab992171aa555ce2c585870a8a15ac1b7830d06220a64942804b00e201cc0338d471a9635546ac8d5d1a861664ae38d5b0bee0864ae78d5f2b6a0b14ab955cf82d61a4415185432b9b1fbc0d0408fab26023aae5ce0b02e2160415055c78eb21d542d886850cc555ce3ab87550b6a55caadfc6631c1949563ac875706f24952addc4f5290d1836306800110f956e63ab87550b6e1c3aadbc043255556d63ab87550e6a56c2ad9c3b12481563e3ab87532b1d56c62da847d0e1d56be3919140ab5337843918dd8ab4315ac1df91c49bdb37ac38e8dec9c6f1d5c3a982850e7638daacac7570ea634d61428d34ab27077c6ea558f850a38daac4c7570eaa1c3c388845b053644e2ac3c6dd1c3944e689c915685431d643ab8379054155fe345957ea79300942b393c8ab03101c1c1557f8eb21d4caf1557388fa1c62ab8c5670ce21712ab7c6451c2d55b66f8955f9bd20ecc6b0555988fe4b1aaabc56b0ad23782a9ec58d08824acaa25c05f22954ff601d838ca65f4cbc55e862115494cbe30c861715514b162cc85c8a5270a0c369514b8b32452a92bc64711753d0e194861727f9225e1998501265d20f61a687868f5f0a1444b47ab8f561ebc74747998f3240da3d7d01d077a40ea3d5c7ab1d4e0ecc81547ab875e0edc7424799a08e0e54a2541d98f2a1ccc2d48731201607643cc95591ced1e661d683b71fea448c3d741d98e661e640ec8e770f4f0f8c92241d98e621ccc80587af0f321ccc0ec8ff50792448a0ecc73303b21e9c7e641d983b20aba3d3c7990e66)) (q (ReplayFast.packedGroup 6 0x22a518c37906fa4f9a508c4fd06ce28444e989bf06ee21bc3e9908728464fb40528609085a110c4fa944f11f128465088a3110de1f4c8439423080e4fb2518c4fd06cd28ae267852c881302b42044a29815a23e2508c377114604ec9508fec9147284429c88a294230ddc81248c38882230a505c50f0a55270e2f4808a918713fc46149598956127c5084951895627e2480c6a501e252a246cc7550a364292461c37b06ee4eac2158609014a541a451c3771bd214d48524891806a52b2435c5af0cfe470a411c3e90d1a17ca3dec595077615ac39092628f5f15142a786368ea303dc56746d783aa471a369c56d0b8d1a9e194861709ea1d82326c03b23211836019921489ab140426a45c38df612322c5c45f1b5506ee19587bd27d9063e1f1809080032f14000408f9452382a025c03924b5000630695cb0c1a00046fb95c71c2d00066fb8891000206ec0478d610b1620e444885670096564c18383111b8600a40c793ff0dae35b22c5c5930ce2159c0258171110e170c9f78db124aa162c6e8872321ea0f346e341bb8002023c2c988910ce2159c02595930376221c442883910f65654353864d1a9e35740c792411a824a4c6a2464dab2a20e444885670096564c32687511b6636f40c792411ace4a4c6c3464d912220e4aca804b0c9a159c6de86d30e9f085421946d39bc236040c7806d012e35d2326c8390d4a46e20ddc8910ace012c2e1871b2b1e0de4448804b0eb213b427384e102e206ec36987231c3a2fe4ada86651b6e4fbc3268bbe8da7357470c93ef0cca36f20ddc71b2b1e06ea000c08f0b26224433885670002012c6eb8d511b8a1b4c41c888727de170c6da871b0cca563c6f646d38096564c0c78d6f0f5e1b4c6f582832482363236bc405017e1f0c369408f800237c401c806707a2023a353d59309ce13ac2dc91ef00e6435c15c90fb21d20f34248464d9aaa0f34ab9460d800237c22bad197219e56ba032c06501150dfe3ac85a70eaa198a156c5b30cd900060008df6831f00b4ac040018096564c000837f1046165c156818f0c1a1c6c2ba918d22820b0c4428d45117200e42cb86a68aeb0ab40009593031e362c2ba81251b3915d615680012b26063c6c5927f0252353a156c8230b2e0dfc00084990dae0e540259557055a56a42e488851172481c6ce84990096564c6668b7e855b000424c88230b2e0dfc36b83950096564c2ba8b7f07e600e4156864d10fe1c8c44282c311721a9e90388251b0919362cb8d95070a20dc45c864c8aeb000424c837f0dae0e54025959316fe0fcc4358499072a139c275848f1722117c6cd437f8dae382c2ba800109320e543ab84e70eaa13ac1bf871b0e461c843068d5d1c32071c4668dbc8c1b162c4ac437f8b2e15d4000804b2b2618346a781c71b660dfcabf8ddf1bba48dc44288b923a6481c6f182af1b3918362cb86d7000212641ca857507e61d5c3a9860d1a6a55fc00084990b2e1b5c1ca857507e6012c3aa86a71c1e35640e3940d199636ec1bf86451c191a9e00084990dae15d41ca83f30b2e1a9c3a789011ab91d3e02587531992185ca068d608d4f00041bf8d6100961a9c7099237110e20e49e484371aea4a8c6c046a78b2e503433786711462385a306cd4d2afe071c6e58db10c1a3744a06866f0ce228c46e6460d8096564c27684e10b164aa42188d6d080e32e22bac575012637522bac0010dae15d46e482ad1b2221ac0928da08aeb000401c804b2b26165caab85751bc21834326d207104a369a306c04b108220e43a78d951ba20ab6ac982ac8aeb193430685750d4e012c2cb8001240e210441c9593055a270a353c0010096165c9038845111213ac1ca84e70932042424787230eae0c343aa8311058a1c642d78dcd246e23622bac60d00021c8caab80392b2615d44128d9a8aeb165c01c80010096564c3ac87550d4e21ac2ba82ad1b0a0e1441c88870b8648dc33790c71b4921ae01c95931049183643580010dae1832353c8251b391836391860d09ce0e5424c84eb091a018c6d4845d0d4d21ae273839500021264275848d0e461b5c22f86a78e7e3402326c0650c1b00e4ac9808a8aeb55fc6d1437f8d0a28c2000cdd51c0a38dc70d80011c3a381436b804b0e6a0dfc306857510d636422bacddb0aea19946dc805f0b4a05ac1b887530eaa490441b887b1172228c8ab85af08b63824389829b034219443268d170d4e3462306c7350cca18346e046658eae1d542db82b90e21183633781931c6e555c2cb87350096564c3aa886b1416455c22d8713053625448da81c70cca230cad98839110e18341f384bc918749ec6a74665a4f635121bfce050e6a1b5c02587590eae1d54435837f0b2e28ac387871108b6120414d82b9175a017c46191570cca211c10a95cc975b36cc6c38d992482172e02e85ca945716dc6e085af0b6e381471b804b0dae1cd4435837f0eaa230c14d871308b6282c8ab48c39c0a38dc4a888c29417282c420495194161f9a461c05f1c0a38dcaab8597009606844a888c3110e282e41c89c292a3192470b48c38eaa18341f392031c2d0dfe3aa8ddb1b22490441b887b1172228c2c885b70b5e36e4704805f22ae116c1bf871291471d5c3aa870f0e22116c15c91571b7121aeac982830311183651585c686ff0a6c0d086510c92344a156c0390506) (q (ReplayFast.packedGroup 6 0xdde3cd8760801b154c4f781610aa627bc00684ff0ac211141bb837b115a10aa00dc36d1cbd00363ae849b0ab2154c4f7800d003602ec51486728ab31d742a989ef0c66003400d85370a6602ec46f89410ab2152c31d8621015e35cc852449b9246126c4f1475d8aa627244f746738c6614ec3198d710a6e14cc85245538aa619cc3ae84f31276267a3aec6730aa618fc3ae851128de22ec296899f130a21b44d581f710ae030c97e401f803e003400d83350a1254dc08295e48aa7154c11e856092771d74339863f25f251ba485c509020a053a3aec5610eba270c339893b001a006c4858f25017604ec4d9490b8ac21d7448589c3137219cc4f380ad1289274e7fc8fe707623fba4e1c50f0ac21d7433989e7137f13cca41852c930b0cfc1a1898493571d3431f886d10de421442b877b0eea0bec19f899f13560feca0e8438936726e44a2c15f128926661a188ba931b35449d845538ac21d742ac85530cd919ce2b0837b06ee19cc49d867f257924ee34285608ce715843398a1091e3404c806871d202915862b0959f0eaa23c424c863f0a4626344f7893b1b2a359c4cc8967889a413249dc52f10de421c6c8893b0a0a259c5d6894092cf1a9c4b3498dab3e2634478493b8a5e21bc3e9893b287e274a49dc93b136624522b0d59f1b2215642a585610c6d26ce49d8619124526664ef8a2d0c32278a4c6c5371b212456a90852e920f0bbc9a548f1922a24a431989ef093623c49cb890691e323c42828d912b3d24b631989ef0a2228120ccc327033123c6319844d11e124562ac85530cc618cc3aa88f1089a148c6ca48f18c6627bc2a9854b06f20ddcacf80151b3a0fbc1f685ed03de4002472c61925b515862828634802b1d74292801f002a0d646c8856128c64de40a6815f11ca1414226801b001a02ec49489eb11e2044c4c648f19dc628a44e948e586b23644278856128c6148c8979379003e00540a6883d0daa057c0ae80c311e2126c4cc8a13018618fc47248f18c7e24b448a88e58a1a127c08985290f57487c4364561934e15844a3852502ce1d743d585230eaa14946ca844d137e1cc62a98379002a00341bb947f13860fba2b0c01f002a15843988d9109e2251c24c8a0b10de421c43987bb232a149425c814d0eaa148c6ca8d6706b21d74292837906ee0574061844d07e201dc06e88f1120e23949a54995863e4d2a2b0c35926f2518c3ae8a0d136626543ae849f0a1a364427885610a5621e43d194cd1aba0c7451694e11275369618c94cc9b4713dc6cd4d9f85b64dd24fcc49f2265239618e831f0632237c483953711c9259e24d893a92230ee473d47318e624b023aec75d0ac2367ca70891106b650a44fc84ab12ce27fa6d0d27310dd367ea7f8910928f0d649bc49119b2213c42918d9f11f2152c00a800d134e44bc11e818d21ee1a0c045836d02be397c4888265128d367e11f89a68ebb007c00a801b0a4650a41ac814d0eb936763d589be9b3714a46ccd0d52761365628390a49b2703dc0974d918eaa56b26c7c62f26693636346844e9b1710c4345842a8237046ca284d87a6121ca26b6c33f1ad9361639b873b1ce1360619a814e9aff063414a4d7d8a0a4aba6bac6c306660a4a6b7ce6907720efc7f24d6d86323c6a6b3c7530a12429209fd0a9027d259e4b389a72a06443a6afd025080e3c926aec31f2999355612b82d1068e0b126a9d43f1aa343542974bbfa9ee50b25d6c49b13fd28464ff849b1251273619f9120923b1a1406048a3a5fa215c3e840d98212048c0ae80c301b118ce4518bad0c65228e31988a30d1a24724e4c5010ea62efa319c633139218cc4e2c50124b124667e984371e7123b618e907e91b31404461c51b0a7918ce47688d90f5624644e2851b0a7a13fc2ac854b0c6627fc8b088c3124527163aa8a1091b3140c46c48ed92321eac47685590aa6198c4e2912b146d271647688c30ab2154c33181612256251248cc7ab123123b62ac85530cc6152c4768633088227144e686451c2e2842476ca110ab2154c33188ed08822714ab789cc91db15642a9866311da246651688c302c224ea476d56f146e279c30a8e1091470ddc1bc88a307da35444768a110ea614e446c816302c2246449d894526e22502476c37706f2228c1f688ed13931d4c50848ed86ee0de445183ed08820fcc00d813b27e2126c4f18907015a35e450848a38f560de400a800d123a28444518df11c0a382c04688ed1ac201fc8c6491d8f56496428085031392126c48e4d5186f20ddc22383ec9a9f1b443a449df8c2e18844ef4d4d8a32123a6a3c5010a3214f2518c4651dc91eae51887aa9a8b427c4634d43803e00340824d41a0320edc1e083bd203534d61d783b51cfd1eae1bb83790f5534061dd8e8a94230dec1be8d008f330de41be94c08937284424d8bc50f32228c1bc8e05075e37c23ccc37906f60ddc1be87991a0314e429a84ee99b30efcac54a31875a336224dc49b13dd129e85e943e8937126c43787d328a223e224dca1109fa14bc2968499094e126c285851113f227ac5188a0499b30054006808c999b21bc2974bf9847a059a508ca11118627ba5e2c53b0a6614dc6fb90a4977f147485248c3801a04ec00d89bf118602ec4e988f9177e02b42238f24977f23e449789f4975b0de400a800d06ee111c1f783ed0bce) (ReplayFast.packedGroup 6 0x13c5c082db0c8a192caa48c5880d337540008dad00d207140e48dc1107e3582034c19f1c2e00bc6f883a51c0a0ed46ea875500d219946e095890a8a076c389829b0576162c89c41db805e37c40cf8e17074a38141da859708b60ba48ab4069876a165c0008dad0ada1c6c39785c91c36221c44287df11724f3490384371b2e36ac6c180e5057601a43f281211b82116c41f93df1ac1067e0178df1074a38141da85971baa00046d6875709ce1d54275819f1b8216cc0ed88cd057220fc39787191ac2386c22d81c927be466c43f419f876a00046d6856d038a017c0cf8e1d27aa466c8d7419f80be00046d681c5076a165c2b685af2b121c6c962819f110a0a6c45c8928874b0e943f48d60874b37540ed87350cca3704027802f1be2165c1dc95890a8a16bc70b8df705d24a2c9ef42e9800236b43ac8753108a2224369866f0ce218d470841db809e00bc6f88dd509ce13ac70e87e91ac20ee40ed8dab092e119443a8b8103aa37020edc02f1be21fa46b083b9000236b470e804f0b2e15b42de837102d21d4c3aa81db1b820ea48ba871b0ca60ba414d83a5236a44e470887ef0dba1b642a1860f19b50ea61dc8053000236b40138597110a222443d88b90f5a10cc9ef808508b6032c8788d8285d300bc6f883b90eaa0ea417491390dba3182174c5bd0ca61c6c1dc80011b5a009c2cb856d06e205a43a986e10db64f7c42088450fbe21f444481810c1e1b4c1318e110cde0ba21d4c7530eaa336c36f8c5e874b1d5c3a985830d91076e0008dad0ada00bc6f88dd50eaa0adc0ea83b90b2e2e245b486eb0dbe46749ef404f9baa00046d681c90e6100be3a88dd503b63814027802f1c1616ac8c791b325da36ac6cb81ef02463582017cdf71baa076c702804f000236b42b683a51b2e00bc3ef8887130a3874ae38e170b8a107c1d48d788b8b16540008dad0ada16f43ac875327c6194c2e295710cde493c70843a9800236b420e8944874b00046d6804f03b6381495a85851c2218cc0278791083e37da017c0011b5a00bc3ab875303024f341318e1b0e7645b2027c1db1c0a261470e8dd51bd20ea43f48d611bee4a34705804f074a36aa027c7a90b2a00046d685790066013c29d80850246365c260871b0b92221c41c87df070606040578263116a35e23d4c595000236b42bc80330ea61ea43d687df11120604a0585c904c6386c38d863c8fd346b46ea43a99bd237541d48e0b077e1cc68d68d608753076c7028dd51bee14ec6ad41db930a3874273830d062213ac24c81db1bd20ea46d5849108c243346e082cf054631641dd83bd1c1642846b043a983b6261470e83a9252a382a1d4c0011b5a37a40198dd50eae1d4c2ca8721077615d416191411c36365c443828701ca46f401e8d2d0e61076e4c281db0b7216ac70587e907520f046b086cd8076450a1d4c98503b616e42d587e91b821b341d48d608fd3387470587211b821264273830d062213ac6d58491059e11841518c79024a260439f41db8932261470e80011b5a139c275899b1c1615b40ed93d5110a21ec4cf8dab09221fa48668dc0933f26144cd81db1baa0ea46b086cd22323702366c0011b5a3874705856d27aa221c3ef80270302098c442887b0b2a12646ea80510252484c6cb829b25360114366873f02be0b9a1d4c07123fd076e4c28e1d1336382c39085950932375427384eb078235846fb8067245e4f4c14c83a91c2e38446c184912ae2076c4428dc110f6086402b819c93371d643ab857f22b243ea4c2c5b5130a48cc6b04985a24636ac6ea95b5024e38124c0d29b1b2d25663ab87552af5254600681730eb21d5c1da83af1c1637a42d6857f0ac522360008dad076a0ebc6fb8e0b1bd222349e98d79128b082470849298b5e1d5c3aa90bb0e32116c1cc83b503b2382a3ccc5450e1d1d466ea800d038200046d687590eae139c27580911ac207240e18e0b1b8205cc88d85ad1b56158c2bf8de91bee4a343468e050aba0ef470e849108c23302398ce11000236b4319c2091af115861878305051d15762f985a90a8217ba2a9c17b041d152e3a88b6086fb2e4c24f8b9086f30cfca17401f863a533200ac6dd2649003600689ef178a18ca006c9451252261400f8525001a12641bc89510ac2350c1be854b27ae0054a448a048a970c7c18c898086fb0cd41be401f801a0de44a88015140a2614198854b0a12007c3b88609265a27d22a5c985001a254400a8a0513fe4f5ca43437d8a12359c00f8771029e1484a40873086f300341bc89510d4a261400a86c313fe28149eb851121ce54ea1bcc00d093e0de46b3852113d50de61be86a506f10df6006854b0aba256436585211acd0de600a8985001a12641bc837d093e154c4c08a3714260c64288833f06c220a484293250daa457a2a9c015130a003424c84f52a76231c46488530f463574296850b0a22154c3cc899a801b0034a4289a6930b00344d3401f866a547c00f49458a4a003487749418c124cd249dc51b0f0524b618e959892470d4c3c448f98a4644ba46fc2d1222522b6288931e8ebb12ac4c64673868a495a006c15f125223e40b189ef09ee003443787d3271500360b189ef001a14b4297850b093244bc4964561893236722acd545038607247f045538a22143450a449ba06e413c21b8f4a86f70d1432880cb25d5)))) (q (q (ReplayFast.packedGroup 6 0x36ec3a98339067e42c41998365105220bc842889912fe250c09bc13705cd25fe1ad8dbf1a8625fa09bc98301820aec09b494382e23c1c7df80ab041224dca3289429b870d3c1674a2f9b860c741b18829210a25b45178f4712e5370e4d88f4712c53706a2b951a9b7f245c49b91071285276e1aa835113b536f618e89509b77225c4c74db98ea6333a4edc31d06c620a441590850fa6546c4b289db13c2262499f89e49b6f05cc0b8801a8a871ac435585429b6b1f4c43789ea924b24944fd84fd130a23d26d9d3570a79050663095a7028136c6a3b822f23b536a6a24886688630b4c2184da78cda1a3a4b6c5db25de25b2480c17702e20a44480828e82370cec08d4d9d8a3650c26cac51b26e5352e0e28d4a9b23434424e4d8389ea54ea6c0cea71f52048c7c14d73970a059a38bc5050e2d35c639a92c09acf13d46b0c83110a60d9a6adc0ab02792fde3aa8359216125de5fb89769a870c6c05589509a5b14246c04cdb86c24c24393490b801600744854a1b943625f43568a20999f0d2c19790b0998312dca894bf781ee24924c1c55b0aaa1e1c5fb878292ff260c4bf49bb8c2e24fa4c1c5db1305263e0b18977131e26ec4d18161128e27ec49289b91401263e0b0898e942b1bac84c498f937627ec4928977003a002c07f89a31372280427e929f0fa620ac009801d28c64b040a68a151aba263a50ac0f70aaa004c7b4873521d228525fbc3570ccd26ee5fb801d0016041425b801312ee26ec04688f5010205844928bc501ee02ac70f4bf782c22fdc4924c79815e247a5fbc8f5003a002c07f897717ee03dc7b44c59888214f25fbcc5917ee318605689ce97ef15340058c590726156c0098019080648a45e28c6101ee3b3470f81271d7e14043a9801d0abe147429e84ef088e11642428bf698c303dc0058013011a387c04089ba98b32f1428085550a9a002c0098bad0a3a14f4220808d21f60e440558bf781ee3b3470f8ec91d8e47f40f5807f231a3b3a5e2c00b003202e25d6c50128621114317931a97233754858477d86461df25c4c17302e2397c0f8890e970f002c00e817702e255f25c2c753066a42c24f3c9e706c92e06055890e96db18945b6878909b6139486c83050c0d2db6180830b21b2137c30349c38cca445a383c70713852da62d592048863068c88943db889a113c1ed8430946f3e5c7b081231cd928b606e93910a5928a669a8e788177003c00280ba9147228ca104a159eae3e0c22f8f76942707f4a7a4a11905e0d92506d39101b9281624f852a930326043c349ff88ae046424849f5802e004400649ef8e0e1c041d249eb893e50aa4f3d1310a55278e19f930520f624b24efd5690012450a4e4c31f262904fe18e813f1259226e44d80de9387147c3c149b9867e26ce18c84fd0ef926ae199876c934f146c280878713021e224cfc6ad2a51266e06388fc81671db426d87872162194a026c09501aa02cc0264985a8ae4e2a4c0c5af21b217ec08349598df250ca4a8c0f728ae04f24a6c06d21f9251606b9073028124a621680471f81233625b85e30e7d22ae1c480b70855223684d8d5c860f0c443a9830700020a3c368428b807e0a2c9be48898e2a47ec387487580823a7c1c985890ee1211e2fe809b0805003600692c2908b0034a8647ef801a428a3f4c00d22cd1f96006916e8f5b0034a7347a9801a574a153c00d054d1d4600695de836b00340da4731801a47e236dc00d24d51b6600694d48da70034a0d4665801a51b2329c00d23a918ce00694388c1b00349ee45c9801a51320e8c00d03a1171600694448b3b00349d7458b801a4eea2b1c00d274d150600693c088670034970440f801a45421d4c00d081d041e0068106874b00342b14021801a00821bbd0fb0a9e100a186c51f0dee1e0a174c2d522250b362ca856922b90ae627a851106ed0ab63ac875505590776022938883b7086402b914a833f2fdc4154069a1da20aa02ec4fd2439013e2cb86d2805f1d440278e0b005e37c46ea84e709d6017403487330e7a076c2468e0505d20edc1d78d611bd207bc01d82cc80d301740278e0b005e37c46ea84e709d60ae42d48959033e0aec247806903b90ae60278e0b005e375427384eb057212349468df683bb4bb40ee42e99b5638741868311076e25446b08dc1059e07bc1518b6c857301740178df1097a38141db888d1ac107768c4955e833f1d5c3aa85a90e1d01760278e0b005e37c46ea875500ba116c0ed819f1b820774adc8b892b0e2e1a0cfcdd5009e382c0f5819e83b71ccc39e8e1d08ba38120cfc00d009e382c0ed8e170b4e017422d802f1be200046d687590eae1d544a68b890ac615942bf8de9033e1f9c8da829b0dd61c6470e41db809e382c3aa8069171219146fb868d170901a60278e0b03d6375202ec04f1c1600bc6f88dd500d2076c70b859d00ba211c3f782b91b82017c0ce81eb0eaa19445c442b989ce13ac88d8497091e1cd4332405da2ae0e646e0805d223636aa0edc00d00d2013c705802f1be237540008dad0eb21d5c27384eb0b4e07ac4a688ab0ac6386c2b2857f1bd24a046cb819f1082455c6e0911b2402125c2a08664833f20e43064069809e382c6ea81eb1701013e0178df106e237540008dad02d2139c3aa84eb0ada0e9470283b5033e385c0348e1d091a11743908cd1199e) (ReplayFast.packedGroup 6 0x2e044378873210e1eec3b0808b00fe187c1048e5c843f03fca14801d803a04de05e89fa803b04dc2af8525003a0dac4d8815f043e24da00ec8e9003a236a1b5c0ff06aa02f409b88e30abe14942ad854d11fa09241b5815f216218d410f89bb1c2123f607f8239136e14447a148e38abe04dc5fb836b136223862878f428abf1b2c09b45559ac20d9209bc99b017a04dc0b08925122e26c4474944f136904de07f80bd0aaa1534005801306da0dac11c8165011604dc2f68db7171223844ad944f12ad04de5c3898e81ff002c0098019026e157c07f88e912c626b40b08917017202ac06980cb1d7903fe005801906d20dac0af8163216202e449880ff11f9157e09b89010abe238c489815f12c5240605e800b003224144da836906d6057c85880b901fe24fa471c1370abe238c47488db82be236a471c8e306da2d92471c1370026006412280d3145e032c06086851e95157e09b801d0a4a087e0058019027602e40b3836906d642c407fc0ab1af1007609d800b003a23a41b6836906d6240485880ff11c603dc6cb4137843e04dc05e86cb12e1087e05e831b067a0d8c41487fd03ea553410f86cb026d087e4829455146904de05e896112de25a488788290ffa07d419e88fd01c20d6c009801901a604dc8468a2506b22fdc8ed821f066e18fc2af9477172208824b7c16112492586492816114411b2ea418b808abf02f418d854d001605d4009855f003205844b987550a461f94069815d17221b2c4b0813714363d024b0c4f51702143c4379135210e0cf46c189610d5a25ba5c8c013003a05324b9c973144a2e166b3910e970313d41b34b6586d20dac5c84a2f936e156c2aa80130032258c33680d301964c8a500c4f9067e272205ec0bd11e90a9e19782a68ee314143b848d18dba4c1425288d093ff01cc917404f8772013a4fac6f304be0b22459c4f50d5a22cc41a49e5866a51ca4f0c57d0af61da24edc009000a04824ecc32928a5275e5b28ad917562e8c4e7cdb52761268e6cc83668ea30b543a843078eae0c1a455c507115500562888014933b0edc69a49938b2655c24c4c67b1c8d260629089fe91bf00244fa4823868e237a189c1ed10450c2e1858312908f106c423497d800235224bac0011b5909fe13f8145020525b601a95a492cb1b7caa445c9869e17223e1c3310f851d461a7875092bf0c646c441bd800206f236cc001241d0c4e18986d8929f147c4f787869293147c197834d121d247e12f86a2921f2604897490b869a4de242dc4f5173120ce19e84c3098e10f4403885b05e620ca46bc1611359230619f81ba867313ec90e429d849a316a10bc33b0283143c89a4137819625a205ec00b003204dc05c814917ee05040058019026e02e45c28369053a002c00c813701722e1419c80bd0f76536a05ec00b003204dc05c8b850672029410b80bd11ae18de3d1942e817b002c00c8137017202f40a4951f12d9085ead589728283002c00c8137042e02e209bc1371b7205041aa8d72828336e40a08137048a067e0cf951e8693032c460429d826e26b44db829d211a2e141aa8962853b4e5c48b41419b7205020cfc33502cd05060cf81410ab605cc0b8829d066a34b41a481f122e20a1c4854349a7ee4cd214ec13702cd067e0cf8141026e0924120829d285225d41a4899d123e13dc4c2434984820d54124817302ea13cc1a486370d0a08dc06180db0f7621cc1b3463782e605c47138ef31f810d264a5894f067e257a14ec241042f0d545c2419f826e002c009801d003227640578753199e04dc070897d02ce26b42848b85066a34b41a88355067203c4a17899312d220ac12681f521a6203462d83491411050609b81730016004c00e8077245225240a0821701c225f407f80af170a0ce41b489ad06a2054c1aa8edd1de235ac6b4942f132625a414e819e842f04dc27980af01be1eec4178873121e2e1419c836906b250bc81c89b6828305044ba8b8506aa0d644b2908d13c9050609b89d70282002c009922900ee156c2a682170c6e037c3dc87bb0fa621cc4d195150a120cd44f095271215085e09b8173047e08ec0b3899d12ca2e1418d8351067a054c1ac898913ca3b74778942f05460a7410b8828929334b44a449a393ae247c27b94a0929304dc487cdb902cd05060058013245201dc09b91e7134634b44ba89cf121e254c4a484f7064605024e7c00b002648a43a98ccf02e605c41248ef11dda0714780868d1df9268e0bb817123e5253e4a9894b129e257c18d84f31d11260e280853c826f058409b497f8c324b3209bc163026e268a4bacc6118f104de09b8dbb0a0215342af89750c5e547c4bbc76906661b3a4bac137178a25fc11d83651056434c3e9850112ea0ccc86c8609139e546c48980af26fd25d64bb891f1a8625d24bbc01d001603fc05789771dad25fe6dd8bc506b605d44c18b8112fe3c1a4c1c1730016004c0b889831f9a3efc0e1808b1ced260e6dd835b02ea25fe3a982ed05d6250e199945a900311649684137978a36ec3a98983026e200418b8363105220bc78390851132250c0559307126d20061ad800b02ea004c0bb8bf7062a20046df835502ae276c5178a170882023209bc75302ea05dc1b28829210a04dc5fb831506aa25b4500413786ca20a4842851d06b636ec199813712fd260e28e8bc506b6)) (q (ReplayFast.packedGroup 6 0xdce971907b29990dc66d0943c86df16d449e42f585ea0dbc09d887486df25bc4b4890305ea11c427b813507860dd41b8837324da0dbc7018def078e130448584b892df143c238496992d2280a484c5890715240e4b48471120624224b4c4710a220bd427b837506e64eb4437852c92b718aca9a493da1d20eac03691da8df31be43db84e30d46460c8bf86590caa10cc17181768d47097c9f240b38ea64abca1283330d86137426d862b0c4a02cc2b183090d461e0c32c84328de31bec3788176927307ec319492788aa535a489c65516d90bd61e182f513d9217e27180ee90b3145440b484b8a4215340ae4809a14e0a7217ac927109624e44fe82f510be363c4f9815f10b2269217ac8090a221d3419f91350a5a0bd448949399406212c15f89fc9227244c437492b8d3205da48dc0b5016e0082484c4ab13ed240e24f8a03121627a247dc61713b1212e47d8a03109612ac4fb884b093e057c1ac84f50a1e518c9bc899113520cec18f913491f7057cadd89a48e0f196438348f7867644ca477c3590e16554a473c457023203ec8fb48758786059a42fc3c313da13cc4e8484b924e11c40af94851349212627a8d9110690dbe1b7837506e6379c6f2926c9013057c4d247cf8a4621da238c3c313d9102e19a850910ea34b40229383072616144f244098e761db21e1c95b0786102c4de43c3878612b4204840b13a211c422288f706de0dc4477447187861c6c4f985bf08e20dbc1b890572076472481544718a760dbc1b89037204a4724825443b8d7607421e1c40913a211c41e1840b0a3a27dc2598161137a23dc3e789fd08760d6442489e8887723dc20589bd0a3a27a45018927026a13f4404898b06a210ea3e7c40b137a1474a8f82f70602167421dc9e91406145421d447187861474204943113a10f0e4f983c312062164484895911ce14741ba837106e60d644a38789257e23ec31f86d50a26044c21c885f08e10f0e4f981610786216428e840b0f9e271c4cb8a3306a2212489e8a0e8f9f14742058a0306b2251c4ac89911092261a1e1c8590676102c1e189c7127a02043e743c38676102c1b883730786246c4e5831d128e0d744e080c11052144c31f885708710f0e19d83c31096251c501484b810224ac3e7c31d06ba20bc3dd80ab01bd0f0e04084a302260f0c09887cf10952126289843b86ea0dc41b984a30786212442b885d087654642344921874643f42a28005071d0a662da829891ff0e341c58005250910260b08927081223da1e1c36f06e202041e148efa04a40dc04092431d3920263a6837506e6145440492e491bb515ca1f446786ae1cc2205c467088e102c4ad88ff0882277420481611271102e233844112b62484477836f02c22374058861909f6102c42a87db204d2486233844112de2484233844106de0dc40b080bf015e25a2490c161124125be233844106de0dc409d80bf015625a678c83c51e1d257e089895e90b30cfc42c44678a3a119c4c1896913f9258e0f581e907ed119e4b4895b093212dc258896311ee27dc233833f12de27a2233c95b063a0dd41b889fd140627a428d83590e621e1c19986d512f202ac07b813d0fa22174289846692df0dd41b885150dba4b64982496991ee258ca2f895a92c3095c9a24859a60e21644b0496382c2249a4b0c51706e20dcc322843892b7058c4d2440986de0dcca8d84fb0811255ea4d93a091ff111c47f495389fe31624a7c3530e61252e19691549067032c19e850f106644d41b382f3267a21b24a4c50f105220c442b8853087a131c294493f83ee482249bc5c502b924c60708ab88f9701fc09887cb01bd24962559484922f14bc9c8861e86f722ec263837a92270dcc1ba87c08f9b03dca9846439c6234220e6c03d0f9a040202ac5c100fe4c0c33b813101ba073c0e687290e4e17dc32180550aee573a487c8990fe21eec2e0807f0c3e4c0c10481ce91770d1432888ba920b0cf489a490189e640e247ec31b291123d60fa95d490ef0d34197850510ed23a67ee82a31f51238e60b80f7163d236e2d492790f2a0c4a0ebc1d72ac1235e348871f24d117f60f09274854f160c2fe81768017002c15348778016243a3f7c00b12911eb6005894e8f53002c4e14751801627ba398c00b134d0a8600582a08da7002ca38466580161fba329c00b1a6518d600587ac8c67002c3d445c980161d420dac00b0369171600587308b3b002c369458b801619922b1c00b0ca5157e00586328ab7002c2e441d1801607422acc00b0b891536005859c8a83002c2c544338016158a1d4c00b0a810e96005843286d7002c43b421f80160ea2083c00b020d05de00583a48043002c010405b80b646da0bac51921d105ce7dc81731fbe070c75441738392071473241378d124cd207fc61709ea422205ec0b129e250fa00ecfcd1f7e070c73b4019a01a3f340e28fbe80271564aa28fbb038e3f1a005c8f50032087c09b80bd12de002c3658a248017002c00980ff003a08ec04580bd12de0d5409b823d02e605d40bb93d1067e145c4148831210a214c992877b17021b5431f895301c208dc03f81511cee0b3c17241718a3212cca18401981fe007411e823b129623a40058013003205c448b80b90156022c03f8e2e82e303fc00e823d11ae04dc07f801d047a0ca411d894b11d2002c009817109ea) (q (ReplayFast.packedGroup 6 0x4b42501c007020a34b24e8c4ab1a2d270603391be92a313cc67342a5832a0a92451c52f095634a244ec58b283d1fb6008800502091f360918f688cbb104c2264429802e039c95842f382be0982132d08f19f909864da865d04c209941798d8f2a3e0ccc18b8aad192a2ccc682833f0fda0d72179c501088a147429e862f1b1e1da4a8f8305060245f43c3952d0f9a19641b7869702ee0dac25e89e1085210b41f883ff264e022405c42658cba227455682611406099455689ef017e3c9455689b513de1404223895105e6228a4a8c9b506661a2c86c42f393de2544a8d84fb0fae1eec06f82f3067e02043be8c1892a328bc5a38b21067e5444483426599162c4c132943f0fae1eeca09823b16e9228e5178c1f12a22c9a44ecaad04c2280c4f780bf136a19746ca8501258203041b786590caa1a1446c87cd0cfe1da434b836b097a05dc4f083f1048207a477e47cda5821674396862b24a109966458b13179613ec132466b8362370a179c90719a109861798c950cba26d455682611a4a0cfc28b8a0306362d04055866b1a465474a17954b18ee20a44178bf106a242143dd932512a2037c36a8c3500fe10c45cf466b912e1f3461a42f394063254130866b063a2702130c9b505e6280c1308333062e32545568b3306ca1fb641587d3015626dc09e42f399fe0bcc5568a030fda227459388ed19d522766e0866b8cd627423f6ccdd0cba146c179824526da18fc1b2882f0bf322644fd44678f76504a179c2f3155a328c645865d136a05845898467194e191430c943f113a19d2233c161162613ec0568467062e17e4a1042f397962ab46458ca30cba26d43f68ca70c8e145c06595d505e6228c0b08b129407058432e47ed857e0664589465d940633f2001c0030fd9158e32e8b6d26e6136ca0f86f50dde158c171c43305c5280e0b389b51466363c50145638ac6447a519ca33192a144451a852d10f21e8c1bc4a3589e63372519c167136a0afc682494192824ea2517c31d06322bda515c0c125820bdc5154a0f818228ac9604a039406283a513c4f720f1280e67f8a2714060c6c4e04a2b8dde06d242ac31b09e602bc30c8a2f287a133c20688550f461fec5154a2f863621bc43c90d30f4628ae51282f9285d289e55689b514064e946518ca7272a2c4c51393630a5d289e43988990c8a250433a4a25815e18641084a218c9245ca50dc69d01da1162507c0c71559280e0b382bf136927f62db871893f7186433a48db8a9248fa2aec7430e92236c2ae46a189de1a8422c49f788264b2a4f9c4f50a5a434499944d796864c5c5a342ff89ae0bfa1edc3db085d27be05780ab164d26d64da8d0293db024472f49e98bca1d024dac09d136a2ab40b0836510561f4ca288b3293bb159c8a549d98ade229635b88a5104127462ed8b4693971d5c88a49c78f2e150a4e1c08101b9270683f8d0485eb162c960405585ea01522a1c2f50a85259617a89648c230bd4308479785ea1e5a43ec2f510f9208617a88208f1b0bd43c6400385ea000a3c7c2f50f1d2136223884c936b26d464a49bda936477a4ddc4b7210526de07b8c26936b058c04e49b186aa0572483c08101bd230e27f8441109b12dc46146158c2a13e4998884d10a242144628907260d26b61f685b528fd26a629d8ea6934f14ec815409d813a33f24d2c25d0b89266e27a88fa813b340c365809c920b143c482409d813a32524cbc621015e2314463885110a628ac2064991868242623bac64f0eea168421c498fa71a0cc412b82d5263a4ca446f86350b8a195a4bcc649106525c619e81f529bd1f2e7db85c4813b2ab404e8d1f0f96031c291912f02be50a431f8b3f17de032c27e832b01c230cc94f80f70fa21f543fe8813101e25c468e86ad04da0bf45134971a5821b54a148bef28c608fc63a8b9d12df093486147cb813a2ab4063809d1a4208f404e8d1f17de057c5568b3f01c230cc27e929f0fa21ff40fa8934813b1f2c04e896f2852143c4b840ff865203fa4b7c7cb155a25bc0af897892df08f404ec7cb12de057c04e498ba1a2545204ec98b013a263c4c88be2931f2d0c5a0951510de421c353409d93164b0436a809d131e13d44cb8139184d265e61b850f211e366a4c7cb4315ee22ce25588b2813b4b04291912f0cb2262c1a5832d11120c3c1968523225e195404e820123b6001c7d182d1047e3282444d4931111262e0af898b11c22d04556834917e1262e5f18aad28c601ac060898b0a4620f436a898f13230d24556498f960a2bdc12680cb131e08fc568498f80fe430c06e87a11035262e16f823f0d0a262c1a48d7b16b9262e5728b051f962b424b7c96f0f95261e255939892f325c42888b47289e34924b7c15f155a25bc2888aad09ea14b443787d328a213d445d8ae492df2fd41a48b46927b14449ca47cb955a25bc49e8979155a143c3e58c3902be2d1427b93371b351f2e291883d227603040da879505be1b1411c815f045e1d245d08b4523b6126405581090f9525e6693951510de1f4c0af939b168924f60af893c92df2ab40af8d2b0a2225ba4b9c4f7117524f649e8aac92e33d0c67f496fa72a2d124b4c257260124f65a2834917e5240e32b802090eb194497848358dea24ea238c621017903ae07584708f371e6c41a447180de04821e1c32d04ae0b44a004375863e) (ReplayFast.packedGroup 6 0x57c52744a7a666231c429815f2a2a129a4cbc4f30a2219cc296886f210e265c9af939502be2d4a4cbd333157921d60c384f3057a21d46b08dd112162f1c60289971aa5374615e818710ea35846c184ab25aa300a6c1c4f30a5e21bc3e9908727164ccc0af8aec9ac3366c5364bc7830e21d43b988bb057a057c28892d5272a2bb245dcbc714d921d66b0818710ea0af448588bb02be4d7c1a48b5a9ac3061c43a82bd12160dec45dc8bb1b362b126a1c52f10de1f4ca1f876f149d2fc60658bf090eb21d4600c15f057921d60c382bd0a42360c43a8c011a86032c25584a79582129c5264c01923a411a43ac1871ac221d4287943d019621b49b58c009b07148415e834b093214bc43688571b0644bc3c3863f090236e48ed4d838932358629788730f7621b484292ef04662ada6a1c8750a1e50f48978d3590da18fc69a48758a1e50f443a886f18021f4c2558d429a6b215c69a4d53a66630123e6c7cd1ced1816302840299fb28d40464ca786da0072246ccfd09192b1e2798ab7146e2cf49c593950fae133c428840d0c32344a472d43f1495061e15e815f030e0af427980bf11ca329c288852d10de21cc3e987bb11762afc695938b0c3e08fc5634d2ba87e28ea45dc4f31175329e51b8ca386da3c1a600ca511b06354a55fc0af016228ea51bc0af01622942472c0bf09e61494334844d209e3c9447285110a5a28543228a6b015a2ba2472c8e5015e256a50ad36b10d923964728c0092b729440cc8abe91cb239457746058c0a0c520c3c2bd0fde14244858525030e252e2558b910a1e4e5459c4187869a33643f78509017e147c3c38701225e16bc89e832f0ea6252c32a876b1ac210cc0c3895b062a0daca3e91db09023cb482e84072055252e28f834d0f0e44bc2d7913d12160cbc3a98d2b089a470c30190472a6a413418a8481241609d4a088d5f194628da43ac34510e90136012804c8513329c2f941b7864606da13bc28904ed0d1e1a3894a809f072402746f386862852351c6f30d450f2e1e592429b9b01848f04431869e10c250ac113142915d61dd857494df0cf419f8a6e8ed7244c1998dc7074a13743b5862b08661d44a6b4dcb863244ca6e4c4ab2615371e19983a50ed936862798ce0992737245464c8fa66631525e3ca651b8e29ba496c9f32666188426792ce8c6f45dc31b8a9126be32c231bcc930ce6323a15ec2bd17ba24b45e3850f067a0c6c8569134857b24b45e382bd0c6e36826e3c51113e53686279850f0a5a21e43d189f3180a368419f94eb06362edc5f0896118050af65e3892d1b8e13cc287852d10da21e442b87a3057a27cc6d0d06f17852f86255950a925b36845e3892d1b962f8418d93db2911372eaa58ce6925b2f1c6d0892d1b8e372c27988fc9b9713cc287852d10de213c53780af1281371e31b8bc69b8721e43d18dba925b36845e38dc31b8e2b8428784f70a5a21e43d1892c9b8f371caa58b309b8f0c7427b89049b8736845e384f30c6e143c296886f10f21f4c3d1943f06f22bba31bc33d09e6143c296863710f1368615f9194978f370c8bb8da11b96371c5e34dcb9b42143c6e18d979b2e37264f98a949b43251c6448dc31b4245dc6cd850f196a12ac29488730f7608cc54a4dc79176324a6e2d33316310af629082bd03ee18fc6dc4dc3a32a0afc6e18bc7192642345464dc3a32a0afc5e48a8f11ea327a6dfc3330d8e1daa6ddc31b117d36e60618d349b6f0afc0b34db5815e2f1a6cbcd9706f636866d08bce9b5b249467d4da1978e366e28789f29b33565c362817683ff10040ff4d97996e2f449af8c929b230644021803f1a5928d601a8a349b134edc5534d8389562b0a690d5631a4135ee1b6900a9af300ec1c94d7597963df26b9c4b503b21d0a6b4c39b0ba635a26b5d169092d35a637d85ba9ac319543d647cd8f9a3e6a6a7c0891a930e241f84d4399f634fca9f8b589a07340c2494d358a1e4bf23d6c34d0f5911ee85d85af08f534ce2558ce29a5719a49f993769a3b06c468e4d2989e6338a693cb9b21022daa692c39b0b52124a691c4db234134868f392750529347e28f82bc8beb15242fa4d1d8e1a0b2a681c4550e2133f68b2848e99d717841c94cd9802e00243ff884a99a3137426d85c2999f0fb465183f4994f1bec3ca85ee994700eca4f4c95a01a39dc0e38fcc991739dcab3900a98f315242a885ee98ef4a3c2494c758176477a630c0612445316689b8d4e98731f24a2c4c379ef23a440918fa0986b1bc43a3489389d6224c18a41b7849a06da619c3c1077639ea60cc6c3183235d2613c3ed00760fd260fc51f26e530665eb913e982f1b142eb874897ef0cec19e8a5e97eb16d42d483f4925b24b45f04bf3a6ba24da5f8c63f25f92fbe27b8b1097c70ee482b4bcb948e03dc53a4bc59e463a6c06a8f48974718044aa4ba189562a9a5cfc1b914fd258616a8960973b13749434b9189562aca5c4c65126152e1e8a68ab296eb095c1674b6d89ea2ad25b2ca0d0a5d2d7674e8b45a35a400213bc00104ed24469c38cd91222405a5a1d111006e0fca2eec5d30bba05da5a0c4a9199524de1aa8936967f402c7cd81271ced2c869c880de962708ac8f64b05a08e3e940938e9c95ef3a747a580d51e492b961cd8176946b00dc69641ad874206b42dd4a3384ba0b12517c01708ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbea30fc4bb1c0913668ca849d89b21272267c113288d12760af8187156e02fc563849d146e133c16f8f06899f14943ba84f3287e1f4c6b0449d946e13cc30f84cf16aa2d1c5ac849d0c325494437461f946e187c5a3849f122e08fc56c461f8c3e50fa3bacb47093e245c11f89d68c3f1f4c43789eb114513660af84d88c231bac99044d9942a1f0430f893d0c3e02fc292877909e6144424f852b10e61eec437884f10da215c842874d047e02bca098d771e4a3cb4486927b1c5e020456583e51e620fec3ba93a909b21144308461f89e6144424f852b10da421443787d310ae49cc30f82fb11c9187e2798511093e14ac43787d30c3e08f4695461f865e144424f852b10da42149728a3f047e55d4a748a4d0daa0b6430f8a39147a32046544a158f82144424f80bf1a8624f450a86391a3928563e0823d093e2a1c2798511142a14aa543c5110ede2bb230fc2570c3d1f060c38525155a02fc4f78f25089a2ab448088730f7621bc3e9823f01be01fca1f8ad088c70c8498282f904210bee3a683fb0c8a42d4983843908c60bec3e04997994a1b7462949878cfe4cd23d6c9cb03a1187e60c927087871d1c16482c70bca173ca764371905250ba0c3c1870f5a4dec1e18371150e2a5c4c383710c3e0f0c3d68a87132e2a5c0c391712a6e1a9418d83611056203418d8c63183a0934135817b04762e2a54bc33f067631a2543c3c306e22a1c4c3833f19cd261e18d898712a20502543c1870c3e1eb4292899703ee047c0688b04932f0dc41e1831b215a52246734987863605048838da091fb07ec13b47ad8c3e1eb415f88fd06e20f0c4c38dac91fb0dc447e83c28f5b1eb449283c28f5b0dc41e187ad19f2319c6b3906e8f5b0f0c1b8818703ee1eb46d688fd130f0c6c19f8be091fb33ec69488fc8fdf01fc5b243c387860dc4644461fa32a0f0e1e1890b030e0dc43f78aab02be4cac598938b01561f5c3dd82390c3e2e3a3f7c3c3030e0dc43f7815f0a222a84995852d10da42149ca885503722c023f7c99706e2057c552939716550f0e0af818706e2265c1e189870fde2a84287836710e64e5454b8b2c930f143c4c343c3830e265c1b883c302be2a1c58984f7165a54544398a97921e2a5a589ca870a2214b443988990c8a4e5433b8b2d0b822a5e11c8acc8787057c1b88187154e2e842888773148a545c1e1943b1b122aa4539875304612a1e288898782be261a4dfd38b1549261e5958aa5130e33d24cbc23d030d25fe522929f14e5259e9ca8b2492834a7c60e48bb965a4a7c611485583ee047c16c8b1286e322ec0c3937b030e22ec4b3837110aa1eb40fb4855863613cc4a08855042e31b24a0c9250636085c54347ad82a21c2c6d8437191760dc415f837112ce1494226863902be2504057904d0a3e197e30c8cb086e3149445d8967089a02fc1b880c31e4a02bc0588a4120e2545469a88f886e302fc4b38525089a22ec0c3816723b60dc447c865f25821eb42408d3b208e357c25592db16710dc605f863906e212ac297886f0fa6421ca1f93331a3a293a1b8c50f13e60dc45ab49679176307c0c349419802262c54948bb9176143c4df48bb996e13cc4bf815f132e02bc4a08cb30c3222ec1b34941996e259c4bf8997015e2404437884f1281265e0af84f3152e2a44288852d10da421442b8b9f1a7207da4bfccb70a4a25fc0b3818704722b1c2888901272a21cc2338ace899f02bc2799395287e133c3eb87d310a221bc206852f0c32265a4bfccb7156e13cc288852d10de1f4c47286192a4508c60fb811f068e08c46aa4967996e149431c8967196e18e427980bf192602bc28f8d1d272a50fc26785110fae25fc69e4d1d815e191c7994c939926144451b851f1589324e4f98371149d259e0af8c93015e147c658861912cd324e54b851119251de60578778996f13cc6a9815f196e4cd43048d1d1ac321bc1b34d1d909e2a3c05793a8996f057c65b815f0a2227cc64e4cb7996e2a5c057851e960b0cd428485410dfe367c8b8865b1a3a06c4a79873b1ad211245824d53830e35162928bf8857b0c6c79f82f9057934ee2c285892a6934e63228db89807504c5bd4c01a6662a525ffc34f22a92f1e0578a3e94cb142499a87af1b8d265e2558d3a92b7192407f421b8d5a3d620cac341032a086a496cf131d9a3bbc77a8f271e1616941d881c522f1191e30c92e6894f188469e42bda87e02c4a7241879802061c15e8a65272e2b8215ec4a7057a061c323815f0fdf13dc27892990fde2cc2463cd450d4d21d6a278b2c87872a9c5d08aab148a14446c481390a560f0c5394647830e0af425386471216057c55583491661191e15e8187094e057c32385210a1e14ac43687fd1542032c0fa8349166244bc89e863f2aee2c02323c4ab17420d2459644a7830e0dec55041998c8e37220c3c18709e60af443a8199094e02bc28f8bff0c32231c601890b2a463012463d515117721bc42793a88a3f13cc49644a78332061c15e8a6d1176242c253419990ea061c15e8997118e147c485935f1a7a06640af8b5a8a3f0af40af82bd030e21d4463935f132e18e405f851f095634e40cc8b568a3f02bc9af84f30a5e4e4c437887301861f4c44c938b16b62d4c28f834d23b607dc4fd8619291a086477b48c7932e231c485815f12b5231e2538abd0332) (ReplayFast.packedGroup 6 0x20a4262885d29de11aa451c15f0f8b0bec0c3932b020623f455686a913de1ea605f8ed685a30bec0c382d104c2509c43c87a306ca3222168c15f05a10e964898dc70a8a1ea2168c01505f6061c3e288bb05a20e94593861f161d0e96a3184f7074a143445e88a319c522f61688c888e13244c06092c10cb21c0c2c584331b7d0e9613082d18eaa0ccca2d88f905a24b0430187090b160e946df8587298d22ee00a946305f6061c2928d330976040c9e58f828f5319643d447c58f8a4652451c4ab13cd1f1694c82fb030e26d4206886f0f8a2c94196825705a24c0467247c5802a518c94c818705f626d4206886f0fa622ec451929f184a1f4ca288a72802b005417d8ce68bff521462541d3893e14441a186eb0c2213148904015802a074c24f94850f89074e00a818704c100560af818705f6005466e932b081a21b484292e518c500563bc81d3002a057c19787530a220bec45e932b081a21bc3e989010d8617fca124901a656259c4bf48bd85f622f424f890109ee2cb436e852f10da421485a490185f622f4206886d210a338c36e90b4917b2cac27b89eb10de1f4c4df489d917a1a9a0e9c2fb030e074c27a8ce9093e2274a429176913b074c0af929883a7061c4da81d305f6103443c87a3113a0d94648489dab761f1617d8c8883a7057c17d8015030e26d4206886f0fa6074c33ec917165d074e17d840d10de421c35387d3137e2caa00ac01512a219f200ac7c50cfa13c40e982fb030e0bcc00a92af02be30749f088238f7e20c44299426802b061c0e9867d05e6057c69493e1002a235442992f68f8b42b433e4611a5ca044c308479b8f8a511a33ec67d03a6061c26c82f28cfb074c17d815f19110d2e255879a83a74cac0e982fb030e136466e41d3a65624343bc82fb030e1494206886f0fa6074c33e834b191119f64a08b2483a71de4206886f0fa6243417d889d12021034437908710da421424f832d05be08f433e8b31165e2b8497294e9296e2c0436a86a504ae208c3a08bd703a60a4233ec32d081a21bc3e9886d210a245c33e942312724b94673493981562a0248bd38b155122763bc840d10de1f4c17d8b25253e2274612490d85f61de4206886f0fa62434587938b15192436206886d210a0bec4868b31165a55d411e8ae0921b1034436908505f6339c17d890d2aea08f45ee490d893e143417d9399154d24065878c9128a22a3247ec40d10de1f4c24f850d12fe4e6459248a3965e2124579489da8a225fa3bcc18705f6337233ec2d512d105f607b817c8cbf030432a942925820d643aa869f062a0804a3e88a28a5318d40a745278f5219643b184331396499c501820086970d2c197823f0d860b7ca1292af29221a2434584db04b2096c3a087491a4210cc25c85b507e24acc8a982948a3f0ccc361942505aa095c3158625292215644f444638c6624da206c50d14090bee23182fb057e1032279c913113a18ac86c440d881a149c0c389b485e30bc4a664463a9fe103617d84f3030e118c33e82610a1a127c294886d10de215c42790870ef20afc27983fb0a3e02bc999865f0819147ea1480c117e2147a3bcd1950cfb0bec0c384630ef223f4197815f017e149433e80af1e4919f6060844d0cfa281c2ce48fd936a143424f815f11fa50a448048fd817e18e447e490189e614a443987bb0466360a47ed3951a391de647e877905f60afc6cd8c9c91fb057c3bcc4630ef2127c0c38525017e12ec472c0af1e59228e7d191da8f834fcc33385b310451de60c3852505e627bc05f908f0eeb12ec796476f82262642231c2fb030e118c556849f0eea0afc2798aad0a1a1dba3bac4f30a1a127c295886f0fa61de2231c2fb09e6118c286849f0a5621bc3e98775057e50fc523477582be118c24f850d1a851dbe295886f210e3002354c9b716650a961a082a48ce707ec5ff42fb85f6061c1ad863784c2187ea4194268a4f13cc26cc50d093e279a24ec93928b5118e0c38aac85fb0bf413442fb893a327c0c3849d04c2127c9d284f30a4a1f042318527120221b4437908510ae4b9430f84d905f61b0c4f283330ea617fea2d82d50bfe4244a63461f86661d4c13084bb02ce299499a85570a9e17fc387945b132e418a293c4630f8213cc0c3849d04c2127c9d2876f120221b44379085210e4b94647825706a2149c8ca82d50662187c47e851e8c3f19cc31b4527920221b484292e510de421c64787d3093e061c29288a32aea4c1428f82ef2842371430f890c88c71f040c3849d04c24e942798463120221b4437908510ae4b9412282fb030e0984293890110e61eec44c886f21a609240d182db193202bc30c8679041e1aa406f452789e6127c3ba44638f82061c24e8261274a13cc2318527120221bc42780af232a4cd430493308a4f127c2798a711526368c36e8527148221c48b8879d29c5118e24f876f120227cc47288a310da21bc658908521a602bc30c84628edf1dbc54a490d8662240443987bb28b607eca098b730307095c16981830c6645aa47ed1bb265217245eb8293052223f400647c1830e127413087c1120221bc42784d9274a13cc48693350c1251a2486c90110e61eec24f8d9704761dbc601451f9b6a147c5e748e58ede304a451c76f19691f0624e8a8e8ef350fc52042fb85f631423baca910a4e21b4437908510ae)) (q (ReplayFast.packedGroup 6 0x51c05982448333030c42540b38a4a059c0598241151e127c22d83310a460d643aa80cb0332095c02985070ef213bc1989393014a053c07d84590e064b020ccc49f0332014a31bc1f50a1e032c8b98807100a131c13bc853141502ce2928167016602748648637030e0904547819981664e040358507066206644568077014a053c1ac8755123a5264733842f294e09dc13981f0828f0654122852528c6059c0358147048119a627a8198828f0cc42ce86c50bae151ca3189470a460b8424a8185182e237c148814703e212e4ab492cb2932163c4aa91da887f032c1fcc7ab14150b76585895b18d90a361d58746843b1b7458441958d8604bc0ca41998196283450541958f4a065402985052a124abc0cc815f16b22d5421f8b470a1a014c28292af16b22944a848b552a2a21cc44c87bb10da215c3fe84ab066619a40658649115a270c3f7843d16ca087448a8677014a2c8c56c83f900ee064c30485bd298a0b7445181f1051a1dc221fca512a2a21cc3dd886d10ae1ff422d890f0a1e032c324843f1386288410e8341227106660ca87a500a614149579509068a200c1bd8a4d2a2e0664525480382be1e964018c9e832b06543d2880386f62a3a3d2cc9f032b057c41987a511aa258432892ef06f6234c44e8a3f100608fc0ca8a3891ab1e941a289b5093e19441bd951726151e960af8a5116b613d428787a501962d54516823f00fe2b62456c0cb272520ce419815f25de2354429852f09564234526489d9496293c44e88ac91df292c3538a4e9067057c59e477989da4272385d0871a3213dc19587610c2e344a361c34912e62ada168c9b50a1a4cdc9cc8ab4816702cc168463786b207dc68f88ef0e16047c5ba82d321e5067e63989271a0904be0cf812f124a2fa20cfc19f025e249453c883306f618fc0608c46833f067c0978b912a0636ea308d54b156d136629284bb211e411a0cfc19f025e24944bc837b1a1e0b4468b42f1a8a22cf20cfc12f170a249468a412f80a6067c28282f1025e4abc52e412f85e2067c0978779067a0d6c292831b06c620a484288ad1b6e29f2178c2f1025e067c1ad87790c6e0c6c4a3907f1771067e097899b033d0bc64bc812e833f2ad4097814192f22faa097c141025e0d44178819f157a29dc535875328c60b5412b83330d8600543b88609063636ec9f4955a833f014c1ad8525033e518c537852514da29ec5628961013a127c5b68b8885e30504097894106b61494029819f28c60bc426c8bb685e314944b0861f013904be0a0812f05e22af43bc8a7685e318445fb8a6d15121494aa58ac5128e4b0404e86d502262544436887910261e8c178495196da1032097c141025e25446218bb506b614941bd8db71889254668887799afa014a097c12f00a61de45db8baf1b1e0cec5138ada8ef3014c6be8bea8c23014c1ad8525033d04be6e18053025e0d6ca13852504c2251c0cf84d986f63122097c4d92906127c2868d7d081a1314638906f0c22044c41687c91a32133c097859d0ef2216a26cc35b04c2251c6be837b1a3105065c2814128c61364add8bb889b313d43ad852512c2136404e494186b609120a0c141128e14943ad809d127b13d426c4141a9760c7c27a8140925312a429749278a1a0cec18f84f513f1207612683211056249c406881c924f1d2c414882b103e421cafd49178c96193c43e490d9f824d1c494490191f23a4247ec303248d23e661984f291ef07ac17648d19d2649bc1da8e86917b52c4a4f48bb8c86404a451d0051eca04a4739470981ca454a383c70704c90d361a683648e0f129468442d18e120ccc06087070cb20b42450c601081d1e1ea82842d06d61e1a41ac5c111a11f1635f89268d672284359478b866a142499d8d908ed705ec5b747078e0e1daa3bcc0f1092905be19f8d1a82db05b40b7881e8e630ccc398458b8b1650ca38ac4b7088e496235bc6bf0865154e9f585528cfb196441a465f8d4a4d022ffc0b12b8a50fa2b7c4fb0c3202c4a20943e8a4f162c3c544f3a042410c1de8e9288a30bb45ff82ea874b39f46a08a28869b17046c342fba66a18ac2848913066a1d541a983a509e6149a168d2c10cbe1c520ced2fb032905f60be929e80a7014c00a82bf05f61de4286849f164a4e64550405385a20bec0c38525013a127c029819d069a324429788790f4641ba1a6c2fb05a214940c3809d00a6067427a840d10f21e8c6ae8c88833b127c2ff405382be14940c3809d05f64a64206886f0fa619f417d82d10a4a061c04e88a32532103443887c9093e143445d8525030e027417d801505a21f1445181130a1a127c94c840d10da2174291834d107a1b54235845108de030416f871b10e21f24437908710260cb413193ed212e4c042b786b70496228443d86d502623e6c0ec82ab055201dc029920d192a16941a0819c869b14940c3809d05f60b444519299081a21c43e4849f0a1a0d3445dca45099e2b3411f8f4316550d362928187013a0d3494c840d10de421c9f6849f0a1a4e64997434d8a4a061c04e9299081a21bc00a87c50a460cb41a6912f0cb24b04444830f06da4c02451c49f0a1a2c049cc8a808f8b228c3e282bf0029228e0c387c505e6127c28682d1002a0bec45188bb1812309460684f5063e23da45dc2f3093e14342ff811319120c6419d8da52266) (ReplayFast.packedGroup 6 0x2741aa86a50d8a1af402c8155050a1c6413242858d4a26d494485b704cb1d1c24c852b016621ba0aac263013a149411b830f08ea0a141be8ccc80b326d429290cb2a561d1c25c94c5014a0162075c52502ce0cb40118263013a0d5407587490e82120415789db19420c3c12d952b046d03ae2928167065a008c0aa82af0e8e09944ed80eb194109962928183896a550a0aac0231afa098c04e835502aa01dc8d3806324ea00642b082370c7e099452b80ab0305055601186c50d4a05542928d7d04c6027464a85d3227e0c1c132848b06fa143ca9782d089170d5442588d50cc212d43a3848b090e10941f945d393b6174c330c5252a85174e1c484b507e6122c3a345ad8f620a5226ccbd7194110d62e992dd0b5a08da20ecc6d0226107203ac35502ba01d427283cd078e10aa20ec49f18da074c4028cb283f7191464f40b3a10e07ec0e980b315122ac443388ee83f7421c94494b71a3102ce944840d10de1f4c24f939b01650166944840d10de127c20e80590166074c68c88c716a902ce0598b0a83074a240c18ab713322a0a0c1d28916420d9a07fcd2302b9015e05a938d04764d3c1d4867f09b1008e0298263013a03fc11e823b004619842928263013a03fc11e8167271a008c22d84bb211e38141988355042a095c5ff822903f608947ee863303063d3c02b8435208e19bc22191ad0d1a1a2c9798ea720ae417481d81c70772277221acfa908b6418c5ba846521ca40ea0c1c18304ae0cc499484348cc30bac36344d982861f0c2b095a3108910d631a946a81ff014c131809d086a089406880cf0046116c1aa85250976423c70280ff271a1f9207fc4350046116c0ac85250976423c7028263013a08bc060822501860d540b3832d04720c5407f8505225a27dc26c443580a6008c22d8263013a0d54292843501824b04113866111120cc41968166886b008c22d8263013a1afc32b815f0492060c38984348b97418c2e588e918ba3d0c62f466583c207a4ab544358382195c9c6840508b6149425d908f1e9e1dd47d484350b9619940a18f832016048c0f48ea68ccb04ec7968665009a019c75347759c0a195c0c18507066210143ba814310821054823484182aa4b2caec82c08eeb3d3c0e083310276053c79680fb2212575c753903b201601340f58be28e1708e40b346ed84ae0cb41148d548d8f116c29284bb211e402a35fc02308b6423c29284bb0d2735ec0b34075834a021c03a45cb8a4a0eb4aa845a18472465221ac45b0a4a12ec84784219f5240ec2329062883b421c3e99517294223ba02cc05910dd0e0652992e514b50a16132930100b22962132cad711c22b5202cc7d32735008e456802304c608f404e40238a4a008c0c382f3155a02fc4f782650ee9008e45685250046099425d8d7a804722b4011805904c60274061815f07010166131809d06aa525445682850046057c11c8059258212044a5904680b314944a580590982411a02cc94b25120eb407f8df31bea411c23f84810a1e40dc8298059086e10d42d0904f24da0e6486090bf24be1a4c42186c920962194828871d1a2e26643764285804622b40af8263013a0a140618381847203fc117935081ff252c118852f10de421c3f788ef15621c2c32280fe850b008c456815f04c6027411c8355292a0a144a58d7a850b04740fb852509321304240927b07ca4b041b68381050a325441d914711e22aca1c0d28911cd0a16944954111cd08c65cc88e1172900b61fa8c27297d008e456802306da4002011c263013a22b4282832d02be10141aa8525005a08c422783ad0eda4d6436386bf0c521074210817711aa16441cd884b0046252c8158f4f207601641cc8381108108c6131809d06aa00b4a4a88ad0ea614141968477082644b2016c52504c6027422783ad01a222b43a982310a0a1f3c0af8521080a0a144a593590c52107421081511b8e40ac7968fa9121e16441cd802d20ae40ec2e593fe921f34948808d03091d0a162928263013a113c3a982310a0a1f3c196815f0a4212641f283d907ce1db49ac8413084251d42e28239121e249c14382850091249e1158c94921f4bfc473cd27172d1ed63da81a091ab07ec8d148ad84c602742928261030e223e44e81668c47223c311489d86aa239c9c685c50cae212a435c5490a8a1c62419c36d1f352016a67906e9007173c34186890f834a440bb4475992a0064a6884748f570ea4298448da1c612323d2c4f51a211dc627b8b368e0713dc57146c3aa12014a1a4c4f517d504be199951e813b0274097815f15c64e5c533412f813a04bc5e4409d86920274097815f181d0d2604e8af5069229d231bc4b51869180e00e92c919290d1e5a8895b16ad0b76422946a832b1764a6c414782261b8423540b3918e31b204ec1950166014c2918877018218fc1a380ff02be1d54060809d028e18fc16e84ab06922ce216ec52f10de1f4c9cd82dd087f0d0431b434786da247480041478f82180c1a3409d80a614944858523107a030443594250daa1edc0af8147013903fe55880ff15690276292809d018218fc21f92890d86103221fc525013a4a24286849f087e044c9cc82dc8d8721bc8438a471562219c55a443f893e10fa0a3c3590182242c291883d06de1bd489d82df047e167460b8655123a399c3628d210da612e2059c195025e))) (q (q (ReplayFast.packedGroup 6 0x127c0be441d883a4262210cc0f01ee2c420bec11302f9107640c881b0f3e2184269441586de4b02202c6f50f0907ee0fd8b590dc22c3207ec02701f9051e252814687cf0c9c2ff43e3a11e1c1a1edc49911f104ae663812a874b02745d94381968604121bfc0ab12890cb69cb8ac0860f30c40bd8b9a85fb2f1c58042df85fa082a16ec809299906ce0d98c9c85a305ec48642679d96099c79042c9a21641c2148c1f104810a1651b8aaa84f7294451e8a411ada293213cc5b52409099657687cf15bd09665f68c9f12f2344a0cac545032908c63088a8e84470cf419f8aee843b27d49ba82cb059243cc0d88303142605dc360864083fb0c2c30341fb8dd608720e9cb0b0d4e31b20dac25722d506ce4708c98835f2cdc7a18b3a834f1a2c99a41a59cee28747df419f955a4e64568419ba5761a3a0c6c1fb1931060e056893882ab1d94696414d893e3412096c34f035e2dd208ec1b116e903fe06187ee81fb01440e19093033502ce013818080df3a3c2328eb680af08ac0d78902809b105420d868e804739f41d28d41133a3402006c00d00a500768238fa508be40da006c04d04c6027411d8263013a0134011823d1afa50a4292800d05aa007404889af0bc6110c5fc889d271a0bccab4910d0116015c07e849f126e3f04033806f20ae07147ee406f89c6110c2f1873b0e6a0f84a6b8d230cfe16ec1d4401d8046003416a8263013a013411e8d7d2852149400e802f01660cc444e82f3097203f424f8ea700de415c346904680df071c0e48fdd1f8609c4114401d8046003416a8263013a013411e8d7d28520d5429285e3088600744da80fd02ce0cc4283938d00ae004c115822d21ca088c32b868f07e2524c1d48427036614a202bc3550db24d3c8cf401d847a223a006c263013a0134011823d28520d548ca889d271a03fc0378657003a024404585e30886019c00686c50d7a074424d401d84c60274011804d047a46549c6806f0cae03fc44e833128520d542928057005e12e460b818d023a007411194930fd2200c0d9934c823b149425c94b92015015e131809d0046013411e9195271a01bc32b80ff113a0cc4a1483550bc6110c00686c50d7a07443478057075232546ea822303661fa202bc263013a0d54011804d285208f48ca889d271a03fc03786570bc60034179852506fa015a006c3310e820034435818d29a6531c12d81d12b461c6202bc50d1afa216c295886d210a0e0422185e30d8a1af40e8868f00ae2bda07ec50d0a4a216c1be852b10f21e8c1b28b6703a62df207dc4dd262102ce131809d1a8a0136011804d2582098c04e8355224a03040da87950d8a251c291852501660b8411c8185092a1d240b380fd01f612e449b94cb029902ce02680231afa33b401192c104c602741aa9125018206d43ca86c50a4614940b382df1a4208b464a8230809b098c04e8023009a03fc292870b00461494131809d06aa013405980ff84ae0d54198898f23761722059c2d504ae059c19691bb0b92136414880010dd90136011804d05be51e203ad069207a11947d64059807248e2026c059004635f4131809d0a4a02cc198889d271a03fc02685e90baa177c25c83910e861c6412d88db1b5e0a4a026c05904c60274059938d01fe237c2e28657001a06940118d7d113a0bcc24f8507066210141aa85250e921d0425c86d5075a494c11b830f052603c48e58075021214bc131809d0472127c0e0850d10da217423584c510e21f2409d812d083a01340fd89cd033e3462026cf51009a3cd207fc0231afa098c04e805901662274179849f0a1a141c19883550d8a1af407f85e90baa1cac39b802f02ee1b6c1fe825904f657640a7891b034a172a07fc0230d8a098c04e805901662274179849f271a0d5407f80cf01a2089431a83070fc903fe35e889d01fe1d1c7a787192a5616d482f8437207503fe32b86bd0d8a4e3444e83311afa149439684b9023a069c07f411d86620d5418581770eb246ec3f28279299503fe29284b906aa153caf6811d0cca0f9c1f080fe823b0d540f8800121f20c5411385bb079a4002075c3d50b7502ce131809d0b420166676805880df0cc406780d10c6a0b7202cc0231afa098c04e852502ce016403781510456089411880b303b21d0c07584b907ca4002075c52503061d0a059c02304c602741aa86c50e561cdc0598493136a127c21040b3865a0a841d3831504f2329a037c0590a4a059c19680231afa098c04e835500de0574a4a84db136a127c297886f016603ac08e830f046e10d441d8005235249f414a411da73a534a075c5a713124b7492986630e860f941ef853081671a94059406f80b214940b3832d0046098c04e835501d6047426c830f046e10d4037883a823b016401192dd217e04746b989da823b44fc6bf40eb80b2098c04e852502ce0cb40118d7d0e6e03ac08e89b5093e1a4a08ec355023a055411b84351075055639b872b0d7a1b1418781fd0616328435c95ed0b56478c66883da81d7008c35e86c504c602741aa832d1afa08b42d3898906fe4b7436d827901d648ec1f483e3085903ae653823080b3098c04e80231afa0164068822b046200642fe892680b3098c04e83550a4a059c19680231afa03ac0ae949509b6139428580590e82494c43594d302aa096c4fe4059804635f44da928904c6) (ReplayFast.packedGroup 6 0x314087807b1a26266c68c410f821e0314290809d06aa050418c807b002a141c00685250ea60cd40838365105220ac4178831101a1eec429852f09322d046398ab70676093406d83671a5a132426580f1103e0a7413481f304061a94183889301be27942f484ef084601dc32e83f68283031403d89d12909043e062807b029a521207fc36d195103160af8231018a003403d8015013a5324221823b2a022dca062ca8f04620634062819c81f301fc12e40c5864a13d4288852b10de421c3af86b110e21f2443987bb057205043ad807b002a02744d08c9b0c1e0d5406289b50a4203fc62683431332448432785430366321404094190266042c08780f901b2029c3cb41b38cde0eb40d940ff813a08ec0fb80ff16e5031604e83250572183c4d084f50a2214ac43790870ebe21c43e488730fe208ec5b9807f2b0a511c0bd87ef01f203d408881cf039603142cc89c684bb05ec72e4231833a14440c68f431931087612e863301de24da0d9c965088612d42f19042831b327403d80151b1e06cc0ce818d196231549c08645133106360ce874d00f6313464c818d06860934190899903724c4c26588cf0c121e4c869880d13ca081c102865e8427141c1739171266a40049d185832416104c49541b3801a01ec00a809d03660bcc64e810783ee034408f834f0a0e149419a81070dfe087420493bd23d626041098455123634b4888950f085618c43148ae5089d041e19a834f0a0e45c499a920b274618c408386cf04be34c44e541b3993a326403d849f266a18240c68914833b057c03d8c9e82730704168409d813a067409c93b10fa621bc13b4139836604e4571419d8366067403d8015027202743618505046214449ac87030a5a182443787d32762548c57441b382be067609c809d033a08c413287bf10561f4c9d88ae2833b06cc0ce8265013a1efc418885304ef04e41a4836684cb04e45e441b380f604e45e8819d0d9630120cec19d0365096618c8bbe836706cc118c13900f62fb20d9c139013a2f246838be6827304e41bd81b283a721bc43c87d30f464ec43df8b10836704e404e81b3148e52ac9d841b382be01ec118417d951e2db46e54139813a04e40af809d02fa0c9427a807b120a327a0bec09d02fa057c09cc13906ce21bc03d87d327622cf20bec52502ce05f40bf819d80f6363c00a417d82fa01ec12c417f80f634620bec07b156d050627a8511069504e603d84f7167901ee0be807b2852027203dc00d00f605f40bf81390d96310a09cc13902fe01ec0be819d03a6266c0a0807a82ff05fc0298a2b033b01ec0be8925185901ee0be807b181d05fe04e817d827205f415f817f00f60674a1480c1128e518c960863f04c21b5449e81b2833b05fc365817d02fe06740a0c2bf00f6187c13086f7061a18fc0a08d1100a6141c1ac948506ca12642548829105e332442b87bb1132143c2aa80db0cea131c304843d0872030c1ca91db0cae478c63d854c82830d9441888530282085e3d28366833b05fc15f819c836711d45fb8a6d151253ac9da876e833b2db42aa417f82fe251c0be417f80f605f415f8523151e067464c942901821edc960863f0daa05fa0cec2bf00f619bc0d9417d80f614940be8166833303a4082417d857e05f206dc0a5016e02d40cc80da82fb05f4192819d04ee099427a913d042e31ba13bc19d02fa13d403d8261081a21e43d1836504cb01ec64d419d82fa53bc459417d9a2a249403d8c9c8273465403dc34700f60674132815f027223840be4265801a01ec0ce8a7703a7238453d417d801a4e5c57d4139801a4e5c57e407b8a4601ec43b805280f705f429182a5042a06740af81391216518c41e80c1136a1b5431f89cf093e14bc437908703a6127c297886d10ba1434089888100f504e60af813884bb09742314139833a099409c88e108390996132832d16ad0996255898d0a1e06ba0bec52304c60674292817d10ee0afc22681031ae905f60ce82651216057ca3189b502fa273c4708a4e84cb099456088e1157509961328276854b0a941a3c7cf00a50a960ce809d02be0a941fc89b5121604e4132834715d510761328b5082734ec409c87db1192219c68743f9813a0a9427a852302be067424f89cf1092103443688131672518c41e86d5118e2ba43b78c6c854b057c04e82ff167509de0af875d149d09964c59360833b057c36182a52852518c060863f25821b5448589b5047e02741ad89cf00a606741328a3b15ba13d403d419d84ee28fc0ce8a38854b1b0ca14809d018218fc96086d507f210744da913d087e29345ab8aeb16120c84152443f895622cc5768a4f087e2c2a20ed429013a2ce44248b3a87f350a404e82ff89ee268a17ec3a9088610ba155c32f04c632040bd8eba83f707ec26b407b8226127c286807a854b1d2c126834105fd05f6525817d150909de24f8277087e2b2213bc49f00fe0a94126811304ed0a963348b0a833b06744b742778f360a920c1c18305f905fe4da841d09ea313424f850d022609dc1a0807b94160fe44368871018a204c42e87c9055611ac23784cf0262114c03d817e84ef044c24f909904ee206a17fc0cb03ea0bfc268441d8a1a2f3c62a80cb0682127c089841c88eb0c6424f895f17860cf406584748917188c443447592920d7221acfd91f9e0efc730417d89ee)) (q (ReplayFast.packedGroup 6 0xd7e03f907c8327064c1af42ff8a5a134405882fe8a5b02bc055832c850b14b4142465f8cbe290c0558b1c8ccb199409481251c41199675f81271c3d198e55f8bdc8cc315e40c046438c863dac7ba83bb1ee5197e0578a428cbb291c0588aa08c87190c7bf83af1ee1190e1da86428caf3c9c78583b11e25193e09383c102523d52323c87519f1190e1d88f6e859b0b347ea46418c7a040c5e58b871ecd18d60e089ec8c632f2c314c0af27950d163148269068a097a314c33f067a08c22bbd421015a15da1b0c74d0e960962034c31b00d20d82311cc89015a2c4230fcfe71fee0eec7fc46118a3212cc4c1460f9f5a3ab40918f868bff12dc1fa45dd8c0210ba2eac8d124de0f041db90348ba70f5490c4297852e095c175452786a6149a2e5d1cf00e24e820d7c1af0e91172619f93688b6f115c08245a18a0226aa27ad12300e248bca3b43a585c21d1a154c4b70882260a129c2a90b32094c45242e3a5821bbc06085af05c616720dac2d303690d7e3019277003108e611c823d05bf031c070423989ea08e41af807b074a0c840bd815f04de02ac07b813d0fae1f543fb880f05bd160e06f9073027908e611c823f02c6031c27a4577a0e6241a2aacabf01562b822a1c5452bb914be7e88f9108ca3f8a296ca3701562cc2253c95d094e33da295c617165d14963238b2a8a23061c36f843e8a1f097496a82588a1b01ec070411d869e1c3408e400b80162b4a285c00b0c85141600586ae89ef002ca4b44f5801629a2279c00b17f5136e0058cf089b3002c5a644d7801633ba269c00b13a913460058aa2895f002c25744cf80162f02255c00b160d12a60058c0a893f002c632449b8016313a24ac00b18fd11d60058cc288c7002c66f4455801631aa227c00b17c910fe0058d08887b002c6854439801632b220ec00b1919104e0058caa881b002c4bd43f9801630821edc00b18510df60058c1086f7002c61f4367801631021afc00b16bd0d2e0058b768693002c5d4434780162d3a196c00b16510c360058af8860f002c59a42ff8016292217bc00b17550b760058b9285a3002c5c642b980162e0a155c00b174d0a960058ab884ef002c5ef426f80162b9a134c00b179909960058cd484bf002c657425d801633ca12cc00b1a6d08c60058bfc842f002c65d421380162a72101c00b183507661938d5a83a751fc1ce83ec839f01c403183f083730184a4e41b7819e18ca02ec33f00b906ce3ab875902ed06be0ec8f8f2a75067e0ec92c0833b0d5c95f418d801633c469b88f517f5061e0058d0c82ff002c6568c8d26be2f320bec4430805050648083db281e13ca09cc00b192d043e005863d1175041e0058d2f182103fe5cc86ad16c103860058aae81b70c6416e40c78016031a062c33b064a0d7c89384cb1039014e2849171266a4e8c4238052813b002c498407b8016038202ac00b26be3192029c69908650056005876a801b1ad4005c00d00a614440058015272a29d200ac00b002a2bd2029c00b00f630c2005c2ff018a1444005805300aa005404e8b81047a074a02ac015035d014e00a8b3a8017041c06d809d065e08e402a80ff001600540818053030e14143b686a5276203dc3ea880f036e0aac5b540538a4a0df407b82aa8017027419782390932149416c885506fa3204029800b0aa2153c37e81b10e8e329c2ee924481ff027408380db0472005402982f7031603fc56740db80aa00544a54055802a015494480c50a2214ac43787d32762005402a9289018a0964288809d162208f40d740c5818a01ec9cb8ab680ab036c02a83192a06566202ac0db0a22014c02a8da3002a043c5f78b032a120d0c3b8852f187a21b2087c01500a6036c02a85111b4614ac4369085020e542458181b9166d015606d8511002a14946d195c30272036c0298015013a043c5f7951716665424297887310e21eec3f888990f921e7442a8054821f04e406d851100a6141400a809d0a5621bc4398871101a1eec3f888990f921e740a081072a120cbc02a82390eda215435286a904de067a02ac015013a085459c8b3700aa043a0a0c015148d04e64e7801500a6141404e8107065e14bc43790d3101a4d6411c876d0c122b3c3529342821f08e456740db9aa2036a083c0152329036e9d880c5802a01ec59e401581b6043c03d8015020e03140068d8f2b7630ba087c07b002a041c062800d02be30546c786cb1891041e062800d00f6036c61891071855036e0af800d181e031608780c502fe1efc41888531702041c03d8015013a063417980c5021e05fc3df883110a60504494882f0f760d540068cc906ce110c06d81390476216a0a0c17f0a220c6440b87bf10524214992859b0daa20ac843833f06b6003404e817d16da23cc0a08ab5093212ac73593bf2a76178c30e86a50d561d1448b823b11524844172418d818a043c411817f8d9605fa0a6c3550c6606c485989a5059d043e03d80151b1e041e062810f0f7e20a4418908510a6041c2ed821682832e440be4107821e144406287bf029a0c6440b8829210a4c942cd882f0f7620ac406800d00f6005404e875b031a1c6c1aa8107028206cc4f88c6d049a1b9432580db033906ce68380c4833b34b4078829d04d215dc3c686b2831b0d6c29081070425053608780c50f7e20c4429942705e505062ed8ab0821f) (q (ReplayFast.packedGroup 6 0xb8c22280bf088e1a343a3886b25e60e2c01188e30cbe3b120cbc75b0cde02f4006850124b206dc0d5875b0cde02f400684b7008e06a42f2868f0c12184411f82610476225c0b08103047a277c7b0819702263e5a0cbc19701ee2c0a0d4c1b70eb619bc05e800d112e06a425b809102c206ac111823d820609bc5e588e3010239b2111c1a90d121d6c33780bd001a011c3349250836f011c31782590d1d06ae3ad866f017a003425b804707164974ade925083531d6c33780bd138a00320c5c1b1048102f60c586250c5e4fdc0d48163017a0b6c12080bd0316147c16d9347035218bc0b080bf02060d4428e85010c5618942ac80470d1614f425b8409235a497402481ab056e08ac0ae41ab860a0d4447e81b7046d02f60d4818b0c5e058428f810306a2058c31586250ab2182437c87470e82126425b84b30d4a1aec219823d047606ac50f82cb0496042434580bd17963d8205ec0bd163e50643e4882d1622088ca1740bd851602f407b8d930d2a316a05ecc1d063a15dc05e8bb08517303c1918c850aee322211ed25d0e821d1c0819347012208f45e58e451536020c52b426f817e3b1471c8f631ebe0efc32f423d812202fc081823d0a963b1471c80810cbd08f605f807f0c6a361471190cd1ade197a0d4c18b0c5e147c0d4815f04dd06a6070818b0a3e1824317813906361be423181a9067e061a0d4c0af07b653ac41590d32672154c227823b05b9062e99a80470316542412c868f088a059a0c5c18b035243620c5c18b052206fc36081770ab2011c11e868f266a02fc28f830306020c14197810302ce0a2c16d9405048206c411b88fd088e0e2c8d68049036d0a2e0bb85590ab60b1c0d582408317062c0d4c5010515062e99a935902ce011c86c83050c0e139418b830106064d640ff8547047a1a3c99a851f0cde111c1c5818b04760b6c29d83c30dfe555413080bf020606a4069815d22ca087403b81e1053a2f2c47184a30c5224b214ec643163e197c2c18a9a843b040c05f88a30046238c32f8eb9086e3b220c5c54707160c1430384e509d207fc0c5853b048202fc14e827f235a012410e429d84820c1418083030e8e0a74115815105890a7611b82af02b908f61489335008e175c34685cf0bca05dc11e824102ce0c2c28092510c0e1cdc272853c847b175c2e7829102ee011c9ac9535047a0da416c84df0e6e1cac1e1830f0c0d0a4635d86a309ba1da212cc5cf0bae011c38b951f0d760c143e04047808e19fc99a825905171d6c337800d0a3e4cd4137c00b020602fc17f8ed684b354240b3400b80160f6a127c8bd28fd011e342850124b2011c33d873724a1011e023867f24a1065e5d78af1181202f46034047896e1a1430888970a021b0435d81970e7648f433f8259049e011c8a489d2808f24440239191071607c402088a1085d093e0cb867f049d0966280867f04b2011c8c99191071601042178601081e397c0f88b7e84b3140433f90d926ca261c12c8531085a103c14582412936477c0f8425991c6040c32f80bf1d95093e9b28240837f4cd4a9a925102cd065e360843a80d30cfc034417d818e084a07ac08b0122019c1f640e3821a093c07a845301c504ae05f8f0681d71a442fb86e913b1036e036924c802b0054254409d8ace17dc2458992801b038421e809d001a03ac09c807b0d260afc28294eb105e1eec095845501b60556a33846281b71414a75882f0f7620a440983352b921a9406d80f11a5a029406b81230a2242aa095c45522e21a9499a86090a821414a75882f0f7620ac40690d31052204c14e80f11a5a061c0528553120e1bcc9bf82dd08ea09849dc844e80f701ec1ed40eb813a059a029c5170b91003621e809d02ce1a4c2848335026e45c403d81a7130e00342a08d8f02aa102c095840b00f61e2c02986d50e8e05f4a0480eb07e2439472f81f105b903ae51a910d01d505f623a808119fa39b2095c2e50812258c0f4814108e9014e2058fff0e5a16d430f8ccf08e9003634981a700f60afc1738053001a1c4c7ff40538d2601ec0958d2d0a42014c349412b80f6069c8b8813702fa12640958521057e06fc51a85b704b24e3c0cb9169092109662db83cb22d2123a0dfc48307ee065c4c0911082fb45c403d88b50a420b9c15f878b026e1424061875304b21b543f6920b162a4e8c13784c1053e0a9402281bf292a11fc23b817d07e106fe1aa81bf05210a963a985b722d2041424b8a2f078e0f34317842c853f28d41ea85b71ad509be79e8981146a0412136c0a1062909663f6829f20123c1406a8e75174a3ffa126c0cb04d105566c787ed02a90276349826d092a057c26c809d06f60a941269429018218fc24a84f30682032c19180f7015604f43e887fd22e5093604e837b054a08e412c834306c209340af84d9064603dc09a80ab03ea0b5a136c50d0d5209b40af84aa84db1aa418686932a1209bc136430d82be0c32137c15f05fd09b6354869301c254240af80bf04da07d411c426d82be0c8412683470c1254d435281030016358c1368d65101624cc137434786420844a84815f065a0c8412687f30ff2209c3d0933104661324265826f84de207ca148343068d1aa61ed86932a1204ec17f80bf01ee321a353c63314660082349c0c7156119a639b868e8a5b15243cc44d1a6660fe207fc0ff172d) (ReplayFast.packedGroup 6 0x15602a84ce82eb16e403981748297052c05f426fa416100a132d3a321f50966252813084ab30dc12a81250252392a12acf791ea6049c71e414182820fdc07542358a02143209ad3350269088e1cb80ea843b129464d4217a44252fc0ae42139f46276c05c4083810603aa103c3f50baa03aa038c0712499080e3bb841c83ff363c20541db89de027c0ae41b787e224440754023804603aa0c8c88d132905f623784cd08d904fe1988528826b436c08140eb826a03ac642413582c604d209ed147035904d6286817d036e2c7c1018323026a3a343eb87f7047208fc1098f45057104d60db8b1f040603dc1329509047e084c10b82b9012202b403f8e2f1c8a03ce3ec88ca81d703ac09a866f128103ae23a816101d633240c8833d163e13f490e80ab153503ae09e8cc501d611d4079813f097a36720c8c13517a904f6079913d026a2eec58f831d06ba20ac3e98cc508ea03cc58f831d01d604fc222951f025e18bc38b89130602238c9d195330f0d03ae23a8191026a03ac531833d1e7e2a62075c13f01d6076c62b81ff040e04f465f420783fe076c62b831d2a361f4c41588bf027e04d4075813d17b507fe6e081db18ae03ac23a8cbf19c2146c1a987890c7e07fc65e868511b107fe09a8bd301960cf4a5e41db863a0cec11a8cb8827f06dc0798cc5163e11d44ac8c57008e2a6c08d8cc8827b44f425e413581e611d40c8813508ea365409e8ab128be335a09ec135027a513c664413d9b522a7a09ac47506ae0584398836510561f4c54d8b1f063602ac471813c81e7332c075c33f01d6145ca1a40eb88ea07fc0b081db0a2e23ac18d833f0e9a2c7c09a84fd06e242143bd80eb1372166c325836313924d54415805d027e1874348820701e6208412a879283ff11d40ed833f285e20ac3e994510321076e664847502c20cfc58f81db0cbe0ce465c41db83b611d40ff8445198907fe0ed81ff0c5e33120ffc4750a3a07fc10e8047097a50c210ec1db198907fe0ed84750c2207fc662835b025e238c0818f6904760bb20ffc4750c221dcc1ad81ff025e1c5c9d1920b0cda238c081868f11ee3da20ffc1db2a962f620edc1b711da2c7a0dbc16108e903ae19f831f136606ec4b583750b9203ac40b41ad836e419c0d6906c836f06dc38e872320c506de834871f20ad06b63909060832f3e247c5871d1f0d06460b08b1e817b1374aa3409d8a3236ca023c75b0cde02f40068163008e1d6c33780bd001a140438a4047832e1d6c33780bd001a225c0238bcb013a1c5c9e580af24a2189431580bf03220b942f2838b11c606b439a86f104c24bcc2518656835b1d6c33780bd001a225c0cb809d0e2e011c9e58bcb11c6020405780bf03220b942f2873f035a14ec71341ada35a0642023c75b0cde02f40068897032e040c04e92510c561c5c0c882e50bca011c25b838b035a14ec0f48e3d1eda0efc7bd41ad817e197c76b40478eb619bc05e800d013a4944312862b0e2e225c0c882e50bca1cfc378804707164b7c6bc844703532fd4a58404783521d6c33780bd001a0274928862b0c4a225c0c882e50bca1cfc37881970206011c280876d22fa1c5c0e081ad088e258a0d6c66f017e4bcc321865f1d8e3b4c7678ec31d92332c2b58651289506a63ad866f017a003444b819103aa0b9204ec0bd0eb619bc006889703220b940ea875b0cde02f400681910e76225c0cb81030e5e1aec36082e50bca0704023809d086605dc34781ff088a111c8d681df017e0e2c0ed804902a215340db92c70046238a04ec75b0cde02f4006804703221cbc280873b112e065c08186bb0d820b942f281c10ea61c6c2a785bb0a3a50c429e80bf088e0e2c0d481ad013a0234003840309de121410e82230497197411ec0af01562c92111cec71d9a3afc7678ed51d860eec915421d817e2f2c10e88e52795087609286291dbe3b9c3de8ee8813b1d6c337800d0a0214742a78753145e1a6c05f85bb0b22040c0e081db02a2054c242823b09de100c00380a126fa0c543b381b71796238c040809d1cb238a41048ea0813b020405f809d1cc63aac71a8e2b0432198a04ec2c31d02389474180af013906de0db821d044506de05f865f1d8e3b4c7678ec31d7206dc768421d847a0f041de8f7083b7040c0ed821d0446193c11ece41077638ea111cf7f1c7e0efc7b7421d817e2f2c040821d086a3a947148e4d0546060a10ec1251c9e39243de8e5283b702fc08188e30cbe06ae3328ecc835343f400780111001065e3ad866f017a058400641918eb619bc05e800d02c2065c3ad866f017a0034346853b032e06a40c885630eb619bc05e800d112e040c22280bf088e140402391370e921d1c360838b03b6436411d830301224b4c024853503561bc40ff854d17e506ae048810325e627f40d5826e83b71a2c0cb41a98eb619bc05e8163001906460cb868d0352065c3ad866f017a003444b853b0a3a111c2228501008e1d1c89b87490df61b0421981770716436418282410c0e13a424681db03e20644002824321f608720edc1c1020602fc96b8c6103c206ac321865f1d8e3b4c7678ec31d723c0c0dbc57103b506ae08180bf1796238c314892d1df60eec78041a9832e1d6c33780bd001a140428e84470352318434590d90602277c0ae41a9832e1d6c33780bd001a225c081853b0a02))))) (q (q (q (ReplayFast.packedGroup 6 0x39dc06182e503ee0bcc1ab84b91d4d02a60b0805305bd01561db80a9055607dc061816102be03840638077297e28d402a907d0405031e0b082df02be058405482ab06320d2c19282ed018e375408f852106a204dc28481ff22e206dc0a0847308f2076c137413782be0c94176816105560c641a580a903ee030c07080552b1a0b42063c16101c2031c09b810e864b058418c834b06920c921a5c00308990d262f182de864b0aac0548319096a1bfc4c0811f0282444412a431982c20384040844916b90aae0b080e102be0bcc155807f06320bb4192809106ae12fc737432582c2057c18c82ed05be014c800431982c20bcc054815f06320df41fc82df081a1c6c023946306f60d9c27c831f067e4d9c37186e710b24d544e485f70c36229218cc16108c60aac204815f02c2011c18c834901c10c6618c832508710d26023807f069202bc1d8434982be10e431084f90ec2119c46242ab85e6058416f816102be0d2c1688349057e011c17b943705550b460b082d102be0d2ca2e80e08153057c0b084090cde00343ad80a906960d94415884f07ea0382054c16108c605840af82e5081202a4070807f1cda4604669424d893609340898f3b02a23e5a204c16105bd080e083820282f70bdc0bd836687f729fc545954f14bd0a5e2d385f30bde4b743ca829687ef3f9c7f781ed07ed06860d0902486270c4c0f5900087ef0c8c736431386260fda1a3c3c3068d0fde0f585e10afe0fdc7f683711ced0fde0f585e11b1a14ec80543c387860cc41b8901c86bf14ec1a3c9a9134e0d16191903a8627177c189423f8b4608fa19ec33d203e39ec1989016867b0cf41b8832320650cf6743830f1d210bee24492f2852f24ec0ce91e4852b0a5c1764277a4962dd2136cfe71cda0da47fc426ba8462faa134d0f525e648f496390b284bf0fbc675820684bb0974814830d205909761b4837120a9094613684ee84673f04a6e80331cf508c6169829484373fec77e42058a4a186429541cba08e40941b88e9c827b43fc09e90fa834f020409841a39ff23f9c1908fee82ff0efc0bf83310672415a0d0ce9d064640da0c9c6ad0a264b0400186d504460d1c4cf8725098a22c20c6c697143105fe7479037207a14ec186903a82db095c21881a3093a2f5c04491a52115038e25b943081930f541e98e5e818b0c2c82540a98006112202ac43906be0d22001c00b0005014e0af8003818a50a4223844300a6102402a80c50d1a069c10a8a110a1a03843dd87f110a20fd403f80dd01be030c04a816d05ca0a6c0fb8261087a02bc05484d307f209740bd80c927a24d9c0e5882b0dce0684071800282db01fc05783f902f6064c0e540c580a6111c2868443081201540d3891d068a03ac062827709b6553c12e40eba9d60d7418f837a818b0384414882f10ae1eec0628b4b07ee13ca062c23129460bda02ac41d01c214340d381070eee10e2029c4470016059c005844701c2110c029850d00aa069c11d80c504ee517427940c59b7620bc3dd80eb1056421c18d945d09a2031435684d681d708cc26d40c59b7620ac84388290ffa07d419e875f098e130c0658935100e5184287405581c219bc20e841306fa02bc1fd821b001a08ec20e817f04d20bec47a825e80a7111c2868447001604e4221844701c2014c023866f001a08eca31818c80a7011c18d844701c2110c005871b0bce0704337874b00aa143c19f93d1105220ac406884f210e1344029840b05b640346e980eb02da1a1434588872022403c2c985670bee21f4355825104d608143c94053808e179c0b789b5096a0314352873f0daa014a02ac0e12852518c4a392c100aa098436a906f12be20ac84384d08817227c24f4409888e059a1fbd54f089d0fd6168889f0691067e0cf85fe87e30d5428e94f887873a141878e8e87833ab41b18e84877f3a9c756832f1d1d0ef61de8f271e2a0c3c78643bd877a3c2c1908f12877b0cbc1b18f0887771adc16b43b782c214321c7c06723c10cb601d838f0a8a48ca17fc0bd1a9903ce0a180f2847f016c15188ae847300141c84189888e0eda07ac0f50281002e005807b82c60382005c16302be08fc16e800b02f601ea005c07b04c608e411f800b1d323f02005c07b04c608e411f8443012202041b68e570312002c72242398472057c05f80af194508e60af823f0472058c16842398472058c17f832d064e3ef403d423982c608e2149c29328f6535a1dcc4b712a50ede2588d468423170436e8835094a0be439382110ff622da1dac32726a50ece1b08c9a8763226c1b243ad88c23b82042c3ad01090ebe1d685c687330eb490a4383875a0e0a1cbc3ad095d0dd61d6839881d70eb429f407d80fa03aa1b8c3bd01d50da61df80ea86c70eec0754361895a03aa03cc07901d50d5e25180ea868f12840754339877203aa198c3b701d50cbe1da80ea86470ecc0754321876203aa187c3af01d50c361e080ea861716fc07542e386a21a9a0cac443032908d611a8dc685b3121c50d42d78b421432165c7310a190b1e11a948a858b225c28642b98382180a157c1b30ca5087e130821f13690a964bb90d8853f09849ac89b4853b18649ad428d8c0a13ba072c0e5053a12dc146429d896e0a743a440e581ca05843d8429d87e6081c2209382852319145cd428b8c8a2ada040c08101d5) (ReplayFast.packedGroup 6 0x32071c0e3001906260c4800c833f067c006440b9a9a0032204c9a9001905d60ba800c82e305c400640e581ca0032202d0df00190fe6924800c87eb4c3c00643f392a6003210fc21f001902f605e800c813b027400642a9855200321f1c983001906760ce800c87b719f400643c3934e00321e0c9bb00190ede426800c8763230c006437d929e00321bdd2bf00190d9e9b7800c86bb3674006434b919a00321a4cbad00190d1646c800c864b54e4006431989aa0032183d53d00190c0ea18800c85ef50cc00642dfa2c6003216ed17b00190b46870800c8597146400642ab89660032148c4b100190a3625b800c84df146c00642698a3a00320b1c1630019097e222800c84a31104006424d8a7a003211bc539001908a629b800c844f14d400642038a0600320ffc5010019076e27f800c826304c40064199863a57a20cac00d124617ec2c541938a6600320c3c00d0b6613fc30685dd02ed05fe00684ff0b4e47042988666816302c4520417b833213ba0b7cd8102ce560c72a41678252049c7ab416580ce4932077c0ef0019058629d800c82bf0584006402387e6008a0adc97d1a96355a0acc17f001905560b2800c829f17cc18985ea829b032c5e44149ab4e508a09cc1390a3a0424089815d06a231320a2c4571a9904de1488b948263041c08789a706d2415a087c30d06e240ba083c3c11d4d04162f98313218903be29d81b681d7415ca7e903a81cf0d6416540e1808e0b2206ec1231dc9034655480b1149d033e8068fed06423fd2063d02b201640ec19081ef20ad02de06794ae80a714542e4400d85be002c28683db0272031c00680e100a6061c21e8047016e1efc130882f03ee1eec0b380c31b1e0552063c053030e26e418380152a9e08ec227400d80a619bc0068139018e061c4dc830704760052063c4551b4a113c414908525de061a05bc1871ada10fa05ac3c320560d14753406b80da06da029c053227a148c02987b70a1a002c0708167057e18f4285801509760f8c80380b500d610f205ac1ef0bce0204751406b8a1a0f6c29180530f6e002c130843f016e14340b382bf0c7a142c25d83e3200e005420a819303d2081a029c00b0a1a19bc006875b016a031c0b38015258216743ca85470a9250a4035841506b2101413080e101a21a9406e8749093212e402980e700ee03ac31681e10b1d03ae194824d09ee0d74415882d109e1f24a21840a81cf06dc0f886d32565037600a92c10b3a1e5420a8359080a50a46b880eb01020d5c06e8ea681a3002c286866f001a1d6c05a80c702ce0054960859d0f2a10541ac84052852098407080d1231635c407380eb80a652c40ca81e904bd039e04083571d460376630939f13b6476a068c00b0a1a19bc006875b016a031c960859d0f2a151c1ac840504c2404c1b5872d123a26b41ab8ff6818f0b9c25d83e30a164c6205ac66f001a1d6c286800b128e0b9c285863d1b9e02d405bc00b027102d6337800d0eb6142c22a83db067620746ae40a9894a2aca02bc251051901562ed8645216d00560b0850d00aa057c124824102c2039c05a80b7028602a474c80c70a0e03742f180eb01de00546e6822f045603440db90e90b6a05341728e5f05b90056077815f02c2015412485070152031c0738143016e02d412080dd0bc603ac179813928520d5474c80150c6605742718d230b9a157c33f8057216503be0b0815f00aa092428380a9018e039c0a180b7016a090406e85e301d60bcc09c942906aa052474c8387084e005434782270f59005618d8fc102f605bc00a40eb86aa148425a884b0a9a24dc6e68c3b0832050206ec15f00aa05841248d8f01b9039e0af80a901ce0bb480040e780aa141c073814f060203bc0af8241060a058405480c71a5a0c0c08282490cfe08dc313862d0d12468c08381f721ca043c6a480eb00ae18cc42f410f82be058402a80e71a5a092406380ef0a0e02a40a7830106060414344862d0c4e041c0fb813904820c1433f82370362526418b8e9900ee3f04032817b115652c419f84e509320d740ae8c391059041e07082e50efe316431b89af2ad245243f0815c81df057c02a850702c202a406380e71a5a053c1818301020a0c5c74c815101de0e2402488ab00ee48941fe824929321a24115862d01ba041c1728c590c6e126417981390a0a0d7441687c90262044c22a40ef82a2015428380e7029e0c0c054815f021e10ac27480ef0b8a0902087c05502c205440af85070152031c0738d2d029e0c0c1808105070e092412086270456037408382e520010416916950501f610b41c482410f9603ae070815d0c66209408740e782c20b7c02a8161018e03ac1c49169020a0514054850702be363c0739505085e13b407cc24106aa1f8c112815c81cf0e2408280e901ce31f48b4838701c2189c06e80f909ce05640ad84290452041c087c2e50efd041e2ac82ce81f337dc21140eb81e202a402a842d19da31f4a4c815f02c201540548e9901c21a240a08499027203ac1b380f905ed03ae18d833f06ba20b43e4958505b90376176810e818f01540548e991f82057c124824102c2041c063833f285205ea063c16101c201540af82490482041c6c78081012202a40758e6d105e0b943dd80dd018607dc179822304d23a1a054c16102be04e40b0815f01c202a4048808120fa)) (q (ReplayFast.packedGroup 6 0x1bf4872834b05d21b42058c2df01e9027604e80b101ba011c55a81710c422a8206ec09d016205c40018265040601ec550804701ba2a3c55a88c1156d03765208a511402293a058c0b1013a011c0af8163136a2a3c55b8ab50a2a0c7c02e83770b9102c60af80b081a3058c54740b1813a011c0718aa102c601a6068828500d202c204ec5e3051a000c12a8165013a05040b7800304ca080c27082cb0206454c1d7827f00160b8407c409d82ca05c406e8003051a09541328203017e0bfc1ce84f10bc6011c04e800b0476479c1aa9495045e1a3c304819b1dce3c9c0928ece81af0e5c4318398813b000c14680470bc6037412a816502e209942788203013a1bec17f839d01ad075e139810281af01dc05f800b047617f40eb91e706aa5254061822f0d1e18240cd80d705021ee413a87d3210e528456b83290ec10a067608eef024a3b6213ac0bf038a066c7618ef5024a3b6a0cdc623015e2a5c4e48ce482cb038c2f1828d000603740b289ad10d6011ca61865b033505962f1828d00060d2c3a381650b120a04a5882df049a1394a4f82810696162414685e30e8e0b9435e8274875b0fb41d68a311e250eb622e83ac87db3ba4795845f1e2d09d6005827485cb0ea40fe42818bc6011c001865b0d1e4aec071c26901c505962f18047051a000c0a083ed28fe019c0b2868f11064aec07184e505a1095606e85e3051a000c12a89db04d20c0c140834b293e08ec07a428190d6114c4d642558bc60a3400182550756309c103823b104909d611d82e484ab0a3400180bd22be0e6c1a585e32812058c1aa823b05ca366414081a984ea46ea06ec5e3008e0a3400180dd069606a42c4800b04aa114c0b884550da22d24974868e88ab0a341d28240889f090c227445393b6113a12ac28d000603740d4845308aa011412a4455851a000c06e834b03521624227445386961624001828d0076113e16f84408353000c1468453001606a206ec453051a000c00580dd0353258c12040dd83521bec2f1800301ba151c2c28da681bb06a40b8800304ca178c0058203008e0a346bc8393040e224402283ab089e199406e41a98bc60a34001886b135a09a41818d7903520e4a229c28d0006110410181db017e000c0ed82030016011c77e844f8c4602bc2aa82852a9e33920d5d003024a3e6206ec1ab01ba38a2226c31d063e2d5a224c7470dfa093a189c313207510e601d930c88630c4c81d843920390c4e21883128823188c0588aa086270c4c81543bb880e2a3c5238ab500ba2ada1d7c17127060f020c0c18122060eba1d1c3bb081d0e860ff8264871b0a341f1432182c2412a155c26902b90a360b082a30e7a0a34155838d0642412c74e8369074640921c6c16105461cf414691ad04710dde52886eb147d0c8615585d285f7058481b42a382c24002150c45908490a4e5eb8292853f0ff41ff817707420082132c2cb052209320b9d02502e6412a12ec2eb200108e6825903706723a720b9c321206d03360ff89e0812b1d5449184ef27662e8c17a838705b901e6826802b82c200ac758903f06624172015c02b1d6241341b8816120b900ae11c802b019a025487a903100f209742c6817284bb43d47ef825d2ab246147d5906b00b61f9c3ef83a3059611cc09184250b1a3e147978fc5256a00942b28545030243ec13187ec84bb43d47ef81db20aa4124208810b20d60974963829f08c23eaa12ec5a3059613bc2428fab0546016c3f588650246235c7c2929b20c901e603c9030847323fc81840cd9c0e37742bf82a0812b00ac7408ea900f315fc11c90fe805701e47408d5900563a8474a80cd1d5e4a6c721890903b61044085906b012a0b2c2778485024a3942066ce951ab203348358219821616d487d80050719042e0ed841105f503360158ea11d2a35642de88ff03b6104487a8e65012a116c165858d09de05cc242807d1ca1025614f92c708c23942015c8ff0746163472d856d08fe394423e906b08e60aac165845b1ab216f42128e2d21ea00ac732817300b61f9c3ef818104c601f4757909504c901f638e810a80f301e40b0904c80f30974186808100f201f48228095059637ec87a8fdb019a1e441c68f81000e00140918377046e44147d340cd8596116c18690451bf6020c04081db0822097c277848915621214835830b1f4e08fc09186911f024a6c82d4095a19a3f6c2cc92c71242253491e8fa7083e3d3482c8f290432025406643a3a1fa0e8c2a2823884bb16f412e81612045111e0b18260888b0c6c40b444385da2dd4175427785da09dc175443fa08e3a74198903682171a4411f40cd819a042c3da40cd82d61e3c3d980cc821f169c0a74107820e043c82b8369205504d60ff8134886b10d421f438ba23a0e2c9fe838d0a8a501c103444184d20932215c1db085613941264435886a400c1878fea886b0e541908434887f10fc7f941fd82ee07440fe443f9fca0d8c7f842898be60a242098c76887b02e405f809b07f110ee7b481251f3510a6214843108730d8c81e44359fd20cbc7f2443186420c3c82b4429a03a0f0c189c32f205d07c60c2831303e110760ed90ae883307c411d90e2882715f43ca8742828b101c670400d828a003214bc2970019103e86e800c868f0d1c006435f86be0032206ccc100190ee61dc800c87e30fc400642ff85fe) (q (ReplayFast.packedGroup 6 0x94407c800102f20e540ed93c51d3209c413e813f03560c6400595e283570a3424c82d109ca18242a281c105d6149c0d5812f048226d4228866b0a2607cc08481d303e2083c2cf820d01560ca458c41f18fe61fe442e907708d213149c58b39162250dc59e41d383a6434c4158365151d074e2cf820d14820cac54a41ab85ae150a0cfd2a905b904b60e080f504a203e408e804b02ee161c16e819f052243a40d5858705ba09440e78291051a070474c949b02aa0bac096852d00ae09220d5c0f50382094408e80f902ee161c16e819f052243a40e0949b02aa09020cfc1d3033d03e60ed80f8823b09440ed85ab079216040bb80f987fa14c49fd8404809703d402583d50522439464a403f84a200fc16e404b8382012c12881c102820e1c1c492a9269e54141f940f581ea086c07c90f50382485c64a403f807e10f207cc36d043603d40d581c1242e03e410b816104d903e60e0821b242e03d40d580f9051a041a07cc1c10436485c07a81ab01f212f408340f983820bac08f821b03820bb4175921701ea06ac87a821f01f207c408e8299127d087e0e082eb21ea46141a88442843703d487a81c10122004a10bc1c1012206ac07a810683e30d3c22140f98282000c0e0824681eb06ac0e094fd0b560b2c0f8858101ea000c0a7800301f107c62f8818d0bdd03d60d590ff000a0044a7e929521ea076c0e093f507f210b407a829f027a15f400581f1235609dc80041ab8382085ca7e82cb0355085e2c681c1034e43d400941f1a5e64614165824c8357473c0c691d0834f019c91a419fa3c205020cdc361034d06361468302830b0fbc19e417d85220bfa059c56d016502162db840a80a3166402881f923b202120b8c1db036643a40bb801107fa55e20b2c1bf081e06320a6c105021e51da09ec5ab029d03ae38d806725ae04f2063c26907e502ee59f80bb0076031c1c883cb244e464424987a723b607dc3a485f4818f0d5c22340bb81760d8c18780c7024a06ac1d38f94818f02ec18783631fea019c8f883a71ec502ee7c981251ebe47c40339245086901e6001844a808f088c075400384be000c063815f008e02040418077223a053403c80bb235244041af40798006097c02380830102031c0a6911d00ee1a1c03c86810182058c0af8aa11796103c1dd83c2829b0d8455985e514ad02ee001804700ee031c343807902c2057c12f808115423dbc19184071ee63b3405d9100818f0584001804700ee04c4001825f008e058403b88ff02b1011e0af825f00061a34345800b029a31d48d68161008e4ff40b281bf081e05c406383bc82e34e8c9194165808e000c12f8c7502e24b5c033813d02ca0b2477f417182e205f2023c00304be011c3a3874925ae05c421c817d80060c4a0a6c16100061a3412f814d020d05c6001825f01224ff40b285e5085105961b08d1507662acca2e8ce2818f000c048825f018d038620894370509031e0708361018d053647f83be82370a343a141018716050207fd4fd016903e614681c1012203e48fe855c81f30a340e08131051a1ce41449295016903d6146832481c74aec974870e81bb18f407f9012819710dc79d4057a932015a058cb112b82327204ecb3919363454671847117d102565478aa114ce2ad42388a4680af399c02b80032001015e04e82910006002c34786590caa50a4137875500ae057c9608415048202fc0f486d3036e1a742124057813a002ca14802d00ae0bac17b82bb06a60a44137815d04521ffc9a4809480af057c00181e903be0274148821f0932002c34786590caa18fca14802d0cde02c402b81db085e0b741e3838725820d6436982f50daa1a7c3bc831701ba04240718ae3148e032c4b88b1081c7038c64d8c6f1566046c68a40e381c603e407a8a8301962ef207cc14d151d03d619d94cd105220ac416885d0fa61f240be82591f8203d44458cda81eb02ac065826a81bb0d64137815d01860374071c0e301ea0ceca66882910561ff43e99173279e09aa07aca8f193a2f241a094bc81c731344b88bbc81bb2c444b88ae28163027414880030d1e196432a81bf258210541b581b680af000c04e829100161a3c32c865504de50a43aa80b106a60bdc16982b3066e1d8c9a4822900ad02c60f4829104de00b4001822925821054a4781b7055e4a9c1c9409d8006002c1379429005a093410192c106b202c489e8cd9013a0bac4b181e922a6081c1d5816e813b002ca1482410006002c137824d06b21a3ca1480b119b244f405e848d25821c0432a875104060d741a2863f005a02fc04e91d7199e0eac0ae80c31e0e02fc10d8aa10c4625c42aa409d84de09341018345013a06142d681f08163000c137824d2582080c1ae83450d1e1964016824f296251fc20a82df2566081ca47910d23ba48a404582e3002e0404118809d817e190411e8efc805b000c14685e3005a09bc1ae894707b60edca3194b1049e02741a5868f0f020dbc0cf821703d20f0204ed4b1114e51fa016c09d00060a3405e8351277a02c41e0834b05b60aec01640b1851a000c04e8269060602f49de85e301620b5422440b181ba178c146809d008e316416d80b081bb178c1468003013a09a418180bd277a1514127402d8bc60a34001826902ba09e401640b180060a3405e85e3008e09a41a893bd049a02c4a588c270aa2) (ReplayFast.packedGroup 6 0x3e7c2cb856b015e3ea40188f57070a20e47cd88870072450406b81c508b611747c8921b1f6900e60128e55013e3eb40578fa91f4a03541ee8f9d1f360e1441b88b907a23e7c2cb84a50e420dd47da805f107e3e42018c00f1f1a03547d280251caa0f447cf83dd1f3a02bc7d4809f1f5a00dc01c808b00ca3e440e28031094a03a47cd8287010900e60128e5503d23e6a018c0330b2e15ac8a0888710720e62007c0251caa003c7d980931f35003e0128e550072027c7d680d51f4a0f447cf859707ba3e742b580af1f5236ac39180f51eae00c416180d70382116c22e8227046e022c4d794bf1f6a003c9a48f3709de10dc8948fb081eb009472a81e1013e02bc7d280d5004a39541e889af07020a0c7cd4025815e01dc0b7809f1f5a3e9403b80251f3e02bc0118fa900064e0c7d980f51f1a072443f8b3f110a21ec419824903aa09143a78f9081eb02bc04f8fad1f4a01dc0128307004503567d280f3013e3eb41b1832f061a3e747cf832d1ca9027e7d28003013e0fa422540af82c23e9204fcfa50006112c1f28b3f03d620cc124407383de3e6a035c683045e05fa01ec03d296602e2030c06100d501461ec8fa48087057ca3d40259caa04741e68e551f5204a47ab8e5502c23ea418680431f6a16d41e28f9d04a202bc77580251b562cfc113823701f601440398f910b3215d47d98697013e122495684ee813f04b4153809f1f5e3cdc20380d5154101ce0218fb500e61b5a057cfa5015e3e4407a83cd21e903d67d28e551f520c3412880f4815f3954057811d861a03ce0b08fa8815f39540e3859904a20f341e28fa91f3a00a42ba8fb3167e0a1c079404387a20f34128816f008603d477540518392071c7c68f9b1f2201cc0de4043879a0f441e283cf1f5a3ea4390816f1caa047402881c9038e3e347cd8f91008606f2028c3cd1f520f3c7d6822707a20f147ce816f0b2a1b5472a80290aea3ecc0288f9121ca2e742488b3f01f60a1c2db40519caa00a42b585951f521c840fc888710720e0c0578050823b3eb47ce856b005206e40398f371f2203540e3805081f703ec1e78fad078a3e741e88e550052094459f8fa902ce000c6d58007000a00f40218eeb1f1a0724096813f1f6a165408e85751f660a1c6768102827f1224875412d800644a49c28fb11f5e19c40a2411d839215ac01485950e4207e44438839070602bc0ea80511f2103ee7d480fb07963e741b183a71f5903ee7d48e5506e20c347ce8fad01f307740b740f582860732077c17302c210c2074c2f323510326130831913690066001866f0fba1f7c43d8887236a0b32000c00101d1004e1ab82608003004c00c80010192000c21f40c98026031a00dc2510191004e00c8001003603bc0b0816303824ae407c8269070e0a440e0801301ea08b487b8187055a004415040f5823a004c00d828d0032070434780f505d60692009c01b0032004a07cc01b0032000411c40f58016062c1d4401b82c60704074801b00b20b2c001828d000203d48e693f90b521a2407d9001092e047c17540f581d2070400d8001003203b600181a081d3058c08e401b80060f7c00d401983820064058c1630481016614684bc803700b42e885d9025900660e0808f03b60244132805903820244047826906aa006c0b183f102ba018c910882524ea0e2421680b1023a0ea40d8801881630fac215401b84d20704048801b0382018493a822b003201660e08059018e024202cc36d051a070417580b103620162058c28d05da0bac12b834f01220a441f0808f049250a41d4870f12da10b202cc1c101d20a340e082eb0a9e151417a819305da095c1a78091052209841f083eb011e01dc0008035271a10b4124867f025e16ec36486d5057601640ae8317018603b40588d19167a13f41bf8ab6816350dc0588a8e81db0a340768d1526ce326a076cac316b2570469f40e9851a0bac0c9834f2ab903260ed8264811f0944048401b87d60fca000c0f500020f1c063400181ea006c047800101d203b4064836d023903b616884e507e503a612881db04ca4392047c01b01ea094404783c907a610aa047c01b01ea03e41c380e9073616e404740e983b605dc1fe82fc811f03d4016800b038203e40d380011cbe0bac1c3801b071209440ed808f2a0a48b40b885b506a218cc221408f81ea00b400581c101f2069c000808f070e006c1e383490d920e241d485b5073e03a400b845901d903a60e08e5f011e008407480ed84d2108a074c2eb01da03a447e829481f303d400d800105ba4f1c00982d109ca0f541f9401b83820e3c07a813f003603e412881c1048205540a08387084e074434741558382006c12080f5027e015c01680f9000209441e3829121ca397c04782eb05da0d3c12b812f02aa53ec0e8868f04ae076c20d83a90b6a19ac8a7804a82ab439436491470a5a43a40e782ce827f006c08ec1c10491006e0e0838f01ea03e4000811d0522439400d411d800203d41f98175194d03e607a825103b60e9c1e483d3023a03e2096c1db02ee1eac2f6411d82aa09944ab40f981ea0f242d5825103b6070407c81770a62189c12440f987a60f24128857b0649023e047815a8003070495c8000809709a42774001838203d408e804b04a204b41cf800124ea0502000c1c10a8a0e6c1cf819f27f60b441ff85b50b62)))) (q (q (ReplayFast.packedGroup 6 0x353a059c28d074902c60ed8d8a815f0a449c7401382c6004a054c1c90165027e1468412812700545bc408b802a2e52042c0150491020e146874680f70a8c0d7402d84d206340164047aab20092016c28d005a00bc023802501061d1c891843080df08ec00a40699636145c32292fd018601bc03482f906862bfc0fb826110d2233c8698a2480d32c6c322806880df2c6c32282ef00d34c1c2fc88d280bb215c44a806f00d22c6c322805c80df2b7c324805c80d327ec31f836680bb215c44a89fa80ab09a414684eb0b8606ca029c3f3004901462f38014808f179400a404183d2092201fc06f00a100760b09052802b058c02380b1007e0054a14801d159e02ac5cc8b9b00ba2dca00ec04704d2010402a801b04c20c0c24c803f002a007464e8b1100fe5704a2880c30faa04e4a5a401d80aa010400d82610a26000c00e802d007e005418d8053088a3c7c19f863f0d1e182468a81bb1671014e023836510561f4c0588015007e50a41788d18808f010402a801b008d0106058803f002a50a400180bf00823c940348aa08083005411e8003002a02fc792403f81620154016808505d60d3c1768753081e04bc16b83330c4a19cc2018451044a09a40c481ff0ea641d4155401d803a01045b482cb00aa0f4c2ec85d1005a02c4001824d02a2137c5ce803f05d61c1434481fc807f015400e83d3007e010602a801d07a602c401683d700060d5415585cb03ee0bac042403f802a054401c91a7167d007601f80030082054402a817d003a0982020c055007e02c41aa802d042a000c8c38151044a08ac344804100a6098c80082eb0db20a6c74e8fd7209a3f042b980fc80a7015401682ed05720372020c055230e174401683a3026a0bb43e6403f8d0600fc02a85d1005a000c1d182ed006d00fe05880410006461c74e8055005a1a0c049829b0d120f7c1aa82ab042a00fc57b81e31f8201ec0458263013e03f4029409f8af215cc818408b80aa00b417680dc807f000c020918701623a74341868900aa0a4413083df06aa0aac52b807b1f8200fc964407b8006070c029c08b223600da01fc0b100aa00b41aa80152852000c7e0803f010a2a8436c8ab303e601ec1f38a40808301040c7800301620d54155923b085609a41f18055005a0054a148683012607dc130809f094a08741648d17089a014c22e8f18813f000c8234041800602c41aa82ab030a010488d80b106aa0aac00a8709191501063418003030a02c41aa82ab00aa00b405b80930c6607dc0208261208e2bdc054406da52a43fc03682aa8127000c1758036811f38cc74384371d2d022e48c8fd0810f000c347408580064002041c02f051a44744848748808f09840168047002a01f65598a8f00f7291c02cc9e3156d01560488003005600941468059023e0972023c00300ae4b04048802b004a120402c4013928e004a017c28d008e00bc02a80738862019e366802480ab00bc023828d02b100be01792c7004900be02a81e9005d0156048802f808e0a3403380550596076c126802f004a04c424292a480ab112c08040478e6601540f5829728ee31e4039844b0002011c8f48297010204dc7594073851a47a40154055a3d2019a023c73900aa03241ab85bd051a011a02ac07b00a9019e1468003005501568f4828d005601e414691e90056000c55881eb18f2251c2de800114b6015452a4065804a4a541a3405b8112021c0104043a8f6102a018c8b910f6169401840379fde032c7fe40338ada0602018d21302260dd2014c02507a2019c007802923ce3df40929046805300941e88067200202249144025804a46b401980310052009402180371382033a021c03102c200e621d900a806700c40b08025012207bc05d900a80632d140124029804a02440f49001004a4ff4012816127a6107c183802920ba3cb41048fc2805300948d680ba804b00940b08025005216f411c80311d3a003c1b49025230a414c019940320a100ce1b490250b1a3f040e4828d097a116c87a807d1fad00c601485bd047200942a28e9d06d2409495a881080533a74012904b005246cc40a4029804a06848c2905321ea3f5c87f90250052003c041881500b640043f687e703ce098c3ef86611f810096012802b887e072c015904720960c3474e402ba9fa0b2c12681db223900960128107000600bc007816f25360114018835706c2049c0648ead077e3ad4165858d04324f642b48e5d1d6e1cfc248802b037e05a42ca86911a1e34542db860b04c62292018c107000600bc753906120ae0ce4041808120762ac49ec802b0ce2417c4ff844b247a3f74085845b00fa418a012c025072a03e405a4025801e00cc0128031000a4402019d03b29fa116c001813d0e363a9c0078b3f01061ccc39c906320c21a4487a823f1fb900c60019389016a04f407f82cb02de2cfc3998043092100960938e8e801f3e94001800f04a200947d680311f3e440409e83a7000a0a3472a8fa906e24e247ce40319f4a003c12880311caa0cc40794031804a3eb47d2800f00e6023a012cfa501e63e94007825106c60cbc1868f9d1f3e0f2c72a400f9f4a027c7d680d5015e3ea40128e5507ba0f447ce8f9f0ad6165c0078f8d006600c47d987230aea035c0e2845d1f363e4441f8fb480633e9406a80251caa0f747ce800f1f1a00cc04f8fad07a2) (ReplayFast.packedGroup 6 0x46001800915622a840c88ab4801309a400883f300120044011400980320044068835b006e4b1c0168009033a00ee0018244801309a43aa81db05b2002400181050f2a283c122402d800600dc9638019005a1b34077810528c6277a01bc01909ea00dc031808d007600b40018019128e004408291ad086900de0018269002200644a384f50eaa076c01b8105090e00260048206806f000c00c8947002200dc0878158806f09a43c18018806713d4011402da5820062015c07302b1009e11183572075008e13480528023034414680110032039c15f810317960d6c010c00301824b047b481150442476a00cc00301a20056558815f156e291c145819880230344005c00315622ad46d4815f148d00269528022800b006c012400380de057c0028163001226d40088021014a00ac02b801900ce09a4181800b02a200ac02b802d002a000c57b808907c20b441ff86330e2607ec8294021800a058c0048011136a02ac00cc02b00ae00b403e401181aa02fc001800b0056014406a8011039e002400c82690606076c005802b00a2000c03890e9009a15448a78df709dd00660058163001200ac109811703b600448d88153000a014400a8003016e06dc21e884724ca37dc07095d9062a0cdc0f08230802309a4005802b00a2015c0018e9f010e02fc1818b491bee453c212400980160544002802b00ae00b400a8003003609940fb811909be036c0a580090e2200440f487b100b6078405185610c7a00dc77e4011800600ac148802d00160544132801b000a036c0fb805700121c440a580510282475c0d68af715650026015829100a2000c2a2839b015e309c16f400582c600ac013818904c20024002812a801300ac02b8046800f1d4c4a140058056062413080270006002c0a880bf002a001420781e915ee00ac02b802d04f62acc02c8a8e800b09a4005815300560624130802700060f8c0a880bf0ea6005430486250012001c00289db04020ac414d82bb05a60adc0eb83150ece00dc33f802b002a022402880570382000c04a81df178a01241e38fc1011e3c74788801904ce02a2004c0090016054c015818902a2009c05f875300a200540e080030cde44fc96f81cf02420ac401082bb05a62d8c008831501461d9c274891f0866164401b81e91e3a08cc7e08267006500de0158051005a0b24318819680231d4c0ff8305014257641fa40098016054c3a9802d002e0024008811705ce103c199862504021fa2018c2691361009e015805100ae00b438b812f24160372007c3510555002e04e802b006e0f8400580031d39002e001900104d2025c0078123005a02f40158057007e14b40058261021a0444030809d006e0f84037822900a200540ea81df05a60ad41598045004e183c7058030808b09a41148f5b12ea00c6022827f02f61de41c94027824600ac00a81c10cde05a4013804f1116221c442878f0062029c7ae88b51df100fe007809d005600dc1f083c7017a002c1308051002a07043378075007e025c232901503aa077c2978fc9006222140274097801e048c030809d005600dc1e380151eee3fd4169815f0205018604e802b006e0f841e380bd001609840288057005a000c389800f00ea00fc0308465206d0186005802b002a0704016866f208240542cb81df05ce3f241318027006500de134806f013a00ac00a80d7012e0b74058867f07fe01840ae809b03d20f5401b406180560144001806101a5026e00580d70056025c16e862f017a0984037805700060d440ab800f15ee044c1fd8a88812f035c037802b00a2015c00a809707fa026c026866d0b6202dc0af80b8812f09a406b809d0452000c1fc80c90d32057c03780968193035c00183f90c5e18b4037809d005a1b240af8097a93600f404b82690cfe002c0158051005a00540ae830906020d4416082e7282a00dc1ea80c881af035c0af80be81b701bc015805100ae4ba406d40e184d20c4435040db9692021a06bc15f0056015c05e800b04c2019c06ac0031e49027613480bd0056014402b802d00060fcc1f1824d136a080c06b80db0e26002c0378067017e0eb406a826900060934101802b07e60f8c028802d23ae027206dc26901ae000c1268203017a0f8c4da802b07e6014402b802d001601bc03380bf06a20aac06d808701c6466404ec1ad0139036e134800307c626d40158057005a4bd406d83ac81af09a400183e300560fcc02880570a9215442ab806f0c7619b404340bd84d200ac0288057005a000c148801b031202f424880d701c21524382806f0c7611ec04340e184d200b4015800302fa0e6c14880bd0922015c38880d704ca0144037866d127e021c12188a701a9035e1348003005605f41cd8291017a12440288057005a155c2a3871100de24fc22780d58052050204ac06f001600b4550827b287e1f5c3fb83b5057a07d453040678016011e01680e1059100ae0af8003008e26f4015823927f20682023c06702be011c134806f001600b400183e30606025404e8081047a03ac713406781ae01bc00a80670d0607ac9c48243006d019e06b806701a90376016862f0e2e04bc04393a30cd9035e00a800301da07b48d681a28057011c01540d5800608e2067c2d302d9032e1fb81a280bf096c149403180be00c2064c419002902ee0ff82a4806f000c01b40b784a2)) (q (ReplayFast.packedGroup 6 0x42418e8f1f18e6003c061807c800b00440008077000609842528005181e03dc09987c70fa602a2002c011027600140ff875300060004003833304c2129400c8035264e00f405c801707fe02f404c80872692116418a806f00be079492540078022000c01440018022000400a83651056434c3e9882910ba000c13083271e3e0034252800500ce009c04a80a91862130c26280f10666051c6398257000e07cc504820b0c1205e4163828f0d4a0b4c1a68b9a802b00440018261094a04ec00a80bf0033019c01240158026004400a8251064e00340018261000a1d4c00080c7193e145436e806700320ccc207860904221fd45b98bc900361c4c00e40198276040c2108f7c801b00440028003002a003400c802984c21294033813b017e009200cc01303fe094406092c10b5e10540db8165082e0e1c2fd8084801b0044009801500060984252800503fe00340668019068a0f7c07380c1258216bc01480ad0bf647d41738085083601ac04d4029802606fc34b80ba803304ec12883e5017e019c796400d8b7a000c13080050002003400c401b819e06d200cc011193e1b7485c400d802212941b2882f105a22643ce86790e52182435281be80070044000800306c200ac0068011000602041b08028801b004c00c800327fa024406491e900f2032a001c02f00360a44002813b00060e841e8800d0f6200e2017c02f00320a4400d800502de04ec0ab875322b600ec033822503ae3c1a017c01b006200ea00dc01b005e00ec009801900ce0014019808d1e0e054c08f82e7066608d40d482d6806700cc0a8807e8067004c002811f081e0b9a017c01b0006019c783401b803204ec05f4019803600560088361010200a4922801106c200ac0004005800a00040388c9c800b00441938365105220ac417882d10ba1f4c3dd87c92786005403380950152130c2628ce5003200141308f1f1a320d6496086d5011e11aa00cc12900ad005603880008017004c07891db0016030c408807c800300040268015008d0006008804d063a009c01980e7012a018426184fb13c617241b98019006e1b54024811f0f8a49c400082d3011500ae008830b0642415a014c4091d39007e3e480058022006c00f8004804b3cb40b08f2480470044009800b0162031200fc10901a1004e38d801182c6004464d80110026007c00d802f003e076c146815f000a054c015806d013e010416c811b0046491405a4023805e0a34384864d1915007e4a3815f02c6007c03c80b70045007e00f80b7128e057c0b18023993e013464484110c2a327200fc01f02be058c0118163004a007c0af82c50052014464e8411015d00a60498b7100ea2dea012c237003e0a340af81630bd2008c17080b3081a1bec36281b31b3200940728b3f0052022402140258072322c08c848700b6100402540238842040c64480630f51007e0af81631621004e00981630022057c00f8b110ade322200fc1630022057c58881630022007c01280a31939007e038801382c60134008c0110026007c0af8044803f005401f8046802b13f404a40138022007c00a80ab002600bc27e83651056421c84b86a500f5004e18f907f02be004c59e40158022057c00f8013007e441c5ad80671b7a312400a81db051a02ac0118441137a00ac20f8064802b00541708f06803f004401f815f017e014c00f804f014e3392027c15f003e441c18d8163009e0a144a380c128c64b04130863f01421b54089833b1aba288c4af8829105e05ac40988990cea19dc05286130c1601544b5404f80e2014c05f80a51e65007e00c80730032007c15e8f3f067e0cec04e9463009d01560898253144500fe01f815f058a0a3405f810300aa18c400a8f2d02523c1c0f48e2e80ab02fc1258ed6807f0b140af828d0146008c017802b020649146454013a8c6251c14683b1004602044ef80131d4d0046008803e804f019c6de401182c6016401383590016015400880e701864b04155806984424002005c16104a2002a02ac05500e23452013c055063a41fc68b4025804a0984963822305f6009a02cc055063a41fc02c856f19f5016602a805902be15bc069405982be039c1648dbd0ade308a02ac15f167100460b1835906f601642d78011012e3d2a005c0b100150106146915f00aa1bc41fe804a805700bc146802b2246020a004c0690011000e001804081a7191c00440d183360022064c003027902f6134841c816f09a41c640b180060532057c149001102b61348194815709a41dc40a983b20022053c29d001102060408008814b000c10240a384d20aa2050c1830011027600184a681371dfc00440978006045204ac9850011023e13480d90011023600187ae810f09a4965408584d20aba03fca17001101f683e800880eb24bc0044073a8ba0022038d44f001101be134869880cf02ac0044063815a0022030c0031a250166134878880af037c0044053800618e2028c07f0011013e0018c82809b000c64c4049800631b2023c0031a2101160018b36807f000c6874037800633fa019c003185500b60018b16803f000c5a940198006338200ac35b01090046001816104a2053c005c033005500260b18a8f00060054005801100122a84541837d066a237452340118006004419d800915622a840af8a4709f61df400f8a751052039c84285db156d) (q (ReplayFast.packedGroup 3 0x1c0028365105220ac4179085210e2264001861711f6451433a867909861c7431f932501822cf2001c00100062cea003c0010089000e0af80010016000c587800701ce0044016805d0011002e00380e700022cf48838044800f057c0018001000e00140228013018218fc0818365004220bc2fc93ca800f00140008b3d008a341c57a400382be000c002c0011621000e00880010006057c59e943706f2098400f882c8007004c00082bf01ce4b04022810300460084128806900150006008800304c2000403b800506ca20b43e482590212001c060809723b5001e008800500060984000807706ca20b43e482590226) (ReplayFast.packedGroup 0 0x58c0af80110002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33515 : (runProg 6 (evenMask 217) (s33515,get4 s33515 0) p33515).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [12] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [12] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 27] [12] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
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
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h22 h24 h28 h39 h40 h42 h64 h72 h76 h79 h80 h86 h88 h103 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s33515 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3539,(R (R (R (R Z7711 u28 28) u40 40) u64 64) u128 128),(R u1 Z6 1)⟩,⟨(R Z1091 u86 86),(R (R Z4670 u42 42) u106 106),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨(R u109 Z1917 109),Z5583,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2719 113),Z6648,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u12 Z159 12),Z3773,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1346,(R Z4840 u72 72),Z1346,Z1346⟩,⟨Z2225,Z5701,Z2225,Z2225⟩,⟨Z2872,Z6843,Z2872,Z2872⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4036 u72 72),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u93 Z1484 93),Z5129,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2358 109),(R (R Z5840 u42 42) u106 106),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3037,(R Z6986 u28 28),Z3037,Z3037⟩⟩,⟨⟨Z907,Z4464,Z907,Z907⟩,⟨(R Z1734 u42 42),Z5376,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2552 113),Z6160,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3255,Z7273,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3591,(R Z7742 u40 40),(R u65 Z34 65)⟩,⟨(R Z1173 u24 24),Z4702,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1966,Z5620,Z1966,Z1966⟩,⟨(R u22 Z2754 22),Z6715,(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R u65 Z239 65),Z3842,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1376,(R (R (R Z4869 u42 42) u72 72) u106 106),Z1376,Z1376⟩,⟨Z2250,Z5738,Z2250,Z2250⟩,⟨(R u113 Z2939 113),Z6864,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z562 u76 76),Z4155,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 (R u22 Z1505 22) 29),Z5151,(R u29 (R u22 Z1505 22) 29),(R u29 (R u22 Z1505 22) 29)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z5856,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3060,(R Z7013 u40 40),Z3060,Z3060⟩⟩,⟨⟨Z962,(R (R Z4525 u42 42) u106 106),Z962,Z962⟩,⟨Z1811,Z5406,Z1811,Z1811⟩,⟨(R u49 Z2589 49),Z6272,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3337,(R Z7370 u40 40),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3644,(R (R Z7796 u64 64) u128 128),(R u65 Z68 65)⟩,⟨(R u88 (R (R Z1248 u72 72) u86 86) 88),(R Z4757 u72 72),(R u88 (R (R Z1248 u72 72) u86 86) 88),(R u88 (R (R Z1248 u72 72) u86 86) 88)⟩,⟨Z2067,Z5646,Z2067,Z2067⟩,⟨Z2791,Z6758,Z2791,Z2791⟩⟩,⟨⟨(R (R Z299 u72 72) u86 86),Z3875,(R (R Z299 u72 72) u86 86),(R (R Z299 u72 72) u86 86)⟩,⟨Z1404,(R Z4901 u72 72),Z1404,Z1404⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z5768 u42 42) u106 106),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z2983,Z6903,Z2983,Z2983⟩⟩,⟨⟨(R Z695 u16 16),Z4184,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1564 29),Z5179,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2492 49),Z5956,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3100 u128 128),(R Z7125 u28 28),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z989,Z4567,Z989,Z989⟩,⟨Z1838,Z5527,Z1838,Z1838⟩,⟨Z2646,(R (R Z6448 u64 64) u128 128),Z2646,Z2646⟩,⟨Z3403,(R (R (R Z7545 u40 40) u64 64) u128 128),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3722,(R (R Z7831 u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z1304,(R Z4815 u72 72),Z1304,Z1304⟩,⟨Z2199,Z5671,Z2199,Z2199⟩,⟨Z2831,Z6811,Z2831,Z2831⟩⟩,⟨⟨(R u1 Z408 1),(R Z3986 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1454,Z5106,Z1454,Z1454⟩,⟨(R u109 Z2316 109),(R (R Z5798 u42 42) u106 106),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3009,Z6923,Z3009,Z3009⟩⟩,⟨⟨(R u80 (R u79 Z807 79) 80),Z4370,(R u80 (R u79 Z807 79) 80),(R u80 (R u79 Z807 79) 80)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z5345 u42 42) u106 106),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2520 113),(R (R Z6028 u64 64) u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R Z3182 u64 64),(R (R Z7240 u28 28) u40 40),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u88 Z1027 88),Z4610,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1859,Z5558,Z1859,Z1859⟩,⟨Z2670,Z6560,Z2670,Z2670⟩,⟨Z3495,(R (R Z7622 u64 64) u128 128),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3559,(R Z7716 u28 28),(R u65 Z21 65)⟩,⟨(R u22 Z1114 22),Z4676,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R Z1946 u40 40),Z5589,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2734,Z6660,Z2734,Z2734⟩⟩,⟨⟨Z183,Z3799,Z183,Z183⟩,⟨Z1350,(R Z4847 u72 72),Z1350,Z1350⟩,⟨Z2232,(R (R Z5718 u42 42) u106 106),Z2232,Z2232⟩,⟨(R u88 Z2879 88),Z6849,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z512,(R Z4047 u72 72),Z512,Z512⟩,⟨(R u93 Z1489 93),Z5135,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2365 109),(R (R Z5844 u42 42) u106 106),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3043,Z6992,Z3043,Z3043⟩⟩,⟨⟨(R Z930 u86 86),Z4478,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1751,Z5381,Z1751,Z1751⟩,⟨(R u113 Z2556 113),(R Z6191 u28 28),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R Z3261 u128 128),(R (R Z7291 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,Z7749,(R u1 Z39 1)⟩,⟨(R u88 Z1179 88),Z4709,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1971,(R (R Z5633 u42 42) u106 106),Z1971,Z1971⟩,⟨Z2768,Z6724,Z2768,Z2768⟩⟩,⟨⟨(R u22 Z259 22),Z3852,(R u22 Z259 22),(R u22 Z259 22)⟩,⟨(R Z1383 u28 28),(R Z4874 u72 72),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u12 Z2260 12),Z5743,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2950,Z6869,Z2950,Z2950⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z4164 u42 42) u106 106),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 (R u22 Z1509 22) 29),Z5160,(R u29 (R u22 Z1509 22) 29),(R u29 (R u22 Z1509 22) 29)⟩,⟨(R (R Z2457 u16 16) u40 40),Z5861,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨(R (R Z3078 u28 28) u64 64),Z7017,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z970,Z4531,Z970,Z970⟩,⟨Z1815,Z5410,Z1815,Z1815⟩,⟨(R u113 Z2603 113),Z6288,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3352,(R (R Z7382 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z87,Z3652,(R Z7803 u40 40),Z87⟩,⟨(R u88 (R (R Z1253 u72 72) u86 86) 88),(R Z4763 u72 72),(R u88 (R (R Z1253 u72 72) u86 86) 88),(R u88 (R (R Z1253 u72 72) u86 86) 88)⟩,⟨(R (R Z2078 u72 72) u103 103),Z5652,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u39 Z2797 39),Z6769,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R u39 Z307 39),Z3879,(R u39 Z307 39),(R u39 Z307 39)⟩,⟨Z1409,Z5076,Z1409,Z1409⟩,⟨(R u45 Z2300 45),(R (R Z5772 u42 42) u106 106),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z2993 u106 106),Z6908,(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u80 Z711 80),Z4262,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1581 93),Z5183,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2508 113),Z5976,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3104 u128 128),(R Z7150 u40 40),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z1005,Z4584,Z1005,Z1005⟩,⟨Z1847,(R (R Z5535 u42 42) u106 106),Z1847,Z1847⟩,⟨Z2652,(R Z6512 u28 28),Z2652,Z2652⟩,⟨Z3434,(R (R Z7566 u64 64) u128 128),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3739,(R (R Z7842 u64 64) u128 128),(R u65 Z125 65)⟩,⟨(R Z1328 u28 28),(R Z4821 u72 72),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2211,Z5679,Z2211,Z2211⟩,⟨(R Z2837 u103 103),(R Z6829 u28 28),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4006 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1463 u76 76),Z5111,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u109 Z2322 109),Z5805,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3017,Z6930,Z3017,Z3017⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4402,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u88 (R u80 Z1640 80) 88),Z5353,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u49 Z2524 49),(R Z6057 u28 28),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3205 u128 128),(R (R (R Z7247 u28 28) u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u88 Z1032 88),(R (R Z4651 u42 42) u106 106),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1863,(R (R Z5569 u42 42) u106 106),Z1863,Z1863⟩,⟨Z2674,(R (R Z6568 u64 64) u128 128),Z2674,Z2674⟩,⟨Z3501,(R Z7690 u28 28),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3569,(R (R (R Z7729 u28 28) u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R (R u22 Z1119 22) u24 24),Z4684,(R (R u22 Z1119 22) u24 24),(R (R u22 Z1119 22) u24 24)⟩,⟨Z1951,Z5603,Z1951,Z1951⟩,⟨(R u22 Z2744 22),(R (R Z6688 u64 64) u128 128),(R u22 Z2744 22),(R u22 Z2744 22)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3818,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1355,(R Z4855 u72 72),Z1355,Z1355⟩,⟨Z2238,Z5723,Z2238,Z2238⟩,⟨(R u49 Z2895 49),(R Z6856 u40 40),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z521 12),Z4128,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u93 Z1495 93),(R (R Z5141 u42 42) u106 106),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2385 45),(R (R Z5848 u42 42) u106 106),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3047,(R Z7001 u40 40),Z3047,Z3047⟩⟩,⟨⟨(R Z934 u86 86),Z4491,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R Z1762 u106 106),(R (R Z5397 u42 42) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2575,Z6212,Z2575,Z2575⟩,⟨Z3320,(R (R Z7331 u64 64) u128 128),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3618,(R (R Z7762 u64 64) u128 128),(R u1 Z44 1)⟩,⟨Z1186,Z4720,Z1186,Z1186⟩,⟨Z1975,(R (R Z5637 u42 42) u106 106),Z1975,Z1975⟩,⟨Z2777,(R Z6737 u28 28),Z2777,Z2777⟩⟩,⟨⟨(R u22 Z267 22),Z3858,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1389,(R (R (R Z4885 u42 42) u72 72) u106 106),Z1389,Z1389⟩,⟨Z2273,Z5748,Z2273,Z2273⟩,⟨Z2964,(R (R Z6877 u64 64) u128 128),Z2964,Z2964⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4170,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u93 Z1532 93),Z5164,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z5865,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨Z3086,(R (R Z7026 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨Z980,Z4538,Z980,Z980⟩,⟨Z1821,Z5511,Z1821,Z1821⟩,⟨(R u113 Z2613 113),(R Z6408 u28 28),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3375,(R (R Z7394 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3675,(R (R (R Z7816 u40 40) u64 64) u128 128),(R u1 Z91 1)⟩,⟨(R u29 Z1261 29),(R Z4767 u72 72),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u45 Z2095 45),Z5659,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u39 Z2807 39),Z6774,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u79 Z343 79),Z3883,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1440,Z5082,Z1440,Z1440⟩,⟨(R u45 Z2305 45),Z5778,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z2997 u106 106),Z6912,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z4280,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5187,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2512 113),Z5996,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7169 u64 64) u128 128),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z1017,(R (R Z4595 u42 42) u106 106),Z1017,Z1017⟩,⟨Z1851,Z5541,Z1851,Z1851⟩,⟨Z2660,(R Z6524 u28 28),Z2660,Z2660⟩,⟨Z3451,(R (R Z7604 u64 64) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3760,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1335,(R Z4827 u72 72),Z1335,Z1335⟩,⟨Z2215,(R (R Z5691 u42 42) u106 106),Z2215,Z2215⟩,⟨Z2841,(R Z6833 u28 28),Z2841,Z2841⟩⟩,⟨⟨Z459,(R Z4016 u72 72),Z459,Z459⟩,⟨(R u29 Z1469 29),Z5115,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2329,Z5809,Z2329,Z2329⟩,⟨Z3028,(R Z6960 u28 28),Z3028,Z3028⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4414,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5364,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2528 49),(R Z6072 u40 40),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3209,Z7251,Z3209,Z3209⟩⟩,⟨⟨Z1039,(R (R Z4657 u42 42) u106 106),Z1039,Z1039⟩,⟨Z1867,Z5573,Z1867,Z1867⟩,⟨Z2678,(R (R Z6600 u64 64) u128 128),Z2678,Z2678⟩,⟨Z3512,(R Z7698 u28 28),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3577,Z7734,(R u65 Z29 65)⟩,⟨Z1167,Z4696,Z1167,Z1167⟩,⟨Z1957,Z5611,Z1957,Z1957⟩,⟨(R u22 Z2750 22),Z6704,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u65 Z226 65),Z3829,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1359,(R Z4859 u72 72),Z1359,Z1359⟩,⟨Z2242,(R (R Z5734 u42 42) u106 106),Z2242,Z2242⟩,⟨(R u113 Z2927 113),(R Z6860 u40 40),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u79 Z551 79),Z4148,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u29 Z1501 29),Z5146,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2409 109),(R (R Z5852 u42 42) u106 106),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3051,(R (R Z7008 u64 64) u128 128),Z3051,Z3051⟩⟩,⟨⟨Z954,Z4508,Z954,Z954⟩,⟨Z1789,(R (R Z5401 u42 42) u106 106),Z1789,Z1789⟩,⟨(R u49 Z2579 49),Z6244,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3328,(R Z7347 u28 28),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3633,Z7776,(R u65 Z64 65)⟩,⟨(R u88 Z1232 88),(R Z4752 u72 72),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R (R u39 Z1998 39) u40 40),Z5641,(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,⟨(R Z2784 u86 86),(R Z6753 u28 28),(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3866,(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1395,(R Z4896 u72 72),Z1395,Z1395⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z5754 u42 42) u106 106),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R Z2972 u42 42),Z6884,(R Z2972 u42 42),(R Z2972 u42 42)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4175,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1553,(R (R Z5175 u42 42) u106 106),Z1553,Z1553⟩,⟨(R u80 Z2476 80),Z5869,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3093,(R Z7099 u40 40),Z3093,Z3093⟩⟩,⟨⟨Z984,Z4552,Z984,Z984⟩,⟨Z1828,Z5520,Z1828,Z1828⟩,⟨(R u113 Z2617 113),Z6428,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3393,Z7496,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3684,Z7823,(R u1 Z101 1)⟩,⟨(R u93 Z1286 93),(R Z4797 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2133 u106 106),Z5666,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2818,Z6799,Z2818,Z2818⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3958,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1446,Z5087,Z1446,Z1446⟩,⟨(R u45 Z2312 45),Z5785,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3002,Z6918,Z3002,Z3002⟩⟩,⟨⟨(R u80 (R u79 Z759 79) 80),Z4300,(R u80 (R u79 Z759 79) 80),(R u80 (R u79 Z759 79) 80)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5191,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u113 Z2516 113),Z6012,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7204 u28 28),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u88 Z1022 88),Z4604,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1855,Z5547,Z1855,Z1855⟩,⟨Z2666,Z6544,Z2666,Z2666⟩,⟨Z3456,Z7612,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3764,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1342,(R Z4835 u72 72),Z1342,Z1342⟩,⟨Z2220,Z5695,Z2220,Z2220⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),Z6839,(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u12 Z473 12),(R (R (R Z4024 u42 42) u72 72) u106 106),(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u29 Z1474 29),Z5122,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2337 45),Z5814,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3032,(R (R Z6970 u64 64) u128 128),Z3032,Z3032⟩⟩,⟨⟨Z883,(R (R Z4443 u42 42) u106 106),Z883,Z883⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5369,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2532 49),(R (R Z6100 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3234 u64 64),(R Z7265 u40 40),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u29 Z1057 29),(R (R Z4664 u42 42) u106 106),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1871,Z5578,Z1871,Z1871⟩,⟨Z2705,Z6632,Z2705,Z2705⟩,⟨Z3533,(R (R Z7706 u28 28) u40 40),Z3533,Z3533⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3540,(R Z7712 u28 28),(R u1 Z18 1)⟩,⟨(R u22 Z1101 22),(R (R Z4671 u42 42) u106 106),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R Z1920 u103 103),Z5584,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2720 113),(R (R Z6651 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u12 Z161 12),Z3774,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1347,(R (R (R Z4842 u42 42) u72 72) u106 106),Z1347,Z1347⟩,⟨Z2229,Z5703,Z2229,Z2229⟩,⟨(R u88 Z2873 88),Z6844,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4039 u72 72),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u93 Z1485 93),(R (R Z5131 u42 42) u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2359 109),(R (R Z5841 u42 42) u106 106),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3038,(R Z6987 u28 28),Z3038,Z3038⟩⟩,⟨⟨Z923,Z4466,Z923,Z923⟩,⟨Z1735,Z5377,Z1735,Z1735⟩,⟨(R u113 Z2553 113),(R (R Z6168 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3258 u128 128),(R (R Z7277 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3594,(R Z7743 u40 40),Z35⟩,⟨(R u88 Z1175 88),Z4703,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1967,Z5622,Z1967,Z1967⟩,⟨Z2755,(R Z6720 u28 28),Z2755,Z2755⟩⟩,⟨⟨(R Z244 u77 77),Z3843,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1380,(R Z4871 u72 72),Z1380,Z1380⟩,⟨(R u12 Z2251 12),Z5739,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2942,Z6866,Z2942,Z2942⟩⟩,⟨⟨(R u12 Z567 12),Z4156,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1506 29),Z5156,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 (R u79 Z2424 79) 109),Z5857,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3066,(R Z7014 u40 40),Z3066,Z3066⟩⟩,⟨⟨Z967,(R (R Z4526 u42 42) u106 106),Z967,Z967⟩,⟨(R Z1812 u103 103),Z5407,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2590 49),Z6276,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3339,(R Z7371 u40 40),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3647,(R Z7797 u40 40),(R u65 Z69 65)⟩,⟨(R u88 (R (R Z1250 u72 72) u86 86) 88),(R Z4758 u72 72),(R u88 (R (R Z1250 u72 72) u86 86) 88),(R u88 (R (R Z1250 u72 72) u86 86) 88)⟩,⟨Z2068,Z5648,Z2068,Z2068⟩,⟨Z2792,Z6759,Z2792,Z2792⟩⟩,⟨⟨Z300,Z3876,Z300,Z300⟩,⟨Z1406,(R Z4902 u72 72),Z1406,Z1406⟩,⟨(R u45 Z2297 45),(R (R Z5769 u42 42) u106 106),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2985,Z6904,Z2985,Z2985⟩⟩,⟨⟨(R u80 Z708 80),Z4186,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1566 29),Z5180,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2505 49),Z5960,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3101 u128 128),(R (R (R Z7127 u28 28) u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z992,Z4573,Z992,Z992⟩,⟨(R Z1840 u40 40),Z5530,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2649,(R Z6496 u28 28),Z2649,Z2649⟩,⟨Z3427,(R (R Z7551 u64 64) u128 128),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3726,(R (R Z7832 u64 64) u128 128),(R u65 Z116 65)⟩,⟨Z1307,(R Z4816 u72 72),Z1307,Z1307⟩,⟨Z2203,(R (R Z5673 u42 42) u106 106),Z2203,Z2203⟩,⟨(R Z2834 u103 103),Z6812,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z429,(R Z3998 u72 72),Z429,Z429⟩,⟨Z1457,(R (R Z5108 u42 42) u106 106),Z1457,Z1457⟩,⟨(R u109 Z2318 109),(R (R Z5799 u42 42) u106 106),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3011,(R Z6924 u40 40),Z3011,Z3011⟩⟩,⟨⟨(R u80 (R u79 Z813 79) 80),Z4378,(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5347,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2521 113),Z6033,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3183,(R Z7242 u28 28),Z3183,Z3183⟩⟩,⟨⟨(R u88 Z1028 88),Z4616,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1860,(R (R Z5566 u42 42) u106 106),Z1860,Z1860⟩,⟨Z2671,Z6564,Z2671,Z2671⟩,⟨Z3496,(R (R Z7632 u64 64) u128 128),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3563,(R (R (R Z7717 u28 28) u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R (R u22 Z1116 22) u24 24),Z4677,(R (R u22 Z1116 22) u24 24),(R (R u22 Z1116 22) u24 24)⟩,⟨(R Z1947 u40 40),Z5593,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2736,(R (R Z6672 u64 64) u128 128),Z2736,Z2736⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3800,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1351,(R Z4848 u72 72),Z1351,Z1351⟩,⟨Z2235,Z5719,Z2235,Z2235⟩,⟨(R u88 Z2882 88),Z6850,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u12 Z515 12),(R Z4048 u72 72),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u93 Z1490 93),Z5136,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2382,(R (R Z5845 u42 42) u106 106),Z2382,Z2382⟩,⟨Z3044,Z6994,Z3044,Z3044⟩⟩,⟨⟨(R Z931 u86 86),(R (R Z4487 u42 42) u106 106),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R Z1759 u106 106),(R (R Z5383 u42 42) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2557 113),Z6196,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3263,(R (R Z7292 u64 64) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3615,(R (R Z7753 u64 64) u128 128),(R u1 Z41 1)⟩,⟨(R u88 Z1180 88),Z4712,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1972,(R (R Z5634 u42 42) u106 106),Z1972,Z1972⟩,⟨Z2771,Z6725,Z2771,Z2771⟩⟩,⟨⟨(R u22 Z261 22),Z3854,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R Z1384 u28 28),(R Z4875 u72 72),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u12 Z2261 12),Z5744,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z2953,Z6870,Z2953,Z2953⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4167,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1510 29),Z5161,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5862,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3080,Z7020,Z3080,Z3080⟩⟩,⟨⟨Z971,Z4532,Z971,Z971⟩,⟨(R Z1817 u103 103),Z5411,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2604 113),(R (R Z6292 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3353,Z7383,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z88,Z3660,(R (R (R Z7807 u40 40) u64 64) u128 128),Z88⟩,⟨Z1254,(R Z4764 u72 72),Z1254,Z1254⟩,⟨(R (R Z2079 u72 72) u103 103),Z5654,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u39 Z2801 39),(R Z6771 u40 40),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u39 Z310 39),Z3880,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1410,Z5078,Z1410,Z1410⟩,⟨(R u45 Z2301 45),(R (R Z5773 u42 42) u106 106),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2994,(R Z6909 u40 40),Z2994,Z2994⟩⟩,⟨⟨(R u80 Z712 80),Z4270,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5184,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u113 Z2509 113),Z5980,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R (R Z7151 u40 40) u64 64) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R Z1010 u24 24) u28 28),Z4587,(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨Z1848,Z5536,Z1848,Z1848⟩,⟨Z2653,(R Z6516 u28 28),Z2653,Z2653⟩,⟨Z3436,(R (R Z7580 u28 28) u40 40),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,(R (R Z7848 u64 64) u128 128),(R u65 Z126 65)⟩,⟨(R Z1329 u28 28),(R Z4822 u72 72),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2212,(R (R Z5688 u42 42) u106 106),Z2212,Z2212⟩,⟨(R Z2838 u103 103),(R Z6830 u28 28),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4009 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1464 u76 76),Z5112,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u109 Z2323 109),Z5806,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3018,(R (R Z6931 u64 64) u128 128),Z3018,Z3018⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4404,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u88 (R u80 Z1646 80) 88),(R (R Z5356 u42 42) u106 106),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u49 Z2525 49),(R Z6059 u28 28),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3206 u128 128),Z7248,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u88 Z1033 88),(R (R Z4652 u42 42) u106 106),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1864,(R (R Z5570 u42 42) u106 106),Z1864,Z1864⟩,⟨Z2675,Z6592,Z2675,Z2675⟩,⟨Z3503,(R Z7691 u28 28),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3572,(R (R (R Z7731 u28 28) u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R (R u22 Z1121 22) u24 24),Z4688,(R (R u22 Z1121 22) u24 24),(R (R u22 Z1121 22) u24 24)⟩,⟨Z1953,Z5606,Z1953,Z1953⟩,⟨Z2745,Z6692,Z2745,Z2745⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3823,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1356,(R Z4856 u72 72),Z1356,Z1356⟩,⟨Z2239,Z5724,Z2239,Z2239⟩,⟨(R u49 Z2907 49),(R Z6857 u40 40),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u12 Z522 12),Z4134,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1497 93),Z5142,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z5849 u42 42) u106 106),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3048,Z7002,Z3048,Z3048⟩⟩,⟨⟨Z936,Z4494,Z936,Z936⟩,⟨(R Z1763 u106 106),(R (R Z5398 u42 42) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2576 49),Z6220,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3325,(R Z7343 u28 28),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3619,(R Z7769 u40 40),(R u1 Z45 1)⟩,⟨Z1190,Z4727,Z1190,Z1190⟩,⟨Z1976,Z5638,Z1976,Z1976⟩,⟨Z2781,(R Z6740 u40 40),Z2781,Z2781⟩⟩,⟨⟨Z269,Z3860,Z269,Z269⟩,⟨Z1390,(R (R (R Z4886 u42 42) u72 72) u106 106),Z1390,Z1390⟩,⟨Z2274,Z5749,Z2274,Z2274⟩,⟨(R Z2967 u42 42),(R (R Z6880 u64 64) u128 128),(R Z2967 u42 42),(R Z2967 u42 42)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4171,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u93 Z1533 93),(R (R Z5172 u42 42) u106 106),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u80 Z2468 80),Z5866,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3087,(R (R Z7030 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨Z981,Z4540,Z981,Z981⟩,⟨Z1822,Z5516,Z1822,Z1822⟩,⟨(R u113 Z2614 113),Z6412,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3384,(R (R Z7396 u64 64) u128 128),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3677,(R (R (R Z7817 u40 40) u64 64) u128 128),(R u1 Z92 1)⟩,⟨(R u29 Z1267 29),(R Z4787 u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u45 Z2096 45),Z5660,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2809,Z6777,Z2809,Z2809⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3884,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1441,Z5083,Z1441,Z1441⟩,⟨(R u45 Z2306 45),Z5779,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z2998 u106 106),Z6913,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),Z4294,(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u93 Z1592 93),Z5188,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2513 113),(R Z6000 u40 40),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7180 u40 40),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z1019,(R (R Z4596 u42 42) u106 106),Z1019,Z1019⟩,⟨Z1852,Z5542,Z1852,Z1852⟩,⟨Z2662,(R (R (R Z6529 u28 28) u64 64) u128 128),Z2662,Z2662⟩,⟨Z3452,(R Z7608 u40 40),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3761,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1336,(R Z4829 u72 72),Z1336,Z1336⟩,⟨Z2217,(R (R Z5692 u42 42) u106 106),Z2217,Z2217⟩,⟨(R (R Z2863 u24 24) u40 40),(R Z6835 u28 28),(R (R Z2863 u24 24) u40 40),(R (R Z2863 u24 24) u40 40)⟩⟩,⟨⟨(R u12 Z460 12),(R (R (R Z4021 u42 42) u72 72) u106 106),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u29 Z1470 29),Z5118,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2331 45),Z5810,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3029,(R Z6963 u40 40),Z3029,Z3029⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4418,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5366 u42 42) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2529 49),Z6084,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3211,Z7258,Z3211,Z3211⟩⟩,⟨⟨Z1042,(R (R Z4659 u42 42) u106 106),Z1042,Z1042⟩,⟨Z1868,Z5575,Z1868,Z1868⟩,⟨Z2679,(R (R (R Z6625 u40 40) u64 64) u128 128),Z2679,Z2679⟩,⟨Z3527,(R Z7699 u28 28),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3578,Z7735,(R u65 Z30 65)⟩,⟨(R Z1170 u24 24),Z4698,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1960,Z5612,Z1960,Z1960⟩,⟨Z2751,(R (R Z6708 u64 64) u128 128),Z2751,Z2751⟩⟩,⟨⟨(R u65 Z227 65),Z3830,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1360,(R (R (R Z4861 u42 42) u72 72) u106 106),Z1360,Z1360⟩,⟨Z2247,(R (R Z5735 u42 42) u106 106),Z2247,Z2247⟩,⟨(R u113 Z2928 113),(R Z6861 u40 40),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u79 Z555 79),Z4151,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u29 (R u22 Z1502 22) 29),Z5147,(R u29 (R u22 Z1502 22) 29),(R u29 (R u22 Z1502 22) 29)⟩,⟨(R u109 Z2411 109),Z5853,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3052,(R Z7009 u40 40),Z3052,Z3052⟩⟩,⟨⟨Z957,Z4512,Z957,Z957⟩,⟨Z1799,(R (R Z5402 u42 42) u106 106),Z1799,Z1799⟩,⟨(R u49 Z2586 49),(R Z6252 u28 28),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3331,(R (R (R Z7352 u28 28) u64 64) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3639,(R (R Z7781 u64 64) u128 128),(R u65 Z65 65)⟩,⟨(R u88 Z1234 88),(R Z4754 u72 72),(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R (R u39 Z1999 39) u40 40),Z5643,(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,⟨(R Z2785 u86 86),Z6754,(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R Z295 u72 72),Z3868,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1396,(R Z4898 u72 72),Z1396,Z1396⟩,⟨(R (R Z2291 u76 76) u106 106),Z5756,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z2973,(R Z6890 u28 28),Z2973,Z2973⟩⟩,⟨⟨Z671,Z4176,Z671,Z671⟩,⟨(R u29 Z1554 29),(R (R Z5176 u42 42) u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u80 Z2479 80),Z5870,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3094,(R (R Z7120 u28 28) u40 40),Z3094,Z3094⟩⟩,⟨⟨Z985,(R (R Z4562 u42 42) u106 106),Z985,Z985⟩,⟨Z1832,Z5522,Z1832,Z1832⟩,⟨Z2626,Z6432,Z2626,Z2626⟩,⟨Z3395,(R (R Z7500 u64 64) u128 128),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3688,Z7824,(R u1 Z102 1)⟩,⟨(R u93 Z1287 93),(R Z4798 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2189,Z5667,Z2189,Z2189⟩,⟨Z2820,Z6801,Z2820,Z2820⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R Z3978 u72 72),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1448,Z5102,Z1448,Z1448⟩,⟨(R u109 Z2313 109),Z5788,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3003,Z6919,Z3003,Z3003⟩⟩,⟨⟨(R u80 (R u79 Z760 79) 80),Z4306,(R u80 (R u79 Z760 79) 80),(R u80 (R u79 Z760 79) 80)⟩,⟨Z1606,Z5192,Z1606,Z1606⟩,⟨(R u113 Z2517 113),Z6016,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3158,(R (R Z7214 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z1023,Z4606,Z1023,Z1023⟩,⟨Z1856,Z5550,Z1856,Z1856⟩,⟨Z2667,Z6548,Z2667,Z2667⟩,⟨Z3458,Z7613,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3765,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1343,(R Z4836 u72 72),Z1343,Z1343⟩,⟨Z2222,Z5698,Z2222,Z2222⟩,⟨Z2867,(R Z6840 u40 40),Z2867,Z2867⟩⟩,⟨⟨Z491,(R Z4027 u72 72),Z491,Z491⟩,⟨(R u29 Z1475 29),Z5123,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2338 45),Z5815,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3033,(R Z6982 u28 28),Z3033,Z3033⟩⟩,⟨⟨(R u22 Z894 22),Z4449,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5371,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2549 113),(R Z6125 u28 28),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3235 u64 64),(R Z7266 u40 40),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4666 u42 42) u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5579,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2708 113),Z6636,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3534,(R (R Z7707 u28 28) u40 40),Z3534,Z3534⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3542,(R Z7714 u28 28),(R u65 Z19 65)⟩,⟨(R u22 Z1102 22),(R (R Z4672 u42 42) u106 106),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1924,Z5586,Z1924,Z1924⟩,⟨(R u113 Z2726 113),(R (R Z6652 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z164,Z3793,Z164,Z164⟩,⟨Z1348,(R Z4845 u72 72),Z1348,Z1348⟩,⟨Z2230,(R (R Z5710 u42 42) u106 106),Z2230,Z2230⟩,⟨(R u88 Z2876 88),(R (R Z6847 u64 64) u128 128),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4042 u72 72),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1486 93),Z5132,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2363 109),(R (R Z5842 u42 42) u106 106),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3041,(R Z6990 u28 28),Z3041,Z3041⟩⟩,⟨⟨Z924,Z4472,Z924,Z924⟩,⟨(R Z1736 u42 42),Z5378,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2554 113),Z6172,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R Z3259 u128 128),Z7278,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3595,(R (R (R Z7747 u40 40) u64 64) u128 128),(R u1 Z36 1)⟩,⟨(R u88 Z1177 88),Z4706,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1968,Z5623,Z1968,Z1968⟩,⟨Z2762,Z6721,Z2762,Z2762⟩⟩,⟨⟨Z247,Z3847,Z247,Z247⟩,⟨(R Z1381 u28 28),(R Z4872 u72 72),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u12 Z2252 12),Z5740,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z2946,Z6867,Z2946,Z2946⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4162 u42 42) u106 106),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1507 29),(R (R Z5158 u42 42) u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2435,Z5859,Z2435,Z2435⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R (R Z7015 u40 40) u64 64) u128 128),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z968,(R (R Z4527 u42 42) u106 106),Z968,Z968⟩,⟨(R Z1813 u103 103),Z5408,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2591 49),Z6280,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3341,(R (R (R Z7376 u40 40) u64 64) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3649,(R Z7798 u40 40),(R u65 Z70 65)⟩,⟨(R u88 (R (R Z1251 u72 72) u86 86) 88),(R Z4759 u72 72),(R u88 (R (R Z1251 u72 72) u86 86) 88),(R u88 (R (R Z1251 u72 72) u86 86) 88)⟩,⟨Z2070,Z5649,Z2070,Z2070⟩,⟨(R u39 Z2795 39),(R (R Z6763 u64 64) u128 128),(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨(R u39 Z304 39),Z3877,(R u39 Z304 39),(R u39 Z304 39)⟩,⟨Z1407,(R Z4903 u72 72),Z1407,Z1407⟩,⟨(R u45 Z2298 45),(R (R Z5770 u42 42) u106 106),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2987,(R Z6906 u28 28),Z2987,Z2987⟩⟩,⟨⟨(R u80 Z709 80),Z4188,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1568 29),Z5181,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2506 113),Z5964,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3102,(R Z7145 u40 40),Z3102,Z3102⟩⟩,⟨⟨Z993,Z4576,Z993,Z993⟩,⟨Z1845,Z5531,Z1845,Z1845⟩,⟨Z2650,(R Z6500 u28 28),Z2650,Z2650⟩,⟨Z3432,Z7552,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3733,Z7834,(R u65 Z117 65)⟩,⟨Z1315,(R Z4817 u72 72),Z1315,Z1315⟩,⟨Z2209,Z5675,Z2209,Z2209⟩,⟨Z2835,Z6813,Z2835,Z2835⟩⟩,⟨⟨(R u65 Z434 65),(R Z4000 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1460 u76 76),Z5109,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 Z2319 109),(R (R Z5800 u42 42) u106 106),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3012,Z6925,Z3012,Z3012⟩⟩,⟨⟨(R u80 Z819 80),Z4386,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z5351,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨Z2522,Z6035,Z2522,Z2522⟩,⟨Z3201,(R Z7244 u28 28),Z3201,Z3201⟩⟩,⟨⟨Z1029,Z4618,Z1029,Z1029⟩,⟨Z1861,(R (R Z5567 u42 42) u106 106),Z1861,Z1861⟩,⟨Z2672,(R (R Z6565 u64 64) u128 128),Z2672,Z2672⟩,⟨Z3498,(R Z7688 u28 28),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3564,(R (R (R Z7722 u28 28) u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R (R u22 Z1117 22) u24 24),Z4680,(R (R u22 Z1117 22) u24 24),(R (R u22 Z1117 22) u24 24)⟩,⟨(R Z1948 u40 40),Z5599,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2742,Z6676,Z2742,Z2742⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3809,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1353,(R Z4850 u72 72),Z1353,Z1353⟩,⟨Z2236,Z5720,Z2236,Z2236⟩,⟨(R u88 Z2885 88),Z6854,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u12 Z516 12),Z4125,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1492 93),Z5137,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2383 45),(R (R Z5846 u42 42) u106 106),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3045,Z6995,Z3045,Z3045⟩⟩,⟨⟨(R Z932 u86 86),(R (R Z4488 u42 42) u106 106),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R Z1760 u106 106),Z5385,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2558 113),Z6200,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3318,(R (R Z7319 u64 64) u128 128),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3616,Z7754,(R u1 Z42 1)⟩,⟨(R u88 Z1181 88),Z4716,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1973,(R (R Z5635 u42 42) u106 106),Z1973,Z1973⟩,⟨Z2772,Z6726,Z2772,Z2772⟩⟩,⟨⟨Z262,Z3855,Z262,Z262⟩,⟨(R Z1385 u28 28),(R (R (R Z4883 u42 42) u72 72) u106 106),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u12 Z2262 12),Z5745,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z2959,(R (R Z6873 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4168,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1527 93),Z5162,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z5863,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3081,(R (R Z7021 u64 64) u128 128),Z3081,Z3081⟩⟩,⟨⟨Z972,Z4534,Z972,Z972⟩,⟨Z1818,Z5414,Z1818,Z1818⟩,⟨(R u113 Z2605 113),(R (R Z6400 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3357,(R (R Z7387 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3671,(R (R (R Z7811 u40 40) u64 64) u128 128),(R u1 Z89 1)⟩,⟨(R u29 Z1255 29),(R Z4765 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z5656 u42 42) u106 106),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u39 Z2803 39),Z6772,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R Z321 u15 15),Z3881,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1411,Z5079,Z1411,Z1411⟩,⟨(R u45 Z2302 45),Z5775,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z2995 u106 106),Z6910,(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u80 Z713 80),Z4274,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u93 Z1583 93),Z5185,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2510 113),(R Z5988 u28 28),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7153,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R Z1014 u24 24) u28 28),Z4588,(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1849,Z5537,Z1849,Z1849⟩,⟨Z2654,(R Z6520 u28 28),Z2654,Z2654⟩,⟨Z3437,(R (R (R Z7587 u28 28) u64 64) u128 128),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3758,(R (R Z7852 u64 64) u128 128),(R u65 Z127 65)⟩,⟨(R Z1330 u28 28),(R Z4824 u72 72),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2213,(R (R Z5689 u42 42) u106 106),Z2213,Z2213⟩,⟨(R Z2839 u103 103),(R (R Z6831 u28 28) u40 40),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4012 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1465 u76 76),Z5113,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u109 Z2325 109),Z5807,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3023,(R Z6948 u28 28),Z3023,Z3023⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4406,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u88 (R u80 Z1649 80) 88),Z5357,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u49 Z2526 49),(R Z6060 u28 28),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3207 u128 128),(R Z7249 u40 40),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u88 Z1034 88),(R (R Z4655 u42 42) u106 106),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1865,(R (R Z5571 u42 42) u106 106),Z1865,Z1865⟩,⟨Z2676,Z6596,Z2676,Z2676⟩,⟨Z3505,(R (R (R Z7696 u28 28) u64 64) u128 128),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3574,(R (R (R Z7732 u28 28) u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z1148,Z4692,Z1148,Z1148⟩,⟨Z1954,Z5607,Z1954,Z1954⟩,⟨Z2748,Z6696,Z2748,Z2748⟩⟩,⟨⟨(R u1 Z195 1),Z3826,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1357,(R Z4857 u72 72),Z1357,Z1357⟩,⟨Z2240,(R (R Z5732 u42 42) u106 106),Z2240,Z2240⟩,⟨Z2916,(R Z6858 u40 40),Z2916,Z2916⟩⟩,⟨⟨(R Z538 u15 15),Z4144,(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5143,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2394 45),(R (R Z5850 u42 42) u106 106),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3049,Z7003,Z3049,Z3049⟩⟩,⟨⟨Z941,Z4500,Z941,Z941⟩,⟨Z1765,(R (R Z5399 u42 42) u106 106),Z1765,Z1765⟩,⟨(R u49 Z2577 49),Z6224,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3326,(R Z7344 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,(R Z7770 u40 40),(R u65 Z62 65)⟩,⟨Z1193,Z4730,Z1193,Z1193⟩,⟨(R u39 Z1990 39),Z5639,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R Z2782 u86 86),Z6742,(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨Z282,Z3861,Z282,Z282⟩,⟨Z1393,(R (R (R Z4887 u42 42) u72 72) u106 106),Z1393,Z1393⟩,⟨Z2276,Z5750,Z2276,Z2276⟩,⟨(R Z2969 u42 42),(R (R Z6882 u64 64) u128 128),(R Z2969 u42 42),(R Z2969 u42 42)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4172,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1536 93),(R (R Z5173 u42 42) u106 106),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u80 Z2470 80),Z5867,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3088,(R (R Z7033 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨Z982,Z4546,Z982,Z982⟩,⟨Z1826,Z5517,Z1826,Z1826⟩,⟨(R u113 Z2615 113),Z6416,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3385,(R (R Z7397 u64 64) u128 128),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3679,Z7818,(R u1 Z99 1)⟩,⟨Z1278,(R Z4788 u72 72),Z1278,Z1278⟩,⟨(R u109 Z2121 109),Z5661,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2815,(R (R Z6778 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨Z354,Z3885,Z354,Z354⟩,⟨Z1443,Z5084,Z1443,Z1443⟩,⟨(R u45 Z2308 45),Z5781,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2999,Z6915,Z2999,Z2999⟩⟩,⟨⟨(R u80 (R u79 Z757 79) 80),Z4296,(R u80 (R u79 Z757 79) 80),(R u80 (R u79 Z757 79) 80)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5189,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2514 113),Z6004,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7182,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u88 Z1020 88),Z4601,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1853,(R (R Z5544 u42 42) u106 106),Z1853,Z1853⟩,⟨Z2663,(R (R (R Z6532 u28 28) u64 64) u128 128),Z2663,Z2663⟩,⟨Z3454,(R Z7609 u40 40),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z139,Z3762,Z139,Z139⟩,⟨Z1337,(R (R (R Z4831 u42 42) u72 72) u106 106),Z1337,Z1337⟩,⟨Z2218,Z5693,Z2218,Z2218⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),(R Z6837 u28 28),(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u12 Z462 12),(R (R (R Z4022 u42 42) u72 72) u106 106),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u29 Z1471 29),(R (R Z5120 u42 42) u106 106),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2332 45),Z5811,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3030,Z6964,Z3030,Z3030⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4434,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5367,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2530 49),Z6092,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3232 u64 64),Z7259,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u29 (R u22 Z1044 22) 29),(R (R Z4660 u42 42) u106 106),(R u29 (R u22 Z1044 22) 29),(R u29 (R u22 Z1044 22) 29)⟩,⟨Z1869,Z5576,Z1869,Z1869⟩,⟨Z2680,(R (R (R Z6627 u40 40) u64 64) u128 128),Z2680,Z2680⟩,⟨Z3528,(R (R (R Z7704 u28 28) u64 64) u128 128),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3579,(R (R Z7740 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R Z1171 u24 24),Z4700,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1962,(R (R Z5618 u42 42) u106 106),Z1962,Z1962⟩,⟨(R u22 Z2752 22),(R (R Z6712 u64 64) u128 128),(R u22 Z2752 22),(R u22 Z2752 22)⟩⟩,⟨⟨(R u65 Z232 65),Z3831,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1374,(R Z4863 u72 72),Z1374,Z1374⟩,⟨Z2248,(R (R Z5736 u42 42) u106 106),Z2248,Z2248⟩,⟨(R u113 Z2933 113),(R (R (R Z6862 u40 40) u64 64) u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u79 Z556 79),Z4152,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u29 Z1503 29),Z5148,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 (R u79 Z2412 79) 109),Z5854,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3054,(R Z7010 u40 40),Z3054,Z3054⟩⟩,⟨⟨Z959,Z4518,Z959,Z959⟩,⟨Z1800,Z5403,Z1800,Z1800⟩,⟨(R u49 Z2587 49),Z6256,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3333,(R (R Z7361 u64 64) u128 128),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,(R (R Z7786 u64 64) u128 128),(R u65 Z66 65)⟩,⟨(R u88 Z1236 88),(R Z4755 u72 72),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R (R u39 Z2001 39) u40 40),Z5644,(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,⟨(R Z2786 u86 86),(R Z6756 u40 40),(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3873,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1401,(R Z4899 u72 72),Z1401,Z1401⟩,⟨(R (R Z2292 u76 76) u106 106),Z5759,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z2976,(R (R Z6900 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R Z692 u16 16),Z4179,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1555 29),(R (R Z5177 u42 42) u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2482 u128 128),Z5871,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3098,(R Z7121 u28 28),Z3098,Z3098⟩⟩,⟨⟨Z986,(R (R Z4563 u42 42) u106 106),Z986,Z986⟩,⟨Z1833,(R (R Z5525 u42 42) u106 106),Z1833,Z1833⟩,⟨Z2628,Z6440,Z2628,Z2628⟩,⟨Z3397,(R Z7519 u28 28),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3716,(R (R Z7826 u64 64) u128 128),(R u1 Z103 1)⟩,⟨(R u93 Z1292 93),(R Z4813 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2197,Z5668,Z2197,Z2197⟩,⟨Z2822,(R (R Z6805 u64 64) u128 128),Z2822,Z2822⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R Z3979 u72 72),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1450,Z5103,Z1450,Z1450⟩,⟨(R u109 Z2314 109),(R (R Z5796 u42 42) u106 106),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3005,(R Z6921 u28 28),Z3005,Z3005⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4308,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z5334,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u113 Z2518 113),Z6020,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3180 u64 64),(R (R Z7226 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z1024,Z4607,Z1024,Z1024⟩,⟨Z1857,(R (R Z5552 u42 42) u106 106),Z1857,Z1857⟩,⟨Z2668,Z6552,Z2668,Z2668⟩,⟨Z3488,(R (R Z7617 u64 64) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3767,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1344,(R Z4837 u72 72),Z1344,Z1344⟩,⟨Z2223,Z5699,Z2223,Z2223⟩,⟨Z2869,Z6841,Z2869,Z2869⟩⟩,⟨⟨Z502,(R Z4030 u72 72),Z502,Z502⟩,⟨(R u29 Z1477 29),Z5125,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2339 45),(R (R Z5838 u42 42) u106 106),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3034,(R (R Z6984 u28 28) u40 40),Z3034,Z3034⟩⟩,⟨⟨(R u22 Z900 22),Z4450,(R u22 Z900 22),(R u22 Z900 22)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5372,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2550 113),Z6132,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3237,(R (R (R Z7271 u40 40) u64 64) u128 128),Z3237,Z3237⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4667 u42 42) u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1905 109),Z5580,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2713 113),Z6640,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3536,(R (R Z7708 u28 28) u40 40),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3543,(R Z7715 u28 28),(R u65 Z20 65)⟩,⟨(R u22 Z1105 22),Z4674,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1943,Z5587,Z1943,Z1943⟩,⟨Z2731,Z6656,Z2731,Z2731⟩⟩,⟨⟨Z177,Z3794,Z177,Z177⟩,⟨Z1349,(R Z4846 u72 72),Z1349,Z1349⟩,⟨Z2231,Z5712,Z2231,Z2231⟩,⟨Z2878,(R Z6848 u40 40),Z2878,Z2878⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4044 u72 72),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u93 Z1488 93),Z5133,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2364 109),(R (R Z5843 u42 42) u106 106),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3042,(R (R (R Z6991 u28 28) u64 64) u128 128),Z3042,Z3042⟩⟩,⟨⟨Z929,Z4475,Z929,Z929⟩,⟨Z1750,Z5379,Z1750,Z1750⟩,⟨(R u113 Z2555 113),Z6184,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R Z3260 u128 128),(R (R Z7282 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,Z7748,(R u1 Z38 1)⟩,⟨(R u88 Z1178 88),Z4708,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1969,(R (R Z5632 u42 42) u106 106),Z1969,Z1969⟩,⟨Z2763,(R Z6723 u40 40),Z2763,Z2763⟩⟩,⟨⟨(R u22 Z250 22),Z3848,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨(R Z1382 u28 28),(R Z4873 u72 72),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2259,Z5742,Z2259,Z2259⟩,⟨Z2947,(R (R Z6868 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4163 u42 42) u106 106),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 (R u22 Z1508 22) 29),Z5159,(R u29 (R u22 Z1508 22) 29),(R u29 (R u22 Z1508 22) 29)⟩,⟨(R (R Z2456 u40 40) u64 64),Z5860,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨(R (R Z3077 u28 28) u64 64),Z7016,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z969,(R (R Z4528 u42 42) u106 106),Z969,Z969⟩,⟨(R Z1814 u103 103),Z5409,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2602 113),Z6284,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3351,Z7378,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3651,(R (R (R Z7802 u40 40) u64 64) u128 128),(R u65 Z71 65)⟩,⟨(R u88 (R Z1252 u72 72) 88),(R (R (R Z4761 u42 42) u72 72) u106 106),(R u88 (R Z1252 u72 72) 88),(R u88 (R Z1252 u72 72) 88)⟩,⟨Z2073,Z5651,Z2073,Z2073⟩,⟨Z2796,(R Z6768 u28 28),Z2796,Z2796⟩⟩,⟨⟨Z306,Z3878,Z306,Z306⟩,⟨Z1408,Z5074,Z1408,Z1408⟩,⟨(R u45 Z2299 45),(R (R Z5771 u42 42) u106 106),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2990,Z6907,Z2990,Z2990⟩⟩,⟨⟨(R u80 Z710 80),Z4260,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1580 93),Z5182,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2507 113),Z5968,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3103 u128 128),(R Z7148 u40 40),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z999,Z4579,Z999,Z999⟩,⟨Z1846,Z5533,Z1846,Z1846⟩,⟨Z2651,(R Z6508 u28 28),Z2651,Z2651⟩,⟨Z3433,(R (R Z7556 u64 64) u128 128),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3735,(R (R Z7841 u64 64) u128 128),(R u65 Z118 65)⟩,⟨Z1327,(R (R (R Z4819 u42 42) u72 72) u106 106),Z1327,Z1327⟩,⟨Z2210,Z5677,Z2210,Z2210⟩,⟨(R Z2836 u103 103),(R (R Z6817 u64 64) u128 128),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4003 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1462 u76 76),Z5110,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2320 109),(R (R Z5801 u42 42) u106 106),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3016,Z6926,Z3016,Z3016⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4396 u42 42) u106 106),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z5352,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2523 49),Z6052,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3202,(R Z7245 u28 28),Z3202,Z3202⟩⟩,⟨⟨Z1030,Z4620,Z1030,Z1030⟩,⟨Z1862,(R (R Z5568 u42 42) u106 106),Z1862,Z1862⟩,⟨Z2673,(R (R Z6567 u64 64) u128 128),Z2673,Z2673⟩,⟨Z3500,(R (R Z7689 u28 28) u40 40),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3566,(R (R (R Z7726 u28 28) u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R (R u22 Z1118 22) u24 24),Z4683,(R (R u22 Z1118 22) u24 24),(R (R u22 Z1118 22) u24 24)⟩,⟨(R Z1950 u40 40),(R (R Z5601 u42 42) u106 106),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u22 Z2743 22),Z6680,(R u22 Z2743 22),(R u22 Z2743 22)⟩⟩,⟨⟨(R Z191 u76 76),Z3811,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1354,(R (R (R Z4852 u42 42) u72 72) u106 106),Z1354,Z1354⟩,⟨Z2237,Z5721,Z2237,Z2237⟩,⟨(R Z2887 u128 128),(R (R Z6855 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u12 Z520 12),Z4126,(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u93 Z1493 93),Z5139,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z5847 u42 42) u106 106),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3046,(R (R Z7000 u64 64) u128 128),Z3046,Z3046⟩⟩,⟨⟨Z933,Z4490,Z933,Z933⟩,⟨Z1761,Z5389,Z1761,Z1761⟩,⟨Z2574,Z6208,Z2574,Z2574⟩,⟨Z3319,Z7330,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3617,(R (R Z7758 u64 64) u128 128),(R u1 Z43 1)⟩,⟨(R u88 Z1184 88),Z4718,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1974,(R (R Z5636 u42 42) u106 106),Z1974,Z1974⟩,⟨Z2774,(R (R Z6730 u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨(R u22 Z263 22),Z3857,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1388,(R (R (R Z4884 u42 42) u72 72) u106 106),Z1388,Z1388⟩,⟨(R Z2263 u42 42),Z5746,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z2961,Z6875,Z2961,Z2961⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4169,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 Z1530 93),Z5163,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z5864,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3082,Z7022,Z3082,Z3082⟩⟩,⟨⟨Z979,Z4536,Z979,Z979⟩,⟨Z1820,Z5509,Z1820,Z1820⟩,⟨(R u113 Z2612 113),(R Z6405 u28 28),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3359,(R (R Z7391 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3672,(R (R (R Z7814 u40 40) u64 64) u128 128),(R u1 Z90 1)⟩,⟨(R u29 Z1260 29),(R Z4766 u72 72),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R (R Z2081 u72 72) u103 103),Z5658,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u39 Z2804 39),Z6773,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u79 Z340 79),Z3882,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1412,(R (R Z5081 u42 42) u106 106),Z1412,Z1412⟩,⟨(R u45 Z2303 45),Z5776,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z2996 u106 106),Z6911,(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R Z722 u77 77),Z4278,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 Z1590 93),Z5186,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2511 113),Z5992,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7157 u64 64) u128 128),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R (R Z1015 u24 24) u28 28),(R (R Z4594 u42 42) u106 106),(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1850,Z5540,Z1850,Z1850⟩,⟨Z2659,(R Z6521 u28 28),Z2659,Z2659⟩,⟨Z3439,Z7590,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1333 u28 28),(R Z4825 u72 72),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2214,(R (R Z5690 u42 42) u106 106),Z2214,Z2214⟩,⟨Z2840,(R Z6832 u28 28),Z2840,Z2840⟩⟩,⟨⟨(R Z455 u77 77),(R Z4015 u72 72),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1468 29),Z5114,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z5808,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3026,Z6952,Z3026,Z3026⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4410,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5358,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2527 49),Z6068,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3208 u128 128),Z7250,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z1035,(R (R Z4656 u42 42) u106 106),Z1035,Z1035⟩,⟨Z1866,Z5572,Z1866,Z1866⟩,⟨Z2677,(R (R Z6599 u64 64) u128 128),Z2677,Z2677⟩,⟨Z3506,(R (R Z7697 u28 28) u40 40),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3575,(R Z7733 u40 40),(R u65 Z28 65)⟩,⟨Z1161,Z4694,Z1161,Z1161⟩,⟨Z1956,(R (R Z5610 u42 42) u106 106),Z1956,Z1956⟩,⟨(R u22 Z2749 22),(R (R Z6700 u64 64) u128 128),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R u65 Z221 65),Z3827,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1358,(R Z4858 u72 72),Z1358,Z1358⟩,⟨Z2241,(R (R Z5733 u42 42) u106 106),Z2241,Z2241⟩,⟨(R u113 Z2921 113),(R Z6859 u40 40),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u79 Z550 79),Z4146,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1500,Z5144,Z1500,Z1500⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z5851 u42 42) u106 106),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3050,Z7007,Z3050,Z3050⟩⟩,⟨⟨Z953,Z4503,Z953,Z953⟩,⟨(R u39 Z1770 39),(R (R Z5400 u42 42) u106 106),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2578 49),(R (R Z6232 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3327,(R (R Z7345 u28 28) u40 40),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3632,(R (R (R Z7775 u40 40) u64 64) u128 128),(R u65 Z63 65)⟩,⟨Z1200,Z4732,Z1200,Z1200⟩,⟨(R u39 Z1996 39),Z5640,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z2783 u86 86),(R (R Z6747 u64 64) u128 128),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z291,Z3864,Z291,Z291⟩,⟨Z1394,(R (R (R Z4888 u42 42) u72 72) u106 106),Z1394,Z1394⟩,⟨Z2285,Z5752,Z2285,Z2285⟩,⟨(R Z2970 u42 42),(R (R Z6883 u64 64) u128 128),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4174,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z1552 u86 86),(R (R Z5174 u42 42) u106 106),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u80 Z2474 80),Z5868,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3092,(R (R Z7067 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨Z983,Z4550,Z983,Z983⟩,⟨Z1827,Z5519,Z1827,Z1827⟩,⟨(R u113 Z2616 113),Z6424,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3392,(R Z7490 u28 28),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3680,(R (R Z7822 u64 64) u128 128),(R u1 Z100 1)⟩,⟨(R u93 Z1281 93),(R (R (R Z4792 u42 42) u72 72) u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2122 109),(R (R Z5665 u42 42) u106 106),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2817,(R Z6795 u28 28),Z2817,Z2817⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3886,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1444,Z5086,Z1444,Z1444⟩,⟨(R u45 Z2310 45),Z5784,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3000,(R (R Z6916 u64 64) u128 128),Z3000,Z3000⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z4298,(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R u93 Z1594 93),Z5190,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2515 113),Z6008,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7187 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u88 Z1021 88),Z4602,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1854,Z5546,Z1854,Z1854⟩,⟨Z2665,Z6536,Z2665,Z2665⟩,⟨Z3455,(R (R (R Z7611 u40 40) u64 64) u128 128),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z141,Z3763,Z141,Z141⟩,⟨Z1341,(R Z4834 u72 72),Z1341,Z1341⟩,⟨Z2219,Z5694,Z2219,Z2219⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z6838 u28 28) u64 64) u128 128),(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u12 Z471 12),(R (R (R Z4023 u42 42) u72 72) u106 106),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1473 29),Z5121,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2333 45),Z5813,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3031,Z6966,Z3031,Z3031⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4442 u42 42) u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5368,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2531 49),(R (R Z6097 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3233 u64 64),(R (R Z7264 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u29 Z1056 29),(R (R Z4663 u42 42) u106 106),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1870,Z5577,Z1870,Z1870⟩,⟨(R u49 Z2682 49),(R (R (R Z6628 u40 40) u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3531,(R (R Z7705 u28 28) u40 40),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3589,(R Z7741 u40 40),(R u65 Z32 65)⟩,⟨(R Z1172 u24 24),Z4701,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1963,Z5619,Z1963,Z1963⟩,⟨(R u22 Z2753 22),Z6714,(R u22 Z2753 22),(R u22 Z2753 22)⟩⟩,⟨⟨(R u65 Z233 65),Z3837,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1375,(R Z4866 u72 72),Z1375,Z1375⟩,⟨(R u12 Z2249 12),(R (R Z5737 u42 42) u106 106),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u113 Z2934 113),Z6863,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u79 Z557 79),Z4154,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u29 Z1504 29),(R (R Z5150 u42 42) u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2420 109),Z5855,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3055,(R Z7011 u40 40),Z3055,Z3055⟩⟩,⟨⟨Z960,Z4520,Z960,Z960⟩,⟨Z1801,Z5404,Z1801,Z1801⟩,⟨(R u49 Z2588 49),Z6268,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3335,(R (R Z7369 u64 64) u128 128),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3642,(R (R Z7790 u64 64) u128 128),(R u65 Z67 65)⟩,⟨(R u88 Z1245 88),(R Z4756 u72 72),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R (R u39 Z2002 39) u40 40),Z5645,(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,⟨Z2787,Z6757,Z2787,Z2787⟩⟩,⟨⟨(R (R Z297 u72 72) u86 86),Z3874,(R (R Z297 u72 72) u86 86),(R (R Z297 u72 72) u86 86)⟩,⟨Z1402,(R Z4900 u72 72),Z1402,Z1402⟩,⟨(R Z2293 u76 76),Z5760,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2979,Z6901,Z2979,Z2979⟩⟩,⟨⟨(R Z694 u16 16),Z4182,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1557 29),Z5178,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2490 49),Z5872,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3099 u128 128),(R Z7124 u28 28),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z988,(R (R Z4564 u42 42) u106 106),Z988,Z988⟩,⟨Z1834,Z5526,Z1834,Z1834⟩,⟨Z2645,Z6444,Z2645,Z2645⟩,⟨Z3399,(R (R (R Z7521 u28 28) u64 64) u128 128),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3721,(R (R Z7829 u64 64) u128 128),(R u1 Z104 1)⟩,⟨(R u93 Z1293 93),(R Z4814 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2198,Z5670,Z2198,Z2198⟩,⟨Z2828,(R Z6807 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R Z3980 u72 72),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1452,Z5104,Z1452,Z1452⟩,⟨(R u109 Z2315 109),(R (R Z5797 u42 42) u106 106),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3006,Z6922,Z3006,Z3006⟩⟩,⟨⟨(R u80 (R u79 Z806 79) 80),Z4310,(R u80 (R u79 Z806 79) 80),(R u80 (R u79 Z806 79) 80)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z5335,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2519 113),Z6024,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3181 u64 64),(R Z7238 u28 28),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u88 Z1026 88),Z4608,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1858,Z5554,Z1858,Z1858⟩,⟨Z2669,Z6556,Z2669,Z2669⟩,⟨Z3489,Z7618,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3771,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1345,(R Z4838 u72 72),Z1345,Z1345⟩,⟨Z2224,Z5700,Z2224,Z2224⟩,⟨(R u88 Z2870 88),Z6842,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4035 u72 72),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1483 29),Z5127,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2357 109),(R (R Z5839 u42 42) u106 106),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3035,(R Z6985 u28 28),Z3035,Z3035⟩⟩,⟨⟨(R u22 Z901 22),Z4454,(R u22 Z901 22),(R u22 Z901 22)⟩,⟨(R Z1733 u42 42),(R (R Z5375 u42 42) u106 106),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2551 113),Z6152,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3254,Z7272,Z3254,Z3254⟩⟩,⟨⟨(R u93 Z1088 93),(R (R Z4668 u42 42) u106 106),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z1906 109),Z5582,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2714 113),Z6644,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3538,(R (R Z7710 u28 28) u40 40),Z3538,Z3538⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33515 ok33515)
