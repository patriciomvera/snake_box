import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s40712 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391803) (lf 17181081620) (lf 57349)) (node (lf 57727112241189) (lf 14228676692) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745161) (lf 7822230230848925761582) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040960235) (lf 1130531059349127182) (lf 16040960235) (lf 16040960235))) (node (node (lf 9740205152082650513412) (lf 3195245) (lf 17181229094) (lf 9740205152082650513412)) (node (lf 61026184060967) (lf 7379508364282998194206) (lf 61026184060967) (lf 61026184060967)) (node (lf 134704738771093) (lf 7822338320538517733428) (lf 134704738771093) (lf 134704738771093)) (node (lf 1144046262788374702) (lf 137999849914406) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 172037) (lf 900827139132686376) (lf 17181769832) (lf 172037)) (node (lf 7986470967) (lf 6641611585233067819048) (lf 7986470967) (lf 7986470967)) (node (lf 1728715) (lf 116561118134336) (lf 1728715) (lf 1728715)) (node (lf 140204310192311) (lf 15838961772) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14966841503) (lf 1008905283517022260) (lf 14966841503) (lf 14966841503)) (node (lf 16980091053) (lf 131952670539816) (lf 16980091053) (lf 16980091053)) (node (lf 1597603) (lf 139654083887216) (lf 1597603) (lf 1597603)) (node (lf 3260675) (lf 130851011411976) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1204363) (lf 3293511) (lf 140747555078166) (lf 1204363)) (node (lf 7046766601) (lf 1135039060579942512) (lf 7046766601) (lf 7046766601)) (node (lf 15772262603) (lf 7896071250339426730030) (lf 15772262603) (lf 15772262603)) (node (lf 68726792429613) (lf 1044920335634071572) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 13624270987) (lf 3277175) (lf 14496235568) (lf 13624270987)) (node (lf 1071961176664227982) (lf 100066161770526) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 103367511432038939215151126) (lf 8855446060660679245876) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153054011731837160) (lf 140754334040102) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5838725143) (lf 878307491996762156) (lf 5838725143) (lf 5838725143)) (node (lf 1107986125593821334) (lf 8264952085320225423400) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510338079) (lf 9372081002112122585152) (lf 6510338079) (lf 6510338079)) (node (lf 2056427) (lf 140751985139800) (lf 2056427) (lf 2056427))) (node (node (lf 29140078370853) (lf 13087719478) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325175) (lf 7527082324569524437036) (lf 17114325175) (lf 17114325175)) (node (lf 16443613413) (lf 137997836648456) (lf 16443613413) (lf 16443613413)) (node (lf 3326217) (lf 9395798028) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9463472261) (lf 3342675) (lf 7969741127546529169444) (lf 9463472261)) (node (lf 15772000427) (lf 7379454321087469649950) (lf 15772000427) (lf 15772000427)) (node (lf 1062970472097464460) (lf 117659421818926) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104127590605) (lf 1044920335768289302) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1171471) (lf 3473791) (lf 13288128580) (lf 1171471)) (node (lf 11216124835161333678120) (lf 112160789856286) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 9076798002144061571222) (lf 109963377180726) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007157) (lf 138001997414468) (lf 2007157) (lf 2007157))) (node (node (lf 963870386419851398) (lf 1144008871808360492) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1007679) (lf 8265006128515753967656) (lf 1007679) (lf 1007679)) (node (lf 193520556818520) (lf 123158993305676) (lf 193520556818520) (lf 193520556818520)) (node (lf 2089087) (lf 81372987424776) (lf 2089087) (lf 2089087))) (node (node (lf 6641602578041397330052) (lf 1135014321366990912) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630403) (lf 8855301941074556616748) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 698136016963354636) (lf 15638257863) (lf 15638257863)) (node (lf 3359007) (lf 7969741115451901263886) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764917767) (lf 3408225) (lf 135250937036836) (lf 4764917767)) (node (lf 130303739125925) (lf 8855211861385427648542) (lf 130303739125925) (lf 130303739125925)) (node (lf 14430134419) (lf 100067638165556) (lf 14430134419) (lf 14430134419)) (node (lf 69826438324271) (lf 11006861348) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1171597) (lf 954849988058832926) (lf 129755660517446) (lf 1171597)) (node (lf 7852171285) (lf 9372026940224896368670) (lf 7852171285) (lf 7852171285)) (node (lf 1008925627905638600) (lf 9371954895824997842998) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1103514964915290292) (lf 1130522267014070342) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 156134677839884) (lf 11677491246) (lf 156134677839884) (lf 156134677839884)) (node (lf 2056347) (lf 9298077839840896450600) (lf 2056347) (lf 2056347)) (node (lf 942147) (lf 138552693194836) (lf 942147) (lf 942147)) (node (lf 141304358904033) (lf 1153012773199069192) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 100616656707719) (lf 1144024264971190339) (lf 100616656707719) (lf 100616656707719)) (node (lf 127008023044231) (lf 9371900847131911159852) (lf 127008023044231) (lf 127008023044231)) (node (lf 13282160193960214593576) (lf 1130533258238197772) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3309863) (lf 675621311187435540) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 155659) (lf 3408193) (lf 8707601875600417259542) (lf 155659)) (node (lf 2751782921) (lf 1080981565829988419) (lf 2751782921) (lf 2751782921)) (node (lf 128107668906183) (lf 98967723868206) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040943787) (lf 1130485979774369812) (lf 16040943787) (lf 16040943787))) (node (node (lf 13490004101) (lf 3285391) (lf 1153040263003439142) (lf 13490004101)) (node (lf 91277957943850287122169870) (lf 8264952079822667284510) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9003002018649834406036) (lf 9298077846437966217268) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856946281) (lf 16845684774) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5704687637) (lf 963877533915988008) (lf 17181802604) (lf 5704687637)) (node (lf 65424633258007) (lf 7822203205952626606120) (lf 65424633258007) (lf 65424633258007)) (node (lf 1663131) (lf 8855401031261475225664) (lf 1663131) (lf 1663131)) (node (lf 1144050111280234678) (lf 16846323828) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 15101075615) (lf 1135006073083625524) (lf 15101075615) (lf 15101075615)) (node (lf 8523358271) (lf 9372080988917983051816) (lf 8523358271) (lf 8523358271)) (node (lf 7852597349) (lf 130852286586990) (lf 7852597349) (lf 7852597349)) (node (lf 3350935) (lf 8560262102494514708488) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3457353) (lf 118757322850326) (lf 1597587)) (node (lf 128104447385737) (lf 16912449603) (lf 128104447385737) (lf 128104447385737)) (node (lf 1679437) (lf 9298023799943902789678) (lf 1679437) (lf 1679437)) (node (lf 139104396091627) (lf 738675561106538518) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5167489035) (lf 3187075) (lf 16375513136) (lf 5167489035)) (node (lf 62125695688749) (lf 7896071241543333707806) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311441748119) (lf 131953475846196) (lf 119311441748119) (lf 119311441748119)) (node (lf 140753663525096) (lf 138001997414448) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 84023517546408279781031942) (lf 954870334929666092) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 450613) (lf 9371756729744811786280) (lf 450613) (lf 450613)) (node (lf 1040479) (lf 117661166649416) (lf 1040479) (lf 1040479)) (node (lf 1711436586065690684) (lf 1130534363923857512) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 88255274414891845003001860) (lf 918841539252813888) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 9371810785588483047582) (lf 9297969755648862617644) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7449944167) (lf 16845438984) (lf 7449944167) (lf 7449944167)) (node (lf 3293453) (lf 129751768203276) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074117765) (lf 3359063) (lf 1153012775078117412) (lf 11074117765)) (node (lf 8633859947400709554314) (lf 8855193846986918133790) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449665551) (lf 9298167915131978907694) (lf 7449665551) (lf 7449665551)) (node (lf 9298240007368016167116) (lf 1130537656955863062) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 3154239495) (lf 878296495940796446) (lf 14496235588) (lf 3154239495)) (node (lf 12148170899) (lf 9371900839435329765406) (lf 12148170899) (lf 12148170899)) (node (lf 1777753) (lf 9298077847537477845046) (lf 1777753) (lf 1777753)) (node (lf 13724936101522781798452) (lf 127553751547972) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5972877333) (lf 819750793317302307) (lf 5972877333) (lf 5972877333)) (node (lf 1548459) (lf 9371810772940340330536) (lf 1548459) (lf 1548459)) (node (lf 15101321433) (lf 9298239989218691383372) (lf 15101321433) (lf 15101321433)) (node (lf 115457101795695841518534718) (lf 675614714117668872) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8412526040113556504708) (lf 918844288233209928) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115943860034904130) (lf 7527172396562072010796) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16040911015) (lf 1130493675819008012) (lf 16040911015) (lf 16040911015)) (node (lf 3490079) (lf 140747018207246) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134560903) (lf 3514795) (lf 1153049058962374692) (lf 10134560903)) (node (lf 130304812884109) (lf 6641611579735509680158) (lf 130304812884109) (lf 130304812884109)) (node (lf 64327135158341) (lf 7822284277342989189172) (lf 64327135158341) (lf 64327135158341)) (node (lf 8523735087) (lf 1044925283906158628) (lf 8523735087) (lf 8523735087))) (node (node (lf 1204243) (lf 10940039198) (lf 17181491270) (lf 1204243)) (node (lf 134702322573461) (lf 6420241649148895789096) (lf 134702322573461) (lf 134702322573461)) (node (lf 123159866671304) (lf 139650191573046) (lf 123159866671304) (lf 123159866671304)) (node (lf 69826975260759) (lf 1071965573368102982) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1302559) (lf 1144009971319988270) (lf 1302559) (lf 1302559)) (node (lf 532541) (lf 8855392010868080934952) (lf 532541) (lf 532541)) (node (lf 1990885) (lf 131955757547606) (lf 1990885) (lf 1990885)) (node (lf 141304224686273) (lf 972852292208689160) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 127005875364007) (lf 1008918479804039244) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466154191170060422) (lf 9371909854331165917228) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789388489) (lf 698139315632504846) (lf 132506789388489) (lf 132506789388489)) (node (lf 3457325) (lf 91269397528596) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 8781397859094644441110) (lf 1138821)) (node (lf 26940786647049) (lf 1144031961552699459) (lf 26940786647049) (lf 26940786647049)) (node (lf 127557845983430) (lf 7379517380278345973806) (lf 127557845983430) (lf 127557845983430)) (node (lf 68727060930667) (lf 85222083821588) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1138699) (lf 3482023) (lf 557104) (lf 1138699)) (node (lf 131403384971407) (lf 9371756724247253647390) (lf 131403384971407) (lf 131403384971407)) (node (lf 1761367) (lf 116560312827956) (lf 1761367) (lf 1761367)) (node (lf 1657386792662171752) (lf 1130531060959739942) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 116558232961156) (lf 11275624488) (lf 17181884534) (lf 116558232961156)) (node (lf 135801968418967) (lf 9297942731852075089960) (lf 135801968418967) (lf 135801968418967)) (node (lf 16980386013) (lf 8855446067257749012544) (lf 16980386013) (lf 16980386013)) (node (lf 2056315) (lf 2097275) (lf 2056315) (lf 2056315))) (node (node (lf 319523) (lf 864791194952532022) (lf 319523) (lf 319523)) (node (lf 8523341871) (lf 7822203208151649861676) (lf 8523341871) (lf 8523341871)) (node (lf 7315693637) (lf 1130485978969063432) (lf 7315693637) (lf 7315693637)) (node (lf 3514795) (lf 666609715228344332) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483101701) (lf 3490125) (lf 135249997512726) (lf 2483101701)) (node (lf 1044928033423917192) (lf 17047249022) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1495254455082893380) (lf 109962840309806) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 139104127639725) (lf 137998776008726) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11610988683) (lf 3416479) (lf 1062968266563715120) (lf 11610988683)) (node (lf 35737416605737) (lf 7822320294045380313118) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311441649815) (lf 139650057355316) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986896979) (lf 138003205521456) (lf 7986896979) (lf 7986896979))) (node (node (lf 100615985488007) (lf 1008913530458210348) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362510377) (lf 8264961092519480180776) (lf 4362510377) (lf 4362510377)) (node (lf 17114603743) (lf 138551887888456) (lf 17114603743) (lf 17114603743)) (node (lf 141304224653501) (lf 1130534364192292972) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 125905692598437) (lf 1080969474624847936) (lf 125905692598437) (lf 125905692598437)) (node (lf 17248559295) (lf 8264961094718503436332) (lf 17248559295) (lf 17248559295)) (node (lf 7986864231) (lf 1130533257969762312) (lf 7986864231) (lf 7986864231)) (node (lf 3277079) (lf 8781316789903305113614) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1006706695) (lf 3359067) (lf 140748494602276) (lf 1006706695)) (node (lf 26941055082509) (lf 6420241643651337650206) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 138550143057966) (lf 1728595) (lf 1728595)) (node (lf 9298226494919463764140) (lf 1130494776941264932) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11745222795) (lf 810734798842003486) (lf 16375513156) (lf 11745222795)) (node (lf 16308920467) (lf 9298122870339612098590) (lf 16308920467) (lf 16308920467)) (node (lf 5973401673) (lf 9371900852629469298742) (lf 5973401673) (lf 5973401673)) (node (lf 134706483601589) (lf 138004682096708) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 172041) (lf 900815593925050414) (lf 172041) (lf 172041)) (node (lf 1564843) (lf 8265042157312772997160) (lf 1564843) (lf 1564843)) (node (lf 17248821469) (lf 9372081008709192351820) (lf 17248821469) (lf 17248821469)) (node (lf 9445881521099734106334) (lf 90169080578056) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 88858040197222780681601030) (lf 1080973869248479299) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681115943859833552900) (lf 8265060173910305767468) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9076870068535266164902) (lf 85221546950668) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227941) (lf 127552879132686) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208351879) (lf 3260771) (lf 1107976775717486630) (lf 11208351879)) (node (lf 1062952877763674252) (lf 7895990176750040891422) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 48933972254741) (lf 105565196386356) (lf 48933972254741) (lf 48933972254741)) (node (lf 140203907735783) (lf 1071946881670430756) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10134659219) (lf 1135014319085289502) (lf 129756868477016) (lf 10134659219)) (node (lf 846776247694688404) (lf 7527046293573482151976) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1810643) (lf 7896125303430559924288) (lf 1810643) (lf 1810643)) (node (lf 69826975031351) (lf 1107994370387132486) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1288081174635470870) (lf 864790095440904244) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 499757) (lf 8265105207707556298792) (lf 499757) (lf 499757)) (node (lf 1990887) (lf 139652339056726) (lf 1990887) (lf 1990887)) (node (lf 1157564759124213952) (lf 9127362568) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 8486322024707362447522) (lf 1135019267223158860) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57729259987013) (lf 9371954890327439704108) (lf 57729259987013) (lf 57729259987013)) (node (lf 1080992019110461640) (lf 1130494775464869902) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3211569) (lf 9932668948) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1138823) (lf 3342661) (lf 1044917583901753366) (lf 1138823)) (node (lf 57727112224777) (lf 15033172035) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044953874296258696) (lf 100067235512366) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 68727060930637) (lf 10403086356) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9597722763) (lf 3277173) (lf 13288128560) (lf 9597722763)) (node (lf 855780147877691534) (lf 7822239229252087496734) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 65426781003847) (lf 8855401024664405458996) (lf 65426781003847) (lf 65426781003847)) (node (lf 132507192107241) (lf 1130537658029604902) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1237015) (lf 783720904101576748) (lf 1153056759033544792) (lf 1237015)) (node (lf 135801968320663) (lf 7379508369780556333096) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826911) (lf 9298239982621621616704) (lf 1826911) (lf 1826911)) (node (lf 1007723) (lf 1071975468972752984) (lf 1007723) (lf 1007723))) (node (node (lf 1368227) (lf 963870381587324982) (lf 1368227) (lf 1368227)) (node (lf 12953575583) (lf 9297942734051098345516) (lf 12953575583) (lf 12953575583)) (node (lf 6778560549) (lf 1130494775062216712) (lf 6778560549) (lf 6778560549)) (node (lf 3178761) (lf 91268860657676) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630618117) (lf 3539279) (lf 1153040261929697302) (lf 4630618117)) (node (lf 3154485291) (lf 6420223629252828135454) (lf 3154485291) (lf 3154485291)) (node (lf 129757137707210) (lf 8855392014166615818286) (lf 129757137707210) (lf 129757137707210)) (node (lf 132507057823917) (lf 1130512368188047382) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13758472325) (lf 3539325) (lf 140751984590896) (lf 13758472325)) (node (lf 11215908654132681343016) (lf 9371846796239801221150) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 122609976533143) (lf 8265006136212335362102) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577880275) (lf 138004547862576) (lf 16577880275) (lf 16577880275))) (node (node (lf 819742003734659206) (lf 11543273516) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 516157) (lf 9371765736944066543656) (lf 516157) (lf 516157)) (node (lf 17114587295) (lf 9298113888429124780108) (lf 17114587295) (lf 17114587295)) (node (lf 9445872513900345131196) (lf 140754334695542) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 99517413499013) (lf 12885450816) (lf 99517413499013) (lf 99517413499013)) (node (lf 565315) (lf 9371765739143089799212) (lf 565315) (lf 565315)) (node (lf 7986798631) (lf 1130537656016338952) (lf 7986798631) (lf 7986798631)) (node (lf 3440925) (lf 8781325797102559870990) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1543626759) (lf 3490139) (lf 127554355527716) (lf 1543626759)) (node (lf 59926403915789) (lf 7527046288075924013086) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430150867) (lf 7822239241346715402292) (lf 14430150867) (lf 14430150867)) (node (lf 8523751535) (lf 137999715696676) (lf 8523751535) (lf 8523751535))) (node (node (lf 96217938911371) (lf 900806791725080606) (lf 140751984590916) (lf 96217938911371)) (node (lf 64324987412517) (lf 9298167906335885885470) (lf 64324987412517) (lf 64324987412517)) (node (lf 123709622509781) (lf 9298122883533751631926) (lf 123709622509781) (lf 123709622509781)) (node (lf 134705544077493) (lf 17181139012) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1261056275651919880) (lf 963865983540813870) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1466523) (lf 9371846801737359360040) (lf 1466523) (lf 1466523)) (node (lf 942181) (lf 9371909876321398472788) (lf 942181) (lf 942181)) (node (lf 9408965512754617893054) (lf 747672308155727880) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88859811120685952352403462) (lf 13422362691) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56630687883271) (lf 7896161321232462676012) (lf 56630687883271) (lf 56630687883271)) (node (lf 13282160193960349040680) (lf 16845471756) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3162407) (lf 8560262105793049591822) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13356032135) (lf 3211625) (lf 118758396592166) (lf 13356032135)) (node (lf 26941189349415) (lf 9297942726354516951070) (lf 26941189349415) (lf 26941189349415)) (node (lf 134704738771155) (lf 7896107282434980642868) (lf 134704738771155) (lf 134704738771155)) (node (lf 140203773452463) (lf 140754334023716) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161207443) (lf 774711505823563816) (lf 17181638744) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 8855211866882985787432) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827027) (lf 9371864829330008408128) (lf 1827027) (lf 1827027)) (node (lf 140204310421687) (lf 14496522328) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 12819095703) (lf 954862087988478004) (lf 12819095703) (lf 12819095703)) (node (lf 12953559213) (lf 8855446054063609479208) (lf 12953559213) (lf 12953559213)) (node (lf 1925315) (lf 138553498501216) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 7969885227341442498568) (lf 3162371) (lf 3162371))) (node (node (lf 1384489) (lf 1008922877850550356) (lf 1384489) (lf 1384489)) (node (lf 57729259986953) (lf 139649520484396) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080992019110232232) (lf 1130512367651176462) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3162419) (lf 129752305074196) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 286725) (lf 3506491) (lf 9002983966861419020308) (lf 286725)) (node (lf 3288670247) (lf 1135023667417153620) (lf 3288670247) (lf 3288670247)) (node (lf 12101460469257547055112) (lf 7896017207143898185774) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15906726091) (lf 1071941932995690510) (lf 15906726091) (lf 15906726091))) (node (node (lf 11342520455) (lf 3244397) (lf 8560262118987189125158) (lf 11342520455)) (node (lf 61026184060943) (lf 7527082316872943042590) (lf 61026184060943) (lf 61026184060943)) (node (lf 134705007206549) (lf 8265060178308352278580) (lf 134705007206549) (lf 134705007206549)) (node (lf 1144046262788341934) (lf 891803996086911014) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 434197) (lf 918826688060915747) (lf 130857722298476) (lf 434197)) (node (lf 3691307031) (lf 6715398561528040243240) (lf 3691307031) (lf 3691307031)) (node (lf 2056403) (lf 9298113881832055013440) (lf 2056403) (lf 2056403)) (node (lf 135805189939383) (lf 16846258284) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 8191210140077751713934) (lf 1008913530995081268) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564735) (lf 9298239969427482083368) (lf 1564735) (lf 1564735)) (node (lf 8929278100447367282850) (lf 139654889193596) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293443) (lf 134149546344456) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335435) (lf 3342663) (lf 10066886678) (lf 1335435)) (node (lf 92919941079177) (lf 1144046255204073539) (lf 92919941079177) (lf 92919941079177)) (node (lf 13758980235) (lf 8265006131814288850990) (lf 13758980235) (lf 13758980235)) (node (lf 68726792233005) (lf 1130531059751780372) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13624500363) (lf 3309943) (lf 15570108464) (lf 13624500363)) (node (lf 8781505959233624260750) (lf 9297978755151535980574) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215052822) (lf 123157382692916) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 132507124990184) (lf 10402431024) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5838921751) (lf 900827139401121836) (lf 5838921751) (lf 5838921751)) (node (lf 1107989974220062870) (lf 8855247895680004816936) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 778327) (lf 112163608428616) (lf 778327) (lf 778327)) (node (lf 2072701) (lf 140754334449752) (lf 2072701) (lf 2072701))) (node (node (lf 88253503491431971867082756) (lf 1135007169977540662) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819226783) (lf 8264952087519248678956) (lf 12819226783) (lf 12819226783)) (node (lf 15906676901) (lf 891797947497889800) (lf 15906676901) (lf 15906676901)) (node (lf 3178765) (lf 108861046964236) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000343173) (lf 3391829) (lf 8560036937906308562980) (lf 10000343173)) (node (lf 11745452171) (lf 7527028273677414498334) (lf 11745452171) (lf 11745452171)) (node (lf 129757137707148) (lf 9371909855430677545006) (lf 129757137707148) (lf 129757137707148)) (node (lf 139104127590573) (lf 1130531059885998102) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 25840603750411) (lf 3506559) (lf 972886377069330500) (lf 25840603750411)) (node (lf 1466419) (lf 9298077834343338311710) (lf 1466419) (lf 1466419)) (node (lf 9076770979996205891734) (lf 9371846809433940754486) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 68727329415253) (lf 1269828) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 7896026205551422750854) (lf 1144021519279570988) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11585104751533025017898) (lf 8855301938875533361192) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 193520556818520) (lf 9298167931624653324364) (lf 193520556818520) (lf 193520556818520)) (node (lf 14093884496544902529118) (lf 7969660047360073564168) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8412526040113757855906) (lf 1144019869408149568) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1663171) (lf 105564659515436) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 698139315498287116) (lf 15638257831) (lf 15638257831)) (node (lf 3408159) (lf 1153012773601722382) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4765048839) (lf 3440993) (lf 17181212708) (lf 4765048839)) (node (lf 103915460010125) (lf 94568603549726) (lf 103915460010125) (lf 103915460010125)) (node (lf 16309182611) (lf 9297978767246163886132) (lf 16309182611) (lf 16309182611)) (node (lf 7449960495) (lf 16845668388) (lf 7449960495) (lf 7449960495))) (node (node (lf 1171593) (lf 1080950779504255006) (lf 130855172161606) (lf 1171593)) (node (lf 64324987297813) (lf 138549069316126) (lf 64324987297813) (lf 64324987297813)) (node (lf 123159866687700) (lf 131953610063926) (lf 123159866687700) (lf 123159866687700)) (node (lf 9298262528114529304756) (lf 1044943975603830854) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 19059081228) (lf 13087653934) (lf 19059081228) (lf 19059081228)) (node (lf 9224227824150015983770) (lf 9371864816135868874792) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 106994141370981130044981282) (lf 139652204838996) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304358904001) (lf 74771354484744) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 127005875314855) (lf 1144024269602144328) (lf 127005875314855) (lf 127005875314855)) (node (lf 1035945575462789314) (lf 8855401020266358947884) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 132506789404873) (lf 1071941932861472780) (lf 132506789404873) (lf 132506789404873)) (node (lf 3326247) (lf 82473304375316) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548875) (lf 3506497) (lf 747680004737122326) (lf 548875)) (node (lf 7046766631) (lf 14362001475) (lf 7046766631) (lf 7046766631)) (node (lf 119310502125705) (lf 9297969756748374245422) (lf 119310502125705) (lf 119310502125705)) (node (lf 15772246187) (lf 1130493676355878932) (lf 15772246187) (lf 15772246187))) (node (node (lf 110512261111941) (lf 3342703) (lf 1153049059096592422) (lf 110512261111941)) (node (lf 91277957943849737030778894) (lf 8855247890182446678046) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1098997070630109332) (lf 9371864822732938641460) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 62129856946225) (lf 972868789379727398) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 117110136283283) (lf 1008913530189774888) (lf 135255903092846) (lf 117110136283283)) (node (lf 65424633159703) (lf 7895990182247599030312) (lf 65424633159703) (lf 65424633159703)) (node (lf 9224371956932425629850) (lf 117660629778496) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1112522164304265398) (lf 16510050422) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1843393) (lf 1135006070465912884) (lf 1843393) (lf 1843393)) (node (lf 4228309023) (lf 6641611587432091074604) (lf 4228309023) (lf 4228309023)) (node (lf 7047258181) (lf 698134917183275016) (lf 7047258181) (lf 7047258181)) (node (lf 3416479) (lf 1153040260990173192) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7158066364012550996100) (lf 3375437) (lf 127553416003606) (lf 7158066364012550996100)) (node (lf 92919873962120) (lf 16913031292) (lf 92919873962120) (lf 92919873962120)) (node (lf 42336231399437) (lf 9371810776238875213870) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057873101) (lf 747682760361295894) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5167489029) (lf 3219847) (lf 16509747248) (lf 5167489029)) (node (lf 35737416622121) (lf 8855301933377975222302) (lf 35737416622121) (lf 35737416622121)) (node (lf 122610110881991) (lf 9298239976024551850036) (lf 122610110881991) (lf 122610110881991)) (node (lf 1990771) (lf 1269808) (lf 1990771) (lf 1990771))) (node (node (lf 100615985488019) (lf 963864884029186092) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362526761) (lf 7084369471799921393704) (lf 4362526761) (lf 4362526761)) (node (lf 778271) (lf 123158724870216) (lf 778271) (lf 778271)) (node (lf 141304224719085) (lf 1130537662458789992) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88255274414894044026257412) (lf 954870336271843392) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1581121) (lf 9371756731943835041836) (lf 1581121) (lf 1581121)) (node (lf 7986815079) (lf 1130522262853320712) (lf 7986815079) (lf 7986815079)) (node (lf 3162383) (lf 17181016076) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074183301) (lf 3408215) (lf 11006246948) (lf 11074183301)) (node (lf 1417261) (lf 92369580261406) (lf 1417261) (lf 1417261)) (node (lf 1504262754990112838) (lf 9371954891426951331886) (lf 1504262754990112838) (lf 1504262754990112838)) (node (lf 9298240007368016167084) (lf 1107970730551590934) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 3154370575) (lf 783713201077731358) (lf 15570108484) (lf 3154370575)) (node (lf 16308936883) (lf 8265105202209998159902) (lf 16308936883) (lf 16308936883)) (node (lf 53332287348821) (lf 8855392018564662329398) (lf 53332287348821) (lf 53332287348821)) (node (lf 13724904574675183108148) (lf 138004279394372) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 188425) (lf 819750800632234030) (lf 188425) (lf 188425)) (node (lf 1548443) (lf 7527172394363048755240) (lf 1548443) (lf 1548443)) (node (lf 17248821471) (lf 9372026965513663807564) (lf 17248821471) (lf 17248821471)) (node (lf 141304358953199) (lf 82472499068936) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1368103) (lf 954873077803057219) (lf 1368103) (lf 1368103)) (node (lf 97926090784102505085681668) (lf 7822320301741961707564) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577781959) (lf 747682759690207244) (lf 16577781959) (lf 16577781959)) (node (lf 3522847) (lf 9530015758) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208302727) (lf 3539297) (lf 11140464678) (lf 11208302727)) (node (lf 846771849111306380) (lf 7084333437505344225310) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 46734814781461) (lf 7896071253637961613364) (lf 46734814781461) (lf 46734814781461)) (node (lf 110621361578709332567834670) (lf 1130531060825522212) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1543675923) (lf 10603749406) (lf 8560262136579375169606) (lf 1543675923)) (node (lf 103915996881045) (lf 6641602578033813061672) (lf 103915996881045) (lf 103915996881045)) (node (lf 778315) (lf 8265042170506912530496) (lf 778315) (lf 778315)) (node (lf 69826975260727) (lf 1130534361642156102) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 34636696838159) (lf 1144021519413788718) (lf 34636696838159) (lf 34636696838159)) (node (lf 8389140541) (lf 116559507521576) (lf 8389140541) (lf 8389140541)) (node (lf 1876163) (lf 9298239994716249522262) (lf 1876163) (lf 1876163)) (node (lf 141304224555201) (lf 1044909887320358920) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 127005338427527) (lf 1080976073842098252) (lf 127005338427527) (lf 127005338427527)) (node (lf 1035945575395639430) (lf 8855446056262632734764) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132506789388457) (lf 698140415144149006) (lf 132506789388457) (lf 132506789388457)) (node (lf 3359023) (lf 9932505108) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 891795194289455126) (lf 1204357)) (node (lf 57727649128485) (lf 1080987066810892384) (lf 57727649128485) (lf 57727649128485)) (node (lf 118760746303624) (lf 7896026214343152943150) (lf 118760746303624) (lf 118760746303624)) (node (lf 68726792478797) (lf 137998641954836) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1006739467) (lf 3178869) (lf 118753161936944) (lf 1006739467)) (node (lf 131404458746023) (lf 7084369466302363254814) (lf 131404458746023) (lf 131404458746023)) (node (lf 65426915254343) (lf 9298113875234985246772) (lf 65426915254343) (lf 65426915254343)) (node (lf 1657386792662171696) (lf 1130533259983028262) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 116560313360530) (lf 13087604776) (lf 8781695132953935151192) (lf 116560313360530)) (node (lf 105015642742935) (lf 9371729708147047514152) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832804045) (lf 123158187999296) (lf 14832804045) (lf 14832804045)) (node (lf 1024123) (lf 2097403) (lf 1024123) (lf 1024123))) (node (node (lf 352291) (lf 878307492667850806) (lf 352291) (lf 352291)) (node (lf 8523341855) (lf 7895990184446622285868) (lf 8523341855) (lf 8523341855)) (node (lf 7315693605) (lf 738675560167014408) (lf 7315693605) (lf 7315693605)) (node (lf 3547567) (lf 81373255860236) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 3359055) (lf 17181098006) (lf 4630585349)) (node (lf 127554691580040) (lf 1144052852273938499) (lf 127554691580040) (lf 127554691580040)) (node (lf 1495237412451287052) (lf 9371846805035894243374) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 130307900154029) (lf 85222218039318) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13758472331) (lf 3441021) (lf 1071975465952673840) (lf 13758472331)) (node (lf 62125695672361) (lf 8855337962174994251806) (lf 62125695672361) (lf 62125695672361)) (node (lf 135804250415255) (lf 9372080995515052818484) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577896691) (lf 127553751547952) (lf 16577896691) (lf 16577896691))) (node (node (lf 118208171532423) (lf 1080971124496269356) (lf 118208171532423) (lf 118208171532423)) (node (lf 532533) (lf 8855256902879259574312) (lf 532533) (lf 532533)) (node (lf 15101321375) (lf 139651399532616) (lf 15101321375) (lf 15101321375)) (node (lf 139104664527069) (lf 1130537662727225452) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 99517145063557) (lf 1080971125838446656) (lf 99517145063557) (lf 99517145063557)) (node (lf 17248559293) (lf 8855256905078282829868) (lf 17248559293) (lf 17248559293)) (node (lf 7449927751) (lf 1071941932593037320) (lf 7449927751) (lf 7449927751)) (node (lf 3424537) (lf 6124994650483552600078) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1543577607) (lf 3391835) (lf 11006410788) (lf 1543577607)) (node (lf 59926672416805) (lf 6641602572536254922782) (lf 59926672416805) (lf 59926672416805)) (node (lf 5839167571) (lf 139649654702126) (lf 5839167571) (lf 5839167571)) (node (lf 9298240007367613317292) (lf 90170355744804) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10671480967) (lf 864780749256523806) (lf 16509747268) (lf 10671480967)) (node (lf 8929043885775664726162) (lf 9371909846634584522782) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510288981) (lf 8265105215404137693238) (lf 6510288981) (lf 6510288981)) (node (lf 139104664461525) (lf 134150821412932) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5972860937) (lf 900815587818102830) (lf 5972860937) (lf 5972860937)) (node (lf 1564827) (lf 8855337967672552390696) (lf 1564827) (lf 1564827)) (node (lf 17248821465) (lf 8855401042256591503444) (lf 17248821465) (lf 17248821465)) (node (lf 9445881521099734106302) (lf 8560027915313891016712) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88859811120685952419553314) (lf 1080973874818842696) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1630279) (lf 8855355984270085161004) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 137998105083916) (lf 1908841) (lf 1908841)) (node (lf 3260709) (lf 129751902421006) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355835527) (lf 3309923) (lf 140748628820006) (lf 13355835527)) (node (lf 8707709974640019669132) (lf 8264925058224903012382) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 64327135043605) (lf 9298023803242437673012) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192058031) (lf 1130534359360454692) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12013707411) (lf 1144001175226966046) (lf 130856380121176) (lf 12013707411)) (node (lf 1098981675319574692) (lf 7822194198753371848744) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1810635) (lf 8265060184905422045248) (lf 1810635) (lf 1810635)) (node (lf 13798732086116386390070) (lf 1130538759688732742) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1288081174635470862) (lf 900818892459933748) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 8389107757) (lf 8855401018067335692328) (lf 8389107757) (lf 8389107757)) (node (lf 1892547) (lf 131956428636256) (lf 1892547) (lf 1892547)) (node (lf 9482770506746634698944) (lf 972852292208853000) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 8486285992611741450374) (lf 1135019269370642508) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 40136939708425) (lf 131952938975276) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080992019110461608) (lf 85221681004558) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3244337) (lf 108861583835156) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204359) (lf 3162439) (lf 1062931982679670806) (lf 1204359)) (node (lf 3288670217) (lf 15033983072) (lf 3288670217) (lf 3288670217)) (node (lf 127557845983368) (lf 9297978763947629002798) (lf 127557845983368) (lf 127557845983368)) (node (lf 68727060930605) (lf 16845537300) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11476770955) (lf 3309941) (lf 972886377069330480) (lf 11476770955)) (node (lf 1071961176664260774) (lf 7896026205547059920926) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 65426781003799) (lf 117659824472116) (lf 65426781003799) (lf 65426781003799)) (node (lf 141303419363565) (lf 1107976778201088038) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 2080563219) (lf 878297596391964716) (lf 2080563219) (lf 2080563219)) (node (lf 855784546461073558) (lf 7527082322370501181480) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510338135) (lf 9372026958916594040896) (lf 6510338135) (lf 6510338135)) (node (lf 2072827) (lf 1130534362850115672) (lf 2072827) (lf 2072827))) (node (node (lf 1400995) (lf 963877534855512118) (lf 1400995) (lf 1400995)) (node (lf 17114341567) (lf 9371729710346070769708) (lf 17114341567) (lf 17114341567)) (node (lf 15906709733) (lf 85221278351368) (lf 15906709733) (lf 15906709733)) (node (lf 3211529) (lf 9395634188) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483200005) (lf 3162451) (lf 1153052356557783062) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 6641584558137745408030) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120960038027404) (lf 116559910174766) (lf 120960038027404) (lf 120960038027404)) (node (lf 139104396091597) (lf 10403102742) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13758734477) (lf 3359103) (lf 140753461166128) (lf 13758734477)) (node (lf 91882494649641645491191848) (lf 7896125284738862252062) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 135804116066455) (lf 8855301946572114755638) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880243) (lf 130852286480432) (lf 16577880243) (lf 16577880243))) (node (node (lf 963857191810515078) (lf 13087637548) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 499755) (lf 7379562412976084877352) (lf 499755) (lf 499755)) (node (lf 1144037465621446814) (lf 9371900864724097204300) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 9445872513900345000124) (lf 8781289765007005958152) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 125906229502117) (lf 13087801408) (lf 125906229502117) (lf 125906229502117)) (node (lf 581699) (lf 7527136367765052981292) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 1107970729612066824) (lf 6912794663) (lf 6912794663)) (node (lf 3473693) (lf 1153003977508569102) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617368583) (lf 3539291) (lf 129753378816036) (lf 2617368583)) (node (lf 90673421238059478307651620) (lf 7822194193255813709854) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16309199059) (lf 7896026217641687826484) (lf 16309199059) (lf 16309199059)) (node (lf 69826572574767) (lf 891802896575283236) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 96217938911367) (lf 900827138461597726) (lf 140753058463812) (lf 96217938911367)) (node (lf 64324987412501) (lf 9371954882630858309662) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311441764553) (lf 9371909859828724056118) (lf 119311441764553) (lf 119311441764553)) (node (lf 1135041812513980628) (lf 17180876868) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1302683) (lf 1080959579020197934) (lf 1302683) (lf 1302683)) (node (lf 2056371) (lf 7822338313941447966760) (lf 2056371) (lf 2056371)) (node (lf 827459) (lf 123159530176596) (lf 827459) (lf 827459)) (node (lf 141304359002353) (lf 91268592222216) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 100617059377319) (lf 13423370312) (lf 100617059377319) (lf 100617059377319)) (node (lf 98531217821732469624815622) (lf 8265096202707324796972) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807456308923179341512744) (lf 972862741059141644) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3211559) (lf 8781623034677966864398) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7305658333200028598407) (lf 3228009) (lf 127554489745446) (lf 7305658333200028598407)) (node (lf 26941189349391) (lf 9371729702649489375262) (lf 26941189349391) (lf 26941189349391)) (node (lf 119311307530389) (lf 109963242962996) (lf 119311307530389) (lf 119311307530389)) (node (lf 1144046262788374758) (lf 91269867372582) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 7748434236364146507923) (lf 878296496611885096) (lf 129757942218856) (lf 7748434236364146507923)) (node (lf 1098981675319459988) (lf 94569274638376) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1827019) (lf 7896161332227578953792) (lf 1827019) (lf 1827019)) (node (lf 135805995245751) (lf 16846094424) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 14966579351) (lf 963869282075574307) (lf 14966579351) (lf 14966579351)) (node (lf 16980123837) (lf 123156577386536) (lf 16980123837) (lf 16980123837)) (node (lf 1925283) (lf 139653010145376) (lf 1925283) (lf 1925283)) (node (lf 3187075) (lf 118756383326216) (lf 3187075) (lf 3187075))) (node (node (lf 26940786663461) (lf 1080980471888609364) (lf 26940786663461) (lf 26940786663461)) (node (lf 57730333745221) (lf 9372080991117006307372) (lf 57730333745221) (lf 57730333745221)) (node (lf 1080992018976014504) (lf 10403037198) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3277107) (lf 130851816718356) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 90119) (lf 3350935) (lf 1153040261795479572) (lf 90119)) (node (lf 26940786663433) (lf 1144030862041055299) (lf 26940786663433) (lf 26940786663433)) (node (lf 12101532526851584983048) (lf 8264952088618760306734) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 15906726059) (lf 1130534357884059662) (lf 15906726059) (lf 15906726059))) (node (node (lf 13490004103) (lf 3309933) (lf 8781623047872106397734) (lf 13490004103)) (node (lf 61026049777679) (lf 7822230222052832739358) (lf 61026049777679) (lf 61026049777679)) (node (lf 1098999269854716114) (lf 8855355988668131672116) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1144045712696983726) (lf 1130512369261789222) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 696341) (lf 918841537642201128) (lf 134156257230956) (lf 696341)) (node (lf 7986405415) (lf 7084333443002902364200) (lf 7986405415) (lf 7986405415)) (node (lf 1728667) (lf 9371900858127027437632) (lf 1728667) (lf 1728667)) (node (lf 1144050111280365782) (lf 15973179502) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1581215) (lf 12080930868) (lf 1581215) (lf 1581215)) (node (lf 4362592303) (lf 138549740404776) (lf 4362592303) (lf 4362592303)) (node (lf 1876069) (lf 85221278965768) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 135249057988616) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597579) (lf 3375433) (lf 108861718052886) (lf 1597579)) (node (lf 128104447402149) (lf 1144046259834699888) (lf 128104447402149) (lf 128104447402149)) (node (lf 15772246155) (lf 8855301942174068244526) (lf 15772246155) (lf 15772246155)) (node (lf 110016824881924623630630956) (lf 1071941933398343700) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 7453250302387237781643) (lf 3342711) (lf 15838576688) (lf 7453250302387237781643)) (node (lf 26941189365801) (lf 7527136360068471586846) (lf 26941189365801) (lf 26941189365801)) (node (lf 119311441748167) (lf 9298167918430513791028) (lf 119311441748167) (lf 119311441748167)) (node (lf 140753663541484) (lf 16844881968) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 30238650327059) (lf 918828892922937388) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076653868811560468630) (lf 98967321215016) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8523604055) (lf 9298077857433082495048) (lf 8523604055) (lf 8523604055)) (node (lf 14020088513050675347516) (lf 1130533264412213352) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88255274414894044227608610) (lf 1144014369366499382) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17114325167) (lf 8855247897879028072492) (lf 17114325167) (lf 17114325167)) (node (lf 16443547813) (lf 1130512367248523272) (lf 16443547813) (lf 16443547813)) (node (lf 3195149) (lf 118756651761676) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074084997) (lf 3424597) (lf 8707610890496253411364) (lf 11074084997)) (node (lf 15772016811) (lf 7895963155152276619294) (lf 15772016811) (lf 15772016811)) (node (lf 5033746447) (lf 8855446057362144362542) (lf 5033746447) (lf 5033746447)) (node (lf 130307497500845) (lf 1071941933532561430) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 2080497675) (lf 878294296917508126) (lf 1044943972181000260) (lf 2080497675)) (node (lf 92487031301390908245950482) (lf 116558836432926) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9076798002144061472918) (lf 8265060179407863906358) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727329415221) (lf 2056260) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1543675913) (lf 810743593928343587) (lf 1543675913) (lf 1543675913)) (node (lf 1564861) (lf 105564391079976) (lf 1564861) (lf 1564861)) (node (lf 23623114846) (lf 9371954907919625748556) (lf 23623114846) (lf 23623114846)) (node (lf 14093884496544902398014) (lf 9002677715489687502856) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8412490009117514285188) (lf 1144019866924638272) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1728707) (lf 9298023798844391161900) (lf 1728707) (lf 1728707)) (node (lf 16577847527) (lf 698140415009931276) (lf 16577847527) (lf 16577847527)) (node (lf 3440927) (lf 9529851918) (lf 3440927) (lf 3440927)))) (node (node (node (lf 79187223900077411688054791) (lf 3473761) (lf 8560262117887677497380) (lf 79187223900077411688054791)) (node (lf 130304812884133) (lf 9297933719155262193694) (lf 130304812884133) (lf 130304812884133)) (node (lf 8929188018558074372242) (lf 9371765743541136310324) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8523735143) (lf 972867689868099620) (lf 8523735143) (lf 8523735143))) (node (node (lf 1155209) (lf 1080971123556745246) (lf 134153707094086) (lf 1155209)) (node (lf 99517816152213) (lf 139648580960286) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311374647496) (lf 9298239977124063477814) (lf 119311374647496) (lf 119311374647496)) (node (lf 1135041811574325428) (lf 1130531063107223622) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 19059408916) (lf 1135002774548742190) (lf 19059408916) (lf 19059408916)) (node (lf 1548349) (lf 7896161319033439420456) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 9372081013107238862932) (lf 1892581) (lf 1892581)) (node (lf 141304358772929) (lf 891787497708060680) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 127004935774343) (lf 954875284275494988) (lf 127004935774343) (lf 127004935774343)) (node (lf 963880284776317062) (lf 117659287601196) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 132506789404841) (lf 1098963530625744908) (lf 132506789404841) (lf 132506789404841)) (node (lf 3195179) (lf 7969669061156398088212) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 91269531746326) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 14362894422) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147913) (lf 9371756733043346669614) (lf 128106595147913) (lf 128106595147913)) (node (lf 9224444023324234301610) (lf 747682760227078164) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13490266249) (lf 3408241) (lf 1153052357631524902) (lf 13490266249)) (node (lf 96218744414351) (lf 98966650126366) (lf 96218744414351) (lf 96218744414351)) (node (lf 1098999269653364884) (lf 7896161325630509187124) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 62129856913457) (lf 1130522264866586662) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117110136283269) (lf 1080956277062172707) (lf 17181818990) (lf 117110136283269)) (node (lf 100617327796375) (lf 8264925063722461151272) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101305045) (lf 9298122889031309770816) (lf 15101305045) (lf 15101305045)) (node (lf 1144050110474928310) (lf 16846340214) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 15033958558) (lf 1144013269854871604) (lf 15033958558) (lf 15033958558)) (node (lf 8523341879) (lf 6715398563727063498796) (lf 8523341879) (lf 8523341879)) (node (lf 7047258149) (lf 1130481580922486792) (lf 7047258149) (lf 7047258149)) (node (lf 3449251) (lf 1153049057083326472) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1089541) (lf 3391821) (lf 129752439291926) (lf 1089541)) (node (lf 127554691580068) (lf 17046986878) (lf 127554691580068) (lf 127554691580068)) (node (lf 59928551710733) (lf 7822320302841473335342) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507057873069) (lf 1130494776001740822) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5167751181) (lf 3375485) (lf 2097200) (lf 5167751181)) (node (lf 62125695688745) (lf 105563719991326) (lf 62125695688745) (lf 62125695688745)) (node (lf 135804653084887) (lf 9372026952319524274228) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986913395) (lf 2056240) (lf 7986913395) (lf 7986913395))) (node (node (lf 118208171532435) (lf 1008900880973791267) (lf 118208171532435) (lf 118208171532435)) (node (lf 532535) (lf 7379517376979811090472) (lf 532535) (lf 532535)) (node (lf 8523603999) (lf 131954818023496) (lf 8523603999) (lf 8523603999)) (node (lf 141304224719069) (lf 1108013062084804712) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 99517413531813) (lf 963877535526600768) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362575921) (lf 7822239236948668891180) (lf 4362575921) (lf 4362575921)) (node (lf 7047274567) (lf 1044920334828765192) (lf 7047274567) (lf 7047274567)) (node (lf 3211535) (lf 1153040261258608652) (lf 3211535) (lf 3211535)))) (node (node (node (lf 738671712145571973) (lf 3424599) (lf 972867685371478052) (lf 738671712145571973)) (node (lf 26941055131661) (lf 9297915704756752678942) (lf 26941055131661) (lf 26941055131661)) (node (lf 1504253957554880526) (lf 131953073193006) (lf 1504253957554880526) (lf 1504253957554880526)) (node (lf 8855504637150434525356) (lf 1130538756467507222) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9961448981879698046982) (lf 878297595452440606) (lf 15838576708) (lf 9961448981879698046982)) (node (lf 12282388627) (lf 8855401012569777553438) (lf 12282388627) (lf 12282388627)) (node (lf 5973401685) (lf 116560447045686) (lf 5973401685) (lf 5973401685)) (node (lf 139104664576213) (lf 138004547862596) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5972877321) (lf 864786796906020910) (lf 5972877321) (lf 5972877321)) (node (lf 2056381) (lf 7822320299542938452008) (lf 2056381) (lf 2056381)) (node (lf 141302345474265) (lf 138552156323916) (lf 141302345474265) (lf 141302345474265)) (node (lf 141304358953183) (lf 7969669054559328321544) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 30239724216359) (lf 963880277192015939) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681079912863791333380) (lf 7896107278036934131756) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781927) (lf 85221546786828) (lf 16577781927) (lf 16577781927)) (node (lf 3178789) (lf 108861181181966) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355786375) (lf 3162467) (lf 972868784883105830) (lf 13355786375)) (node (lf 1062952877763674276) (lf 7527055295275178770462) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 64327135158293) (lf 8265006135112823734324) (lf 64327135158293) (lf 64327135158293)) (node (lf 140203907735787) (lf 1062939682415673380) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5570207763) (lf 13087522846) (lf 1153040265150922822) (lf 5570207763)) (node (lf 134702859460757) (lf 7084324435803647606824) (lf 134702859460757) (lf 134702859460757)) (node (lf 1558312547588390986) (lf 109964048269376) (lf 1558312547588390986) (lf 1558312547588390986)) (node (lf 65428660084791) (lf 1098987171132375110) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1288063580368977934) (lf 819754099167117364) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 499765) (lf 9298113868637915480104) (lf 499765) (lf 499765)) (node (lf 1876131) (lf 9372026971011221946454) (lf 1876131) (lf 1876131)) (node (lf 1157564759124345056) (lf 140746615554056) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 127005875298439) (lf 13690830915) (lf 127005875298439) (lf 127005875298439)) (node (lf 1646665) (lf 123156845821996) (lf 1646665) (lf 1646665)) (node (lf 128108474212521) (lf 738675560569667598) (lf 128108474212521) (lf 128108474212521)) (node (lf 3506479) (lf 972858889278455828) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 10066722838) (lf 1335429)) (node (lf 2751766537) (lf 1080987068958376032) (lf 2751766537) (lf 2751766537)) (node (lf 127556839325832) (lf 8264961095818015064110) (lf 127556839325832) (lf 127556839325832)) (node (lf 68726792478765) (lf 891797948303196180) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 2885787659) (lf 3195253) (lf 127550328700976) (lf 2885787659)) (node (lf 131403384938639) (lf 7379517371482252951582) (lf 131403384938639) (lf 131403384938639)) (node (lf 48934106488855) (lf 9371900851529957670964) (lf 48934106488855) (lf 48934106488855)) (node (lf 1657386792662138928) (lf 1071947981182058534) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 954862087049461892) (lf 1134999476013858856) (lf 9003056061838852423768) (lf 954862087049461892)) (node (lf 135802505322663) (lf 6715425583125804515368) (lf 135802505322663) (lf 135802505322663)) (node (lf 16980353237) (lf 9298167925027583557696) (lf 16980353237) (lf 16980353237)) (node (lf 1040507) (lf 1130531064315183192) (lf 1040507) (lf 1040507))) (node (node (lf 417827) (lf 900827140072210486) (lf 417827) (lf 417827)) (node (lf 12953575607) (lf 8264925065921484406828) (lf 12953575607) (lf 12953575607)) (node (lf 7852564549) (lf 1130493675550572552) (lf 7852564549) (lf 7852564549)) (node (lf 3358983) (lf 90169349013516) (lf 3358983) (lf 3358983)))) (node (node (node (lf 1409392645) (lf 3408207) (lf 8707836062781040951318) (lf 1409392645)) (node (lf 127554691563656) (lf 1144052856904466556) (lf 127554691563656) (lf 127554691563656)) (node (lf 1495254455082893324) (lf 112161863598126) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 139104396091621) (lf 137998776172566) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 112711552835723) (lf 3473789) (lf 1098997064119550000) (lf 112711552835723)) (node (lf 62126769446957) (lf 109961766567966) (lf 62126769446957) (lf 62126769446957)) (node (lf 118211661586583) (lf 7527136373262611120182) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443662547) (lf 138004279394352) (lf 16443662547) (lf 16443662547))) (node (node (lf 118209782210711) (lf 11543085091) (lf 118209782210711) (lf 118209782210711)) (node (lf 434217) (lf 100066832859176) (lf 434217) (lf 434217)) (node (lf 17114587351) (lf 8265096220299510841420) (lf 17114587351) (lf 17114587351)) (node (lf 139104664527037) (lf 1130538762373087342) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 125906229469349) (lf 12885426211) (lf 125906229469349) (lf 125906229469349)) (node (lf 140750441922748) (lf 100067101294636) (lf 140750441922748) (lf 140750441922748)) (node (lf 7449927719) (lf 1130534357481406472) (lf 7449927719) (lf 7449927719)) (node (lf 3375389) (lf 675618012652552206) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617319431) (lf 3440987) (lf 108862657576996) (lf 2617319431)) (node (lf 33538393350157) (lf 6715389548831227346974) (lf 33538393350157) (lf 33538393350157)) (node (lf 7718232147) (lf 9372080992216517935150) (lf 7718232147) (lf 7718232147)) (node (lf 1957999) (lf 137999715532836) (lf 1957999) (lf 1957999))) (node (node (lf 11745222791) (lf 878307491057238046) (lf 2097220) (lf 11745222791)) (node (lf 1482805) (lf 8855446048566051340318) (lf 1482805) (lf 1482805)) (node (lf 5973385289) (lf 8855401025763917086774) (lf 5973385289) (lf 5973385289)) (node (lf 139104664461493) (lf 138005084799044) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 729109) (lf 954858784151855150) (lf 729109) (lf 729109)) (node (lf 2056383) (lf 109962437656616) (lf 2056383) (lf 2056383)) (node (lf 1153045214564942040) (lf 117661971955796) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 9445881521099733975230) (lf 8707601867903835865096) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 88859811084653856798556166) (lf 13422362659) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5839069255) (lf 112161729380396) (lf 5839069255) (lf 5839069255)) (node (lf 62129453998121) (lf 891797947766325260) (lf 62129453998121) (lf 62129453998121)) (node (lf 3309861) (lf 130851414065166) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208417415) (lf 3342691) (lf 11140628518) (lf 11208417415)) (node (lf 1062952877763625100) (lf 8855220868584682405918) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12544182333624451366932) (lf 9371810779537410097204) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 140203907735727) (lf 1130537657895387172) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14161191059) (lf 1144021518340046878) (lf 134154915053656) (lf 14161191059)) (node (lf 1098981675319574676) (lf 7895981175048344272936) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 2056413) (lf 112163071557696) (lf 2056413) (lf 2056413)) (node (lf 13798700558169410289718) (lf 140750777180230) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10551960982613777367054) (lf 918833285130780707) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1024061) (lf 117659019165736) (lf 1024061) (lf 1024061)) (node (lf 1892515) (lf 9298240000213807661152) (lf 1892515) (lf 1892515)) (node (lf 1157564758318907584) (lf 1044909887320522760) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 8486322021408760414342) (lf 1144026468625399884) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57730333745223) (lf 9372026947921477763116) (lf 57730333745223) (lf 57730333745223)) (node (lf 8855486620552901755048) (lf 137998239301646) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3309873) (lf 118757188632596) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1335431) (lf 3211591) (lf 1071939182068629526) (lf 1335431)) (node (lf 7046832169) (lf 16107044931) (lf 7046832169) (lf 7046832169)) (node (lf 1663051) (lf 9371765740242601426990) (lf 1663051) (lf 1663051)) (node (lf 62129722466349) (lf 972862741596012564) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13624254603) (lf 3162487) (lf 1044943972181000240) (lf 13624254603)) (node (lf 1071952929991475342) (lf 8264961087021922041886) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 65426780905495) (lf 9298122882434240004148) (lf 65426780905495) (lf 65426780905495)) (node (lf 141303419363561) (lf 1130538757541249062) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3691175955) (lf 878300894926897196) (lf 3691175955) (lf 3691175955)) (node (lf 1107989974220161190) (lf 7822230227550390878248) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 794719) (lf 138551351017536) (lf 794719) (lf 794719)) (node (lf 2089211) (lf 1130537661385048152) (lf 2089211) (lf 2089211))) (node (node (lf 1466531) (lf 12215148598) (lf 1466531) (lf 1466531)) (node (lf 12819292335) (lf 6715425585324827770924) (lf 12819292335) (lf 12819292335)) (node (lf 16443580645) (lf 137997836484616) (lf 16443580645) (lf 16443580645)) (node (lf 3227913) (lf 972854491231944716) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630683653) (lf 3277139) (lf 747687701318516772) (lf 4630683653)) (node (lf 11745468587) (lf 6715371534432717832222) (lf 11745468587) (lf 11745468587)) (node (lf 129756131049612) (lf 9371900848231422787630) (lf 129756131049612) (lf 129756131049612)) (node (lf 139104396091565) (lf 16845553686) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 112711552835717) (lf 3383707) (lf 140753863868464) (lf 112711552835717)) (node (lf 11216124826914795126824) (lf 8265060166213724373022) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 9076798002144061571270) (lf 105565330604086) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16309182643) (lf 138005219033136) (lf 16309182643) (lf 16309182643))) (node (node (lf 963870386419851410) (lf 1135001675037114412) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1007677) (lf 7527136365566029725736) (lf 1007677) (lf 1007677)) (node (lf 1843297) (lf 117661435084876) (lf 1843297) (lf 1843297)) (node (lf 9445872513899808129212) (lf 5534689829625983565832) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 125905692565637) (lf 1135012670153392192) (lf 125905692565637) (lf 125905692565637)) (node (lf 614467) (lf 7822284272944942678060) (lf 614467) (lf 614467)) (node (lf 16040927463) (lf 1130538755527983112) (lf 16040927463) (lf 16040927463)) (node (lf 3490077) (lf 90169483231246) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764852231) (lf 3318163) (lf 130852890460196) (lf 4764852231)) (node (lf 90673421238059478307651596) (lf 7895981169550786134046) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14295916691) (lf 8264961099116549947444) (lf 14295916691) (lf 14295916691)) (node (lf 7584210991) (lf 1130512369127571492) (lf 7584210991) (lf 7584210991))) (node (node (lf 783713206178758790) (lf 918821190502998046) (lf 118760544075846) (lf 783713206178758790)) (node (lf 3557072917) (lf 131951999451166) (lf 3557072917) (lf 3557072917)) (node (lf 123709622509769) (lf 123157516910646) (lf 123709622509769) (lf 123709622509769)) (node (lf 1135041812513980596) (lf 13288824902) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1269907) (lf 1080971124630487086) (lf 1269907) (lf 1269907)) (node (lf 1400987) (lf 8265060171711282511912) (lf 1400987) (lf 1400987)) (node (lf 827427) (lf 9371954912317672259668) (lf 827427) (lf 827427)) (node (lf 141304359002337) (lf 8560036922513145774088) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 96218610196615) (lf 1135017070347386952) (lf 96218610196615) (lf 96218610196615)) (node (lf 127008023060679) (lf 116559775957036) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282128667113555558440) (lf 1044920335097200652) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3227943) (lf 1153040261392826382) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1122313) (lf 3309929) (lf 129753513033766) (lf 1122313)) (node (lf 61026184060971) (lf 6715425577628246376478) (lf 61026184060971) (lf 61026184060971)) (node (lf 134705007239381) (lf 9298059832039456702516) (lf 134705007239381) (lf 134705007239381)) (node (lf 9372026984762366017710) (lf 137999849750566) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1220629) (lf 783718705078321192) (lf 130857453863016) (lf 1220629)) (node (lf 1499191) (lf 9297933724652820332584) (lf 1499191) (lf 1499191)) (node (lf 2056415) (lf 8265096213702441074752) (lf 2056415) (lf 2056415)) (node (lf 140204310323415) (lf 15570526312) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 12819095695) (lf 963869282075697204) (lf 12819095695) (lf 12819095695)) (node (lf 12685058221) (lf 9298167911833444024360) (lf 12685058221) (lf 12685058221)) (node (lf 1990851) (lf 9372081019704308629600) (lf 1990851) (lf 1990851)) (node (lf 3195139) (lf 127552476479496) (lf 3195139) (lf 3195139))) (node (node (lf 2751782949) (lf 14228414548) (lf 2751782949) (lf 2751782949)) (node (lf 48933166948361) (lf 7084360467899201519662) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925227) (lf 16845488142) (lf 1925227) (lf 1925227)) (node (lf 3326259) (lf 134150351650836) (lf 3326259) (lf 3326259)))))) (node (node (node (node (node (lf 548871) (lf 3375425) (lf 90170020102166) (lf 548871)) (node (lf 57727649128487) (lf 1144030866671910996) (lf 57727649128487) (lf 57727649128487)) (node (lf 12101532535098123517960) (lf 8855247898978539700270) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16040943819) (lf 1130538755930636302) (lf 16040943819) (lf 16040943819))) (node (node (lf 11342520453) (lf 3342701) (lf 9002983976757023670310) (lf 11342520453)) (node (lf 91277957943850287122169894) (lf 7896017198347805163550) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 990910679573217428) (lf 112162266251316) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1974385) (lf 11141341222) (lf 1974385) (lf 1974385))) (node (node (lf 5704687637) (lf 954870334661230632) (lf 135255768875116) (lf 5704687637)) (node (lf 7986405399) (lf 7379481348182792060968) (lf 7986405399) (lf 7986405399)) (node (lf 2056395) (lf 8265105220901695832128) (lf 2056395) (lf 2056395)) (node (lf 1144050111280365750) (lf 16846274670) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1843359) (lf 13087703092) (lf 1843359) (lf 1843359)) (node (lf 4362592287) (lf 139649252048936) (lf 4362592287) (lf 4362592287)) (node (lf 7315726437) (lf 90170356359204) (lf 7315726437) (lf 7315726437)) (node (lf 3326211) (lf 17180983304) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335443) (lf 3424585) (lf 1153030366324899862) (lf 1335443)) (node (lf 128104447402121) (lf 16912769148) (lf 128104447402121) (lf 128104447402121)) (node (lf 1053954476615417994) (lf 105564793733166) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 110016382146554406048989228) (lf 1130537656821645332) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1155085) (lf 3449251) (lf 15972810800) (lf 1155085)) (node (lf 35737416622125) (lf 7822284265248361283614) (lf 35737416622125) (lf 35737416622125)) (node (lf 135804250415315) (lf 9371954894725486215220) (lf 135804250415315) (lf 135804250415315)) (node (lf 140753663541480) (lf 108862053597232) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 47832447049751) (lf 918841537910636588) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362526773) (lf 9297969753449839362088) (lf 4362526773) (lf 4362526773)) (node (lf 6376054815) (lf 116561655005256) (lf 6376054815) (lf 6376054815)) (node (lf 1711436586065756220) (lf 1071984265065775208) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 88255274378863047984037892) (lf 1144021519950659638) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325151) (lf 98967589650476) (lf 17114325151) (lf 17114325151)) (node (lf 1892455) (lf 10402988040) (lf 1892455) (lf 1892455)) (node (lf 3244301) (lf 127552744914956) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000375941) (lf 3539285) (lf 8781397866791225835556) (lf 10000375941)) (node (lf 15771984011) (lf 8264898036627138740254) (lf 15771984011) (lf 15771984011)) (node (lf 7449698319) (lf 123156980039726) (lf 7449698319) (lf 7449698319)) (node (lf 139104127393965) (lf 1130534358420930582) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 2080497671) (lf 774706001822973982) (lf 140750776483908) (lf 2080497671)) (node (lf 12282405043) (lf 9298113863140357341214) (lf 12282405043) (lf 12282405043)) (node (lf 9076798001593970114710) (lf 112162400469046) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329169461) (lf 138003205521476) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 188437) (lf 878300895061114926) (lf 188437) (lf 188437)) (node (lf 1548467) (lf 9298023796645367906344) (lf 1548467) (lf 1548467)) (node (lf 23623114840) (lf 131955086458956) (lf 23623114840) (lf 23623114840)) (node (lf 14093884496544365527102) (lf 1153002877594271752) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8412526037914533249156) (lf 1144021520621748288) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 46734412161093) (lf 9371810775139363586092) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911047) (lf 738675560435449868) (lf 16040911047) (lf 16040911047)) (node (lf 3473695) (lf 972855590743572494) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9597689991) (lf 3490145) (lf 9002983975657512042532) (lf 9597689991)) (node (lf 130303739076749) (lf 9371720695450234617886) (lf 130303739076749) (lf 130303739076749)) (node (lf 1744981) (lf 7527136372163099492404) (lf 1744981) (lf 1744981)) (node (lf 69826438291503) (lf 1130522264732368932) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9530605704) (lf 10603487262) (lf 135253218738246) (lf 9530605704)) (node (lf 134702322573477) (lf 9372080983420424912926) (lf 134702322573477) (lf 134702322573477)) (node (lf 123159866687688) (lf 138550679928886) (lf 123159866687688) (lf 123159866687688)) (node (lf 2023543) (lf 1130533262130511942) (lf 2023543) (lf 2023543))) (node (node (lf 19059408908) (lf 1135014320159031342) (lf 19059408908) (lf 19059408908)) (node (lf 4362575917) (lf 8265096200508301541416) (lf 4362575917) (lf 4362575917)) (node (lf 1925349) (lf 123159664394326) (lf 1925349) (lf 1925349)) (node (lf 141304224686305) (lf 9127198728) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 100617059360903) (lf 963882476215304259) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035937878814244998) (lf 9298122878036193493036) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 128108608430249) (lf 1107970729880502284) (lf 128108608430249) (lf 128108608430249)) (node (lf 3391789) (lf 90169885884436) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 8707610882799672016918) (lf 1106053)) (node (lf 3288670245) (lf 1135024762163740739) (lf 3288670245) (lf 3288670245)) (node (lf 128107668906121) (lf 7084369475098456277038) (lf 128107668906121) (lf 128107668906121)) (node (lf 1941613) (lf 85222083657748) (lf 1941613) (lf 1941613))) (node (node (lf 900812293645844612) (lf 3457393) (lf 108856349327408) (lf 900812293645844612)) (node (lf 131403384971431) (lf 9297969747952281223198) (lf 131403384971431) (lf 131403384971431)) (node (lf 1098999269854716052) (lf 8265096207105371308084) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 62129722695729) (lf 1044926383417786406) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 98966046916740) (lf 1080956280485314600) (lf 17181868148) (lf 98966046916740)) (node (lf 135801968418983) (lf 95668786282536) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101305037) (lf 9371909865326282195008) (lf 15101305037) (lf 15101305037)) (node (lf 9372058511608756486326) (lf 2097307) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 303139) (lf 1144021519816441908) (lf 303139) (lf 303139)) (node (lf 4228243487) (lf 7527055302971760164908) (lf 4228243487) (lf 4228243487)) (node (lf 7852630117) (lf 698139315229851656) (lf 7852630117) (lf 7852630117)) (node (lf 3482023) (lf 78074720927756) (lf 3482023) (lf 3482023)))) (node (node (node (lf 872488965) (lf 3457357) (lf 130851950936086) (lf 872488965)) (node (lf 1044928033423917192) (lf 17046683715) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 59928551661581) (lf 8855337970971087274030) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639757) (lf 85222217875478) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9887797121270128132100) (lf 3391869) (lf 1044953867785797680) (lf 9887797121270128132100)) (node (lf 62126769446959) (lf 9298023791147809767454) (lf 62126769446959) (lf 62126769446959)) (node (lf 135804250415303) (lf 138550545711156) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852679251) (lf 118757658394672) (lf 7852679251) (lf 7852679251))) (node (node (lf 118209782145171) (lf 1008900885470511148) (lf 118209782145171) (lf 118209782145171)) (node (lf 450601) (lf 7527091329569755938856) (lf 450601) (lf 450601)) (node (lf 15101321431) (lf 9372026963314640552008) (lf 15101321431) (lf 15101321431)) (node (lf 141304224653533) (lf 1130538761970434152) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 95119098552453) (lf 1008911880586788928) (lf 95119098552453) (lf 95119098552453)) (node (lf 1441187619047702576) (lf 7896026213243641315372) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7047274535) (lf 1130531058946473992) (lf 7047274535) (lf 7047274535)) (node (lf 3244303) (lf 81373390077966) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1105927) (lf 3539287) (lf 1044925280483147812) (lf 1105927)) (node (lf 59926403964941) (lf 9371702681051725103134) (lf 59926403964941) (lf 59926403964941)) (node (lf 1504262754990112782) (lf 9372026949020989390894) (lf 1504262754990112782) (lf 1504262754990112782)) (node (lf 9298240007368015970476) (lf 747687708499165220) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10671480971) (lf 810737553727979550) (lf 15972810820) (lf 10671480971)) (node (lf 16308953267) (lf 117658348077086) (lf 16308953267) (lf 16308953267)) (node (lf 6510288983) (lf 9298113876334496874550) (lf 6510288983) (lf 6510288983)) (node (lf 139104664576181) (lf 130852286480452) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 729111) (lf 878307492130979886) (lf 729111) (lf 729111)) (node (lf 1564851) (lf 7896107275837910876200) (lf 1564851) (lf 1564851)) (node (lf 15101305049) (lf 139651667968076) (lf 15101305049) (lf 15101305049)) (node (lf 141304358887647) (lf 738665108900970504) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 56628003266567) (lf 963880284506996808) (lf 56628003266567) (lf 56628003266567)) (node (lf 97926681115941660810297348) (lf 109962706092076) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15503777959) (lf 137998104920076) (lf 15503777959) (lf 15503777959)) (node (lf 3195173) (lf 118756785979406) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10134610055) (lf 3195235) (lf 1044926379994775590) (lf 10134610055)) (node (lf 1062944631225090188) (lf 7822203200455068467230) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 64327403610181) (lf 8855301945472603127860) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192090799) (lf 1130533259848810532) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5570224147) (lf 1134993975838007326) (lf 127557845188696) (lf 5570224147)) (node (lf 134702322458773) (lf 7379472340983537303592) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827037) (lf 7822338327135587500096) (lf 1827037) (lf 1827037)) (node (lf 69826975162455) (lf 1130537660177088582) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1288081172555022350) (lf 864790088797028387) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 8389107765) (lf 9371900844932887904296) (lf 8389107765) (lf 8389107765)) (node (lf 1925351) (lf 138552827412566) (lf 1925351) (lf 1925351)) (node (lf 1157564759124345024) (lf 891787497708224520) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 6715398561535624495238) (lf 13691805772) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 48933166964805) (lf 9298167914032467279916) (lf 48933166964805) (lf 48933166964805)) (node (lf 132506789159081) (lf 747682759824424974) (lf 132506789159081) (lf 132506789159081)) (node (lf 3178801) (lf 140747420860436) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 972859988790083606) (lf 1597573)) (node (lf 7046766629) (lf 15033720928) (lf 7046766629) (lf 7046766629)) (node (lf 1044953874296258696) (lf 8855256906177794457646) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 68727060930661) (lf 1130512368053829652) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5033271307) (lf 3228021) (lf 17180426288) (lf 5033271307)) (node (lf 131404458745999) (lf 7527091324072197799966) (lf 131404458745999) (lf 131404458745999)) (node (lf 65426915254295) (lf 8265105214304626065460) (lf 65426915254295) (lf 65426915254295)) (node (lf 1657386792527921200) (lf 1130534359494672422) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 116560313360516) (lf 783720896249823267) (lf 1153055659521900632) (lf 116560313360516)) (node (lf 135802505322647) (lf 7084360464600666636328) (lf 135802505322647) (lf 135802505322647)) (node (lf 16980353229) (lf 131954281152576) (lf 16980353229) (lf 16980353229)) (node (lf 1007731) (lf 1130533263338471512) (lf 1007731) (lf 1007731))) (node (node (lf 1351843) (lf 954863182198366262) (lf 1351843) (lf 1351843)) (node (lf 12953575599) (lf 95669054717996) (lf 12953575599) (lf 12953575599)) (node (lf 7852564517) (lf 747682759421771784) (lf 7852564517) (lf 7852564517)) (node (lf 3383707) (lf 1153011673955860492) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483134469) (lf 3457359) (lf 8781623039076013375510) (lf 2483134469)) (node (lf 1400875) (lf 6346436652957855711262) (lf 1400875) (lf 1400875)) (node (lf 130305886871693) (lf 8265096203806836424750) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057823949) (lf 891797948437413910) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11610988677) (lf 3506557) (lf 1108004263508508720) (lf 11610988677)) (node (lf 62126769446953) (lf 9298059819944828796958) (lf 62126769446953) (lf 62126769446953)) (node (lf 135804116164759) (lf 7896071254737473241142) (lf 135804116164759) (lf 135804116164759)) (node (lf 16443662515) (lf 129752774836272) (lf 16443662515) (lf 16443662515))) (node (node (lf 118209782145159) (lf 11544059948) (lf 118209782145159) (lf 118209782145159)) (node (lf 532521) (lf 9297978760649094119464) (lf 532521) (lf 532521)) (node (lf 14967038111) (lf 116561923440716) (lf 14967038111) (lf 14967038111)) (node (lf 9445872513900345131228) (lf 140753864188020) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 125905424130181) (lf 12886237248) (lf 125905424130181) (lf 125905424130181)) (node (lf 1597507) (lf 9297978762848117375020) (lf 1597507) (lf 1597507)) (node (lf 7986798663) (lf 1098963530357309448) (lf 7986798663) (lf 7986798663)) (node (lf 3391773) (lf 82472901722126) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764803079) (lf 3473755) (lf 118758262374436) (lf 4764803079)) (node (lf 59926672416781) (lf 7084324430306089467934) (lf 59926672416781) (lf 59926672416781)) (node (lf 102158438002440724053245970) (lf 7084369478396991160372) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7584211051) (lf 90170355908644) (lf 7584211051) (lf 7584211051))) (node (node (lf 11745353871) (lf 900809546275553310) (lf 1044953867785797700) (lf 11745353871)) (node (lf 3557187605) (lf 123155906297886) (lf 3557187605) (lf 3557187605)) (node (lf 6510288969) (lf 117659958689846) (lf 6510288969) (lf 6510288969)) (node (lf 139104664330421) (lf 138005219033156) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 729097) (lf 954870335063883822) (lf 729097) (lf 729097)) (node (lf 1466539) (lf 9298059825442386935848) (lf 1466539) (lf 1466539)) (node (lf 843877) (lf 9298122900026426048596) (lf 843877) (lf 843877)) (node (lf 9445881521099197104318) (lf 1153011673687425032) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 88859811120682653817520134) (lf 13423108168) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5839052807) (lf 9371864818334892130348) (lf 5839052807) (lf 5839052807)) (node (lf 13282160193960349040712) (lf 10403020812) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3326245) (lf 17181032462) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355901063) (lf 3178857) (lf 108862791794726) (lf 13355901063)) (node (lf 1433647) (lf 95668115193886) (lf 1433647) (lf 1433647)) (node (lf 12544308436063486623764) (lf 7822320306140008218676) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 140203773485231) (lf 1130538757407031332) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12013723795) (lf 774711497837576227) (lf 135254426697816) (lf 12013723795)) (node (lf 1098977826827436180) (lf 8264916056523206393896) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1810587) (lf 9298077853035035983936) (lf 1810587) (lf 1810587)) (node (lf 140204310421719) (lf 14496784472) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10671546511) (lf 918841538447507508) (lf 10671546511) (lf 10671546511)) (node (lf 12953559221) (lf 9298122875837170237480) (lf 12953559221) (lf 12953559221)) (node (lf 1990891) (lf 9372026976508780085344) (lf 1990891) (lf 1990891)) (node (lf 1157563658807279808) (lf 108860778528776) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 8486322024707295297670) (lf 963886874261880899) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964745) (lf 138550008840236) (lf 48933166964745) (lf 48933166964745)) (node (lf 1049465172316979368) (lf 891797947900542990) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3326257) (lf 127553281785876) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1597575) (lf 3227975) (lf 1107967979624464406) (lf 1597575)) (node (lf 57727649128457) (lf 16107724912) (lf 57727649128457) (lf 57727649128457)) (node (lf 630859) (lf 7822284274044454305838) (lf 630859) (lf 630859)) (node (lf 68726792429645) (lf 1130522263658627092) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 11476787339) (lf 3252619) (lf 1107994367903711280) (lf 11476787339)) (node (lf 1071961176664260750) (lf 8855256897381701435422) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 103366625961301253300994070) (lf 9371909858729212428340) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 141303419347177) (lf 140748629696550) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3691241495) (lf 864785697394393132) (lf 3691241495) (lf 3691241495)) (node (lf 1107989974220161174) (lf 7896017203845363302440) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8523620447) (lf 139650862661696) (lf 8523620447) (lf 8523620447)) (node (lf 2056435) (lf 1130538760896692312) (lf 2056435) (lf 2056435))) (node (node (lf 1351717) (lf 12214362166) (lf 1351717) (lf 1351717)) (node (lf 12819292319) (lf 7084360466799689891884) (lf 12819292319) (lf 12819292319)) (node (lf 15638241445) (lf 85221278515208) (lf 15638241445) (lf 15638241445)) (node (lf 3293449) (lf 140746883989516) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630814725) (lf 3293523) (lf 91270471270436) (lf 4630814725)) (node (lf 11611234443) (lf 7084306415907579953182) (lf 11611234443) (lf 11611234443)) (node (lf 1062970472097464460) (lf 8855401021365870575662) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507057627309) (lf 1130522263792844822) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 918828891447050372) (lf 3408255) (lf 140753998102576) (lf 918828891447050372)) (node (lf 11216124835161333678124) (lf 8855355976573503766558) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 8191327264458147414166) (lf 9298023804341949300790) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9224480056519836713138) (lf 108862053597252) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 963870385950048390) (lf 1135014320024813612) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516139) (lf 7896071247040891846696) (lf 516139) (lf 516139)) (node (lf 193520556818520) (lf 8855446073854818779212) (lf 193520556818520) (lf 193520556818520)) (node (lf 9335178535360133824700) (lf 666607514862911496) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 125906229436549) (lf 1135012667535679552) (lf 125906229436549) (lf 125906229436549)) (node (lf 680003) (lf 7896071249239915102252) (lf 680003) (lf 680003)) (node (lf 16577798375) (lf 140747891343368) (lf 16577798375) (lf 16577798375)) (node (lf 3522845) (lf 91268994875406) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617434119) (lf 3375457) (lf 134151425392676) (lf 2617434119)) (node (lf 90673421238057828838834188) (lf 8264916051025648255006) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16309215443) (lf 8855256909476329340980) (lf 16309215443) (lf 16309215443)) (node (lf 8523735147) (lf 11007123492) (lf 8523735147) (lf 8523735147))) (node (node (lf 9597722761) (lf 918841536971112478) (lf 127556637229126) (lf 9597722761)) (node (lf 7852171301) (lf 9298239963929923944478) (lf 7852171301) (lf 7852171301)) (node (lf 123709622493385) (lf 9298167919530025418806) (lf 123709622493385) (lf 123709622493385)) (node (lf 1135041812513849524) (lf 16845946950) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1269899) (lf 11678277678) (lf 1269899) (lf 1269899)) (node (lf 2056363) (lf 112161460944936) (lf 2056363) (lf 2056363)) (node (lf 843843) (lf 131955623329876) (lf 843843) (lf 843843)) (node (lf 141304359002305) (lf 8707610875103090622472) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 127005338443943) (lf 1144024267454660680) (lf 127005338443943) (lf 127005338443943)) (node (lf 118210990497927) (lf 9298113870836938735660) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282160193960348811304) (lf 1062934733606715404) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3260711) (lf 1153052356020912142) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4899282953) (lf 3342697) (lf 130853024677926) (lf 4899282953)) (node (lf 26941189316623) (lf 7084360459103108497438) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510599237781) (lf 9371846808334429126708) (lf 121510599237781) (lf 121510599237781)) (node (lf 1080995317913796782) (lf 91269867536422) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 172051) (lf 900812289282998307) (lf 135255500439656) (lf 172051)) (node (lf 7986405427) (lf 9371720700947792756776) (lf 7986405427) (lf 7986405427)) (node (lf 1826971) (lf 8855392024062220468288) (lf 1826971) (lf 1826971)) (node (lf 140204310323383) (lf 16846225512) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 14966579343) (lf 1008905279020367907) (lf 14966579343) (lf 14966579343)) (node (lf 16980091061) (lf 9371954888128416448552) (lf 16980091061) (lf 16980091061)) (node (lf 1990819) (lf 138554572243056) (lf 1990819) (lf 1990819)) (node (lf 3219847) (lf 129751499767816) (lf 3219847) (lf 3219847))) (node (node (lf 22542605918217) (lf 14227767363) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259970569) (lf 7527082325669036064814) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976939) (lf 972862741193359374) (lf 7449976939) (lf 7449976939)) (node (lf 3359035) (lf 135249863294996) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p40712 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e7c94c885d20961f840ea8281254f4174952c69d20c54a8e13f81d4a543076c340523587761c2c91a849120ba16cc1ed529f877606442dd81d707b60bf4248870aa53316ec0c883bb0f361e843cf88ab100a217443788230fc20f6c0ea849104ee4a64385529d81024a6e0199052a53315dc355867f0ac617fc82e5297808e47e294ac3bb0b6e124c1ed52938aa6139a937d26f0fc54a4694384e2a51f01dc946c14b200d4a2e42e87e0a51313ec21c52878aa6418a942c5c50e1e15dc342528385020752940c64b24ff15dc36d527d87720b0415c868b0496416c831872b0c96193c2bb84290db6119c1e5527b8772165423783cea4f3055c82b52778e96418a262c7070cee160a261c4c309f2131293ac079235149ce22c84c0a4e311c41e7525b8616496a937c80510fe1762936c5b7093a0f6a935c85d0f3d49a6034808e8647172c03683e886430c841a78322a4cf16742fb52658db60b2c329525b8322496a931c19104fe07543eec0cd0fba1ebe44f87aea4c312c41f4525f8026003c09c525d801e04ea92dc5af00be075a1f1c3c107c50bee03983e685ef0bec1a382f6800f01e40035259895e0f8a0a0c4f509de0e843aa413d8282006c09e433186621b9292bc19700920702372c33718e11b7e078810e8ca71b942b486de8c9f194c2b3864ea4ab143c2215253916a1fa644887e8a4a316b42ee524f8d661b72926c39d0635492e078813aa493118c2855247900a21fa922c2e9021d490e2d685af20ed069e0c7803704b2069a920c0f1022948fe30086508e1b1c7438d87708e131c242b8870ca47b42948538689214522be1a188af115948ee0cc92398b9a07da91bc397233548d62e2874b0e0d48ce3838705063212fa918c45b0d7d48be4558894a45b066c11f802aa4570c140eb5229803a160a913c3bb00c60f6a44cc889113148961638362a44706642e48582a4431a0c3cc44a981f212a423247cf81021f3c90fc8ab0f3521ee43d87f3913e1fca90ec5db03aa486e3418876a43322a43f75217847a0a6290ac2dd1c4d21164538844a2671c4c89952138b061c7c35c850aa42316f42f948af917a1ffa3c5c8af0f1621842a1520f87720f327c8c037007e3e42906c8a91035482e27b8509087548261828b2ca40f063c0d347258e261c92902c2990cfd480e2de85f0a3ff1c7c8ff5201a3121f428ffc6b50a1547f62c583fb0bb947ee36b873aa3f303c408851f78a720e9c3ab51e7a3ce150a8fac513087547ce38e85350e021d528f8c38b023e05c28f7c38f019605ca8e3c385238d47b636986cd0b0547ae1b986230e5147a62a291e7875e219c434880aa3cb0e6c3ab51e3894247863c687c48e7b145c39e41178e361cec39e86b30b42160a089c1130026045a3bfc00d0efe1df28edc07723b5477e2a2874723bb22ec42f47b3914e1eca8edc3c10976172c1f551d9874a1d628ebc59f044a17d28eac68d0b52177a8e9c3a10ea5474624084e2a39f12bc1f451cd8b3a17ca8e5c2cf06c54726163831ca38f0dac1d751c5804204ea8e1c0f1027d1d6638e87589c0b1164285489b847a09aa3c2c7851135380e7028e030a1547068de8878a37f217440b51bd91561f3a8ddc6b30e1546e62e091b4a2e703c43ebc04b05de04523c4c7890fad02960af80a48f8345cc3e051b787820f928dac3c107cd46c60cc91b0a3530f048d451b3835e00aa8d8c1f50b86173c20b519da33a1f028d7c655053d44e622687c78f1e1f1a3cbc7970f8120de89c8836a35b180433d51ab8e3a07dc2e485cd0eb146a62e783e6a34f17340fa51a5833207da8d1c0f7027146860788138a33f114424348339066467645e885ea33708f414f51998a26121a8cbc51d089a1e5c419519587820faa8c9d1750a8946461e085cf07d5463e0cc85cf03ed463611e863d04e1462e22c848ca313227c3d351878ebe35328c2c8bd1065220e44f8882a3071acc36d51818a1e10ea8bfc51106fe45f638d873ca2f722ac40940078b9e07d2000c0070002164431383cd1106227c40a4849917a21228bcc7b710c11e3e3c788368fcf22c43f347978f2e45de42f8544a2eb44c44305173917a22b23c6c78d109945c640b885d0fa945be28b8440a2db0de48a747538e3a1d4a8b5c0070002162c1e685dd22d3204c4558878a2cf180432551658b8a457c38351638b8a19ea8b0c23d053517ee2df85f08bf317e42b285faa2bf15c42bb867aa2bb15942b3867aa2b71e4445b5159814e183c8a74a9587262a528abc10d091d223e3c7888ea27f0dc489f5155917622b28a9c7150a5219643a15151833606741b1514f847a09c2891c7150cb2448a8a6c4230a15452e1a4829aa2931c6c1c086470e7d1c9e3898726a28f20243dbc8b10f6d45160d6837d04d5450e1e183c50a15450607e86c1091144fe30d8728a27b0b1c89dc23d06fa0d8a436d131101120363e6868391521f62340c6810ade1a0a3c9c79310191dee3bd886d0ac544e644888c08fd722f43f5513781e200aa89ac459091144ce3498729111a44c645888aea25f201c896c8bd0f8144ae46187c990d21f2245dc8bd117544a60538270a24f0df413651258ac621dc454886ca2470e2429487470f7b0ebc45d88bd100d1e463c887bca24314742a2511f86d2059234ac2af0cba1a5288ec4210871446e306835d0a15) (q (ReplayFast.packedGroup 6 0x89c934804300823f9c17b8f95061e0b842178c910cc6321a0fad00720b202541f6814b1ea2089c0fa808ea57b41642e1809507da17dc1138f51253b0fcc82952798aa613a23ffc8bd0ffe0d0a331c5130885025682c809524f201cc7de806d1ea201dc8038079207e013c00f8663209610242e08205253a1e7c42e87e1253e16e492c9060a4f3025493c9058a55f00e4951c0e51f294a7e0c8820525454a6e3598704861f16741879052a4f349e403490070efa01ac034840f010640fc8038303253d228e24a88a2a4f33d4482a9279009e003c9468075207e05447f3820925360eec040879b1156204c33591f8a457166c30086990c9919ae915866aa39f15dc33f48a3877608242dd92af10df0c0c44541f58086051c7f34095812a3d4482c81f5103f0f042e0840d07cd001e0cc8006891f0eb435686f510de1f8a245c48b09e2123a40ec063239d1e9e0aa8fe68efb053c82b455986f209aa0fac0951ea2416482a881f0f4e103c82b9053029e401c0728f9501c6412c7de877d00ba00e41dd81990b8607d417e831920c216dc2499295103a2084455885d1026228c93d86f520be1564224859d079a41742f9842f0d32416a3d3c08f008601047f38f95028e401c071904b1f7a1e9c3bed03f04061df23d3c5c30f4e16142fb481f844e40fc40f904aa55f15741ed481f83f2207c80380e5255e3e5218ac88b075a0bf418a9060903f16ec03183bb0606222c3f180e501c620147ca8fbd1046024c931812107b51ebe3d7881ea573159c33f52b78b7e17ca95ac50109f612f2957d2990efb16ec0318191077609fc04981d524c61f6c3f18169115620143be882307b61244925813b1fce03a401a800ca53f40fc071904b1f7a080c13f8b2d160e49341ce889f86ae0a623d3d0530072170c1dd85f70b36416c21783cd102a227c3d3904b04ae02bc049929981c63ef2160c1d50582486690c87d8a5170d2414c527d860e1bd2930c30303ad48ae240922aa39f4a542ae83ac8de71ab437943ad83220eb2831c3cd085e416a44ac5ff0c4d223620985f88feb17041e0840924c11cd622e850a8d6f15cc2ba802a8bfb0eec185926d111615769458820862b12cc09f430f88e6417a0a1c3c10b7e10248e74095a0b202542fe929902850a4e35b836283ef0c3c18a8362828715742ab905500ae050c2e185bd207e417494d80810f3e21743f092af03a9050e82a889524f2015c446929b0102050c81f929f2095050e44685852572414c825906100ae156c94d80810f422014411926d200e06642ab83db09221e7c42e87f50f3622ac409888d0b0a398c72f859520be4adc0fb82772562418c93e82b920ba092c300867b05260a3c32587350e560d8c3aa80f70a72050a831d0630e564ad295bd06100ae156c94d80810f422014411926d200e155c1ed8491111a076c958830120ba11247de81511fce05dc92552b58756154c3bb4895912a415294fc55d0aae1e7c42e87e103aa09dc140905d246b1a64180489580ae156c2ab929b01021e843cf880510ba208c3f083db0922225481f929f0d6648aa44ac8952457417c2ca9052912b1acc95a870a911b416c2c89052812b17f404a486f900a229240bc8ab10de158a3f2c19903e91e163c288168e67224c376c8a91139198e0a690568caf008405f45fd8436412a04ad05925320252262c19100aa0eb62dc922a849b0ee401983ce812b17f482c8095049a40fa180c6010cfd0bfe34c85bd0cfd093682a929b0499095624882fd027d09362dd819100ae0eec040879b0f421e7c455880510ba21bc41187e11116075418282770cc508ee34c91ac812b49e482c85c3033217f482a80570776166c3078e61253602043cd87a10f3e22ac402885d10261f9444a88230fea1bb417e81f704ee412c9589053079e0f342338429098a41842db82ff06020f6c20f8523093213b4429885910a222c443488bd111a200c4158435049a0ae415e83ad0d220d0c32b8193012a08ea126c255049a0d0a262c27705fa398c72f84c520be1ccc91a90628e6715dc355864d0c92092c39182b9064e1b22262c6b3098a1c2c36d83c5078612b4399850a8ddb415402b929b01021e8440288230f3622ac40983bb0dda4a6c2e181990b36398c95a81f71342414c1e78467098a417c2398fe702964adc80344c58d664acc3858707098a12b41d287568cc741842df929f0aee1aac2b1866320ba4aee34c867ea5734ac42f9527fa4fe192295bc4b323854ad618c928ca5671acc39586daa5631a7c83145fda0b24a642fe52af8502412a956c74b0d014aae3db87c2a55309141b1521fa43e204a94cd279252317041e0840907cd17f682d905920aa17f493c488b832216ec0eb45fd80ae4a6c04087a1100a208c1dd85fd0ddb41842db83db0922015c94d80810f3622ac40983bb252219ae23383cf20a517f602b929b01021e84402888b0bfa40fc94685c303320c6425981f70e1209dc3a0904b20c61d2c82e85ff0d1616cc33545fd80ae4a6c040879f10ba1f843d0880510460eec0c885bb2532418493681d7200e0bf483085bb03220eec731879b0f421e7c455880510ba21bc41187e107b6075c0ea84910dda09dc09e85630bfa17fc82e85bd0cfe1a1434e83a70a721d5294cc5bb0322015c94e879f2532217417e87e103ad4a662df85bb0322) (ReplayFast.packedGroup 6 0x65c0e241ef833207ba306c7210c191cee38d873a8e731c6c39c47378e361cda1f4c3c107d10b4e0ce82d288cb0f1423241c1832e07020c1c15b03051cfe38d873e90270dd439347e380ea469a04ac5cb012912e61d091f289071c748fb43eb80f2463a1f3c517229104a61ab83510639002600490550252017443f43e5852a1a0213ac45909790026004904b043a2c0413a806907ca44f400491db20c216ac2e783c107d61244829858b07da177443c8877115622a4409889d07ce1bd417e808d000d0f9e13a83e50b9e0f04580806907d612e425a91db20c244f4205905702aa3f9c0788199008600ac00490530b160ee41f68e5f1cc61aac356905f07ce142c212809d0b063e542d0803920c50f9e24191f887cb0f9481f80091602414c2c583ed0b5e09d48ed90612586016c94c43e5a07e0f04580827500d200241f283e70962171c82b905d258e1f8c43fd28f1f79206e067802a8fc700242d7819100b60a140ea87e3100a21fc40d44a187f612820ebc5af0322486c0eb466b85d20d8a13acb01200e416c035827501c63ef402c91a9025109d6803814f20ae2c041f6840b0cd6018482a426f84de0d2413a45d78d12175a82dd007207e017c82d83ed160240fc02f812900da00242e981471fce08b40fa505b8cd6416c82b513d8b9e2c04730c06d2369213601e92708cd72c040948009258a0c8c83085ab1cc24174335903f2096081c4264e6188161e9e036877d8b8e46d2335c40b00da46a2191c40b078212bc19143cf8c02192212ac31702f204e2094c12920ae1e9c58083cf0012412c103866b200e01a482a85ad0252415c1fa80f104aa22a443b881a8cd704a43be43cd873a44f2094c00920aa19ac00483cf04164b1426490550b5a398409492c324a23f9c0a383cd20a50f3e1e7800920aa19ae1f89052879f40fc1e78fe720aa19ac82b814f200e03c494a882110ba21f482580090b5a087440dd1fd20a519ae8258fe7258a002482a85ad07760874928887910ee22ac454881310360f6c24892871602138c33592af20a54b2607892c8a5970b5408a43cfa096055482b92c500120874943800920aa16b41dd925110f221dc45588a91026206c1ed849109c6119c829803d079d498640287e2a0b3087482c47d98416498212ac19107761f6440d81d704aa0f6a94acb0100d600241fa85ad07760f6c94a849120c24b2618c813ea58f081c8254129a58a2c0400485ad0416177443b88a90fb24984803806901e204a2962c0090b16414a947c0e3160148762e2928e909b0644140868d2439128601e91fd22d249c21e6c03d077621e443b88ab1152204c40d83cd079e0f6c2358523083e13b442684a0a587082c1d6921ba43617728d3c1990632469a92cc5cb24b1210e4588842a4e30ee42c592709ea30eec7a852c1a3fe142c07c846496032c0482552bf83220a140ea52b387720f3a952c19103ad49860c885af24c14a3e3a58704a47301d40cc831924714a362d092b29ea312541ed4b019ea2055c580528383224a0a580d2a520ae3d4494692a507824a3c7a88009043e052c0a890071fce01dc078924b027e0e7c0bb8fbd00a20fac7de80090b4e172c2e785c7063a40fc82e82a1058e09fc3468b0106660b02426c84d114e215294fc5af253d4a36258928ca57b01cc8ca52b18b1616a434685daa54f162492852a5a0aa00247a883f9251e087c2e9841516a94a8e300929d8e9619ea947c0090ba608d293bc87d0f3f21743cf8080a32301e48c852478f42491c2ed51dfa48e1e8282cc68f0bb522963f18563100a21d23fac0770fe9198e23d850a812b0f0403b84bb07d1002600490590b8202541f683c10cc601b41f346639ea200249478662891f082402a85b9091d198e004809507da46e482c43158a3e477a004d0550012198c7a880671f7a416418a88a4a0b7053c80348a5a09600243318f5100d640fc0349007060641542dd80671f7a013c82c820310de1f8c40288a520b649dc830844920ba4a742ce85eb22ba417c3a086f2a53b02541f69059254a17c282dc09507da416482d85f8a4ef002482a86631ea2019c7de9059253a17ac224905d24ee457294ec0090cc63d4482a80671f7a02541f690590be2416e22492a6910322ac44046638cc6415244ac227011d1eae45487aa8f63095c2c8842f11290c3e90c82bc858306441604009801241520fac043011d00260fa903f0b76018c0c883bb20b2412c10186631ea200243d8856b0ada15942b3859b20a6416c94e8fbd04fe07543ed87d9115622a440987ef25624a8c1878fe701e2010c015809124c605a422491a120ba457433f83a104860a62187d0530b0a0c3c01e83d0a54710bc95147df82ee04ea3d8c1f50cc63d4481f904b040616ec0318191012a0fb482c929d1f7a09fc0ea87d911521fbc95e43158b7a112482e412980c60c52004c1f50cc63d4481f904b040616ec031809520b2401c181886f0fb61f7c45588890f4a1ec495f859b20a6416c0718fbd2582498c00483d502514b060728f95018a00e412b842f015d4afe0fa903f00c6412c101900710de1f6445487ef0cc63d4404a83ed20b2038c7de827f257b1124958920320b94ac6343905925620af482d825725454a7633180e31ea1198e94e809483eb02541f6905903ea4af42ce859b20a6417c82d83f31ea2))) (q (ReplayFast.packedGroup 6 0x32c0ba538b84d64e262d181c6a70f0dd43078728a70b06b49c093838e5609b29c0c1ad05e54dfe22c84bea6fb1b0417a537b883e113a9bcc07100554dde31e917ca6eb18fc9b9c0bb04e14dc63e3844ea467171491952538c362134929825aa6df0e4c3a2936da25605ca41bc83708954dae8ff86e0a6d319a43a353678de235a29b2c10302c94d8e3a38837089d4d8613880a30c16109a9afc35704d94d761a8826ca6b7029c0b0535998720f1c6175357872e0a7a9aac4790a150b66378874484bf0b6412f535381ae0a7a9a8c82f0f754d3e2e58e60900b201445b534d8b4a070a9a5c4270a154d2645a882f08694d1e1359345848219229a1c1190dce0c7a9a0c1db05314cfe2cf81c2a67b01dc8db533b8b324bba99cc20f265d4cde2cf9335808a0712999c20f25dd44f6206913ca6631674991532f807e4c048b8927aa26f01bc89b532d8b760752995c7cf25dd4ca607982d2a58f01c496347df80de1f7a993c12311154c9601887cf26214c8e2de869d0be54c862988754a63f01cc3be51d788e6475a3cfc79f0fc122f603888bca3bf477c2ee51cf8ae2473a98ec04903894c6e2cf9210a6330b740d1531789624652964c59925914c5602480e6a627012c2d282ef038d4c462c692eea5a7020493592d2a61f1fcc15e44ab8b5a0fe4018858d09554c363048248a61715dc2b386e0a5ab16342d4868d25aa4bba923c02f00a20202255d2470101129625584a50a154c26959920f08a610d4417883ea59f089496752838b6a4a0a980c2df26014c1e2ce85f0a60b01dc8dc53038b32483a980c59703514bfe210860ca5fb0b1c18f52fba56620643d08080a5f301cc8dc52f7810248840ea52f5881217da979c075259d4bc62e781f28f471de43d180aea5df00dc1289206a5db00f416e81a8a5d7103c022822924d14ba602f8303254921064228840a38300fc1f881a923824942973c2c7073a0c7a972c21d10f70af443d8556a5c715948da52e1808a023a96fc37d229d4b7605d843ca5b701ac04752d98452011403592cea5af167c0e252d5a37a21e42ed52d390fa155a968c03f0b324b4416e88190f1206a2968c4712565463e2de918ea59f170c2cf92cd8fca07cc0e383cd0389207e036881e838301140e052cb80da46e2964c03f256606a423392ca888716bc10681d4887b10f42798442a07b1d2c81e52c7852a17248d2481b81e2206c92548bd852a22f2331c39f063d11fe23f86629ea301847a852c5872a0ed2961c54310062182960c2c705e14abe2e681f2a53f0b3c7c85299848a160a94ac56f0c91026e304809b0491410e2e29042a51f133c6b452878a7a063208ac48502294a068ae9210a4e316f42cd86990be549b62cd85f2a4c7167495b524587420d8a919d15f0e1d48c62888736a43701a492551fd8b8e46523ecc05f0fb147ee41e87b4a3ef143424351f38a1e10e28f7c10b01f547ae2c485dca3cb1acc90e51d78b2a4aca8d5c121114546a65a781211481469e13f81d4a31f1a742f851578b7e4a6a8a4c4870bc3140421d45df856a448a2abc5e10aae177a89fc06d236d44f603688aaa23714e40c1506388460292830ce5b1cba142a82fc357064941763c187e0a0b7415c2c5803d10f245ec959505980b609fc2d781d4a0af162c2ed50558b8e0fa2636c55d11153176636832d18b9414e2c485e0a0970e7418e5043a2be1c1281fd15d240540f68af921ca00f401c82782032085401e105821d207922f62e481f29163173c1f448ab8b820fa2454d1432581229e2e692329147016c93148a18b0e4162448c5af2585222603188a290eb06648d548738e42446a438c075259121be028929e891f0c1424747b18d161ec22fec0630bf921a61dd926c90cf018c437433187560cc242ec0f32489216e38991ea90b31c6c8fd48578a26455a0d2c18f034906ae0c781aa8347063c0d141a9831e06a21e4c3b907910f2e1dc83ca87a30ee41e841d9832207620e8c19103a10f6e1dd83da83ab06440ea41d38322074a3a4c7150e911d1638a87448e871c543a1484d8e2644fa394c7130e511d1e38a8746901f0fec42647cb901e1f2a3dfc80f0f7d20ee434883a906321a4433480590d220c23cac8050f291e1e40287868fef20143fb47a1900a1e823fec85d0ff91e0e42e87829043217441047a990ba1ea2417c891105d20a64488828904f229c41348039162200a3fcc8b10ff120b6458882c907b22f441e4065917a01923fdc8890ff51e06444878090ab222445047a591561e92400c8a910010b1645482c48ef322a43bc456390ea158a429c8730ac52146438856289db216c276484190aa13b241fc85709d920f642884ec90772164276480390a613b222bc84108ad200641d84568ffb20fc22b47fb907a115a1a1c80306851fe64008342858b1fe416247958ffa0b123c0c7fb058901963ca8064801b1e0400647798ef200323c1c78300191e1e3c3800c9fcf1cac2d092809f7b15dc3254f958b8e0f8a445c06311150bee1e082fa9f231c7c91841a78b26069a254c3c50951398e01d8f908e7b1c6c39e4e5f8a5647ba44ec71d23c921fe2e191d681f7057407d46bf8e3e1afa124c19b04911d4638e87508eab1c743aa47578e3a1d5a0f9c19903e507c60cc81f0884f0f0c21341c9832e07220e3c197038d070e0cb81c2838b) (q (ReplayFast.packedGroup 6 0xa7c313868b005a142427b815b0882367c2c887b1085e22144438a590f5246fc3fb83d1018209dc05782bf012e0e1c1b4852b02e61f0c3db880308d605923cec35d06a6050c355c0e3053d189e0718db280030d740a18277284e0d2c1388001005a189c34586ab1b1601146e88ddf1b8e164415e9207237a1fc2355c68b04ae0af43f88881237a1ec40d38d9f008a395a313c50909ee378c6d98257088238347674001828609dca13802d0002377c3138593240e1f443f982bd0d163c12000c35d06a6050c14d829f284e0d2c138850909ee11040258277005a0004355868b0f3a220c12b82bd0fe222043d88e6c910737441f988828f3b1a2c040879b0f3a45ec3f982bd04ae37442c8891b241d1aae13b8de31d9e095c2178af1044a3c9c34783ff10f50006355805300ae05740ad9431000204ec5c78dc382a238525c7c053000212c40a8887382ae3872000c68b0bfe37147198257085e0002355c05707da220c43986ab1dd1220e1f686ab1ba921ce3458257057a1fc444087b11d7e1aae2e782fa8c4f377c6e38e710d160af43f888810f62395a0a1cdc30c4e050c3558d9306960d7413894271e0a1a2c6ef815f02b6220c11a8b8f0f3a1fcc73f88729b8314849fb4b8f805a142427f84f70a0a2e3c040805700a6055c8308e290fea39925c7c1570296399471487f51cae0fcc72d488382be056c574828310e703746f646ab9b2607e4a12821f03e6170c73441438c4e370c0a181f9284a084410981f30b8636b20a1c1431b863c146ef868b034e1f443f98e7f02be056c06e8dfa8287189c1a5835d04e2509c6e18f051bbe13dc27f85090a0a21cc0168dc71b16164c10892070f9a1a0c44181431b96015494141438bfe1a2c6e38593005a084490391bd10f21f340c78015002e0d2c1ac8b8f1bba170c6e883b902861dec35585830b3a17ac6f282f305be2e920a1c5b10b66379c6ea81431bb52e3e2d485db07fe3742441c34b06ba09c40af815b1b822ba2313d4271b863c146ef88831b8e189c0fc821303f637747108dca8c4f164c34585ff005a189c903488389ee1424a13844106960d741388dc31e0a1a2c2ff8ddf171e393c2c981a70c4f1f44441891b0c4d39fe14182bc9c9f395c706c42f010e2bc25c7c1f91c1a395c2178b8f0502508c7274e0d83f2084c0fd8e0d085e3b247108e7e9c1b07ec2c981f900861a2c2ff802d0c4e221c3c494230356040c706543182a238926e1d42706960d74138850909ee011402584411b863b3c6f18db31c4a10bc12b9431036650ce0818ba0a8632bc4102821f1d2a3c9c710c5c303e5370e27b85090882509c1a5835d04e238846e1815f02b6095c761842f171e508c06e942ea8472e3c27f835303e617343ac866917ad38860258045005a06cc6e18e211b3e39b60a88e109c43095c21785910f622e3c5d08885050246fc90783d1021238346c7822507fe38826e0c28301ba37026efce6d2846377a736c25104ae39b2a17d42f050609fc74a542f8a1213fc27b85051bde0a04701542d82be056c06e5427a84e3aaaa14c15d02be50a2a13cf01284e095c6eb542b811a17bc20a52f782be056c06e827725ed50a60e281970ad600aaa13c34b06ba09c478084f70a12110448d815d02be2494493802aa84b50940fd82111b2d509672782051b25477e2d6858b23be020248dc91b1bad376e0ab8dda923710bc761491982ba057c48d89190055508e1298dc69b8701140258d8b02a2370aa10c12102dd216628a837f10b1507e0568166a83b18ac31b8582a6a302b40b393510869506e2d08484a8331c84a0bc6070a1550560cd81990531504e09681330055504631d851708b2136c9fd8485223a47b2a07c51f0e2a200aa06c4c3098e1164274540b84860a7aa04c3c30871501e31a86290b05501636786d50b05500e28d851f1a1d50062b885650dc14ffe20d84130b8246529fed1790a894fee2f183dd08214fe628084fb09814fde0b993f5a33a150a1ccc399074e1dd29f9d0cb1efa0fcc86f53f183b60a729d2c71327494fbe3018426a7db114c2668476a7d70d9c15393ea854314d43aa429d85420d4414e53eb847209729f4c63b08714f9e229883ca7cb076c19053e38ec24f6e33a93daa74b4e94394432798f60c9c66053e1873a076c9efc12905354f762cf81c8a7b70e943ab53cd8a224f320f8c5cd03e14f6623080faa7af0dec8be42898472032c14453d58cb64f4e1c9852d0e8d4f4629a889ca79f168c0e2537d81fa4df29e6c76b22f94f2e35c8464a35f03048d753c98fda0a220e1c5a303851fb63e487eca78f076c14d53c586920d141a381db05361d2c18e4435883e10d29e1c5310eb14f06307873ea77f079c92653bd8f06214a9ddc6390c5a160a9dcc3890e894e36294938c86df0dbc3638726a76f06b416482f0a72f14441c085310eba0e848be87550eae18c49cb538f87024e3a9d6c0b727594ed6295839327194ece0d682f0a763170c2f853af8cb61d1a9d6c0b100554eae0d6822aa7530b1c17a53a789f610fa9d2c83b116d4e8e373811906414e860f0831a90db21b4394539f8a0210fa402c80508614e7620f8430a71f14449c7539b8b9207c29ccc675074a0a6c038829ea72f171408b539591761d1a9c9c1e701aa0a629c8c7bf108d4e3e3b39376a71b19643a341758a56) (ReplayFast.packedGroup 6 0x38ba745ceaf04063a2a751ceb71d463acc1018e8e9d6f3a8c10e820b1cf53a8e0358e689cff037c0024e71801e0104002414382ba057c0a14e6d82ba057c2bc857b005539a607280049c97171433f4e19808604423e7c15d02be066403c802a8f57166401f81d58f9e481a092c1910f561a0c0ea81d1019a157c09287789bc703540024dd78a5a05ca6d9c04b285108362c3820d0bb524667558f0512134a0c743490186ea1ca247dc1270de2392a462cb0701962902444c07925e122166d98ddc8f3b4a8c08b430f85020c3c94146ab885620f2313c59b0be913861fb8888828715ac2b6802a800b00143ce814309c2189c77e822724e1189e002814303323b0c755815d02be174c3558627008a00ac1e08edd07e208741e0815d02b623144808411110a241c26d813b1212048471d488588ce04146c58e188c4f3aac27086ab000a3b0c3ce86010a1213dc21d835d0696141413589190012084c4428af1008602245778627078e193457985a109191aae002814303323b0c2c58dd70f3a1384300850909ee10ec755835d02ba0d2c0af81f9044609ac0049333237a21e4043802b078215ac76e864d07e216b4343905689c300140a18eab0d5623ec0fc82231bae3b0c7828efd00124cec2d4868d0b16138247dc6ab000a050c0cc8eab02ba057c6f18dd71e0a3bf434688fb07824bc40158277008a00241098e659b2e38a698787d091f73c140028edd089223ea6f1c24b12320114a1446ab800a050c1ae8353044e170c35581f29233375c128800885ff180417f46b786ba0d4c6f14143800a05740af81431dba0f0435b8197008a00aa35bce871bae0014755835d06960d4c135800904a207ec07182991bf609fc57480871231050e74380051d56050c10186b691f7038c6fd46b79bae001475586b70f3922160ae815f11f223ec01546b78b76018c0af815b01ba37ec8d387db089246f478286010c4e19fc2de86b71dfa011498880088c4f1a6c787414386ba0d4c0718298800b0d741a9815f02b600144428da71c523b7402b8dd11d56375c10d81430012189c99585991d85050e0a18efd0b861e742cd82250be61a7c78740059b4e3aac10d8e650f3a18040a18e291dfa1a642de867f1b4e3b7402b8dd106ba0d4c7348299000a3a1a734c79d0c02050c77e86990b7a19fc14a80e69ccb050c77e879d07da393a442c88501cd393e2cd8699240538ce90f83ca9c53050c77e8da7237210240ab8ef69c3b020491092829c1b054470c4dff9d2a3a0c6f6c4491bdd379635b85f09bc70a6ca164dd1805e00cc6e84ddf845617e26edd201015d37362e1891a9b6f16f433d491b844a17ca0a1c1430faf369c1ff8ec289c346f443c85d8843f162c2ee41439bae3aac6d3821f0fae174c0178143082a3bdc76e8ec31e1e16b402b858b0aa602043cd879922f648349598d8f08ce124427041438286369c3eb891b1ded050e7558da7043e1f5c6ed8dcd00124c4496a81430faa49ac6db8f049bb7087c02b93250011373610f85d30a1213fc27b850520c24c9496a805500a23ba47418df7046a22f26e3cebf0956395a0a1c21f264a4b5402a80511e323a2c0a18dfe9b7715dc328491b878236ec0a2891b1c7536ee0ae815f032e00ac0258e189b6f00bc923808100aa014c48d8e2b028637aa6d9cdc71baa12ae02b84aa9b47124409d4d9f8d3617149514d9784264c423ebc7d702ae367a3ebceab0fae1e726c7c05707b5362e0ae880f809604423ebc58b02ba087440785dd094221e48bd91bd02ae362c6c7803926764acc93d8d9308ce1f5c6db480f843a169c2d485ab101e21e46d981570aae18046dd8687253a36fa407c5af0b5a08740ae815f22f646f440781571b16368c6cb8d8f267606646c9804b078200aa6d9c1571b653616300922297933bc477a928d1dd92e3e2d585dc923705740ad84b10275221e0dc826a8d6f05740af86b6910b0a6c06e48838ade19423fbc3d110321e24976479d80021e7475147b18b8617da3d4c6890bb11e760008dcd1d6e509c3ce82590f52394a3cec001284e1e743d4c0450096366c0a88e0e8f3b13dc28484410002373475b842f0b22509c016834b06ba09c43ce8d9b1ca610bc2c88215034e2bc43ea8235237e483c1f683f323723a9a3cece53005a010c707810303561f548df810507a100060008f0088d7024c057400186960d7413894270002369c235850909ee11043d480431c22095c48d879c8f5313dc28484410086095c2178e190f3b010c022834b06b20bc4a19446b8a1213dc6c580450882377c48d8bd4800300046eb40058b764bda000c46b000a01f40009427005a057c0ad80e71dfa3b7410f931f07da037414a8e8700aa16bc97b446b8a1213dc21f800504ae0d2c1ae827112360f4c03e8efd07f210545e440058002509c016846b0b26084400280572656189e1f98ec2800b01f4016800507da039c98f8626800b08442c992ef0fa2462412b932b000a246c05746278696095c1ae82710a1213dc2208ebf085e2f52235c257284e0d2c1ae82710a1213dc23586270f3a012c2208bd5085e39b23cec07d0455189e004800106960d74138850909ee167c220825704362bc4991842f1db111ae00080970287057c0ad829501b9025e03e80e68003000410d879d1b16095c6c2834b06ba09c4a1383530286)))) (q (q (ReplayFast.packedGroup 6 0x19c6fd8d93079601441a9806b06ba019c14c815b0b661e661f88ec28b67020c462405180a23bf21e5ce71082a01460178051081e369a028cf010b3601449d88f011c9e0f2a221c0e504550f2e0288f010b3600bc6c9835d09fe0d4c1ac850505360f2c2d9871700ce01a4a1780830c4e16fc3ac831d098e110a38bc02f1b4d1ade01f8599240d16ce01780050b6601046d345b39e0201442cd8de48797366c1e58005008237921e5cea71d76019c2d94051805e364c780835d09fe0d4c1ac85050d3e1a643ab80510b8616fc2f2829b079600146d3806700d2131c1928443285e3aaa221c15b14722c4c58588fb16050f2e01783ca80a300bc02884428b6711246f94443800a0f2e0728da680a33c042cd802f1b4e020c2fb402f805e0144437405388923b72028c02f07da014c98287d6805f01442218f0100a600bc1e58b011cb61adc6c98ebf110a16ca1e5c44300a200bc35b8f011b26057c74180550e2e099c75f80bf006610a4040879b0f3245ec34183cb241e0eb4233859517911c5e02884431d060154755802f1e02014c6c98e5b006202043cc868325063ba430086990b7a03841ae8353240916ce01880810f3645ec0af87ab0e2e4c0a028c02f01c20f0435b87cf0b6601540288dee8b670d4c1e086b70f9e0d7414c879f1cda014c78085c11b264aec2d9479f80a63c041e086b70f9e364c1ae8353009e01cc14c85b30b8248d22d9cec3123200cc3cf402f80fa00147458d931d56110c002920b009e007400f8f0100a6166c03e8dd5005e02043cc868301ce01c474192831dd2180434c85bd0b651f5e0a58e3a8b6719ec32488730b05110e22189090b6603843eb4b01844a394a484c0530b7a3c0434c86010b66015c35b859b00fa364c1ae835302be02043cd917b0cfe038414c8909017e37342148ec326062c02484cf010b66092c133807d1602015c6c987ab1d8521f600f922890e718041a584f71e321d2c08b45b3800a3c0402985b310e601bc03885bd0c021a6402b8d9301021e6490686830cfe19ec13b932d1c5621a474d874b1d3d21ce2de86010d320d741a9920524e216f434c86011d9200122d9cd931d5616cc3ebcf05089237ea2d9c05701021e64341800500e2242402b80810f32483400280710b660f6c03786831d2a4c9c72245b38b6616ec74a47178852372a35bc00f000a011c38b86b70fae370c0a8800f000a011c71284491bd11f5e007879d81c2001235bc0530d6e170c0078005002e3c042cd86010d321e7491146b790e61c5c0078005002a005c78080530b361f5c0078e831d2a1adc6f648738e2e003c0028015002e3c04029859b1b2621bc43987d78c021a642de85830f3b1f5c3008015002e0d2c27b867b0f3a3c62439c02d00aa072c04087990d062462437cec307e63b723ebc649017a192a38bc15100a6003c002804710e6003c948405380fa014c3eb8efc812f065c024802a80a73bf422180531b26025c437804f00e63aac38b8e8690df025c74380551d56364c2d792f70e2f37ec3cf886e812f025c02983c10f9e011c7064053812e014c221887d014e364c780815f1dba015c040879b22f6361c05f82670e2e3b0a6c3c4291db23b0a442c05101c237da43ecf010c0202dc05c8049008e029c6c9887d0f36020402b8dc290fb364c78091bd10fa38446e38e570d0e16340d4864d05c61684769487da37a45ec6c9858b25661c5c70a8e5b0e33041c0d447178b160ee46c980570b5a02043cc920d07b6371438b87191b0e063c3bd4053812e364c7558443110a3ba475f92b10b1621e443e917b24d64acc040846700a638dc0a892971c2922160538d9300ae16b4040879b0f3249ac8bd920d10fa0f6c4428d891b8a3b3a6e5c24b017d3716291858b241e107c98448859b264ac4761444380663b0a04bc005012e01c47438d93000a025c03888851d5e3adc6e2806f1dda00140278d9301021e6434184431b960a047554dcb800a01bc0a58e449b8b00140278eb31bba3a3c793802f1c3922164428f010c02001404b806f00e23abc6c98eb71bc637147718e8f1c8217f47258f2c9b8b3abc75b8005009e364c6e287e124d637440404dc59b263abc04b88851d6e378c7808601000a01bc0388e4b1b8a3a0c71b925b1de13716002809700de01c46c98e871c7617f478548859e021804002809700de01c4757804f1b8a221406a8ef4910b1a1c002809700e23abc00e801f00fa364c780941d0b06168c31c84151d6e08bc4428aef015a2d2a6e2c6870b8a3b746c98dc5005e3bf41fc92d29b8b37746e28dcb1bce0fe42fe4ef5800a025c0378ef51ddb00bc7764ef59d5e3c0434d8ef51dfa15c4780869b0d0e1804002804f1b2613fc1a983f90b5a0204935887d0d0a176c3aa85890d663cda78cc4ff06a60d6428286bf0e561d52776c14b1b893b662c5920e9d93077433f4eb79dba0fe477e4eaf800a01f4745c07301cd39ee8c987289b27364c7804dff8442086c7594d939bfe369c6c9821b029638ba6c9cdff03f2364c7298da7000a01d4104821b1cf5394e0248e8a9b2737fc7298d9b041e364a729c2150436394a751d4251cf6394c0ff8d9a9d17168c13381c49bff37fc0348e689ce302147344dff9d4607e47388e8b081e023c033806b00da393c75582031bfd3a2e072800500d63a2c0a78e2b0406) (q (ReplayFast.packedGroup 6 0x450aa38c5bd28e14d8e2949362a93b0da4a4dc10502c95266033806b0531525e38d8ddd090614e42e2942ca86f50dc689535da6ba0ed2a4ac5730af219eaa2ac37d03725152a49c01700520442a48c32f19b9523e2e4867ca91b0df436a86430e71522e2e185f2a8471b9c08c942290e701ac43954898caa4f4aa43c5c304693eee08f8fba9be7114c6f95421872614b4a1093d2a90b37fc6d6821d1b35520e1f88f76a8970e4ca255481858e0c6aa3fc52927294a461ba9290a8bb029ca2e547da25a51029e6c37527994d069a08e9aa8f722e43924dafa8f208746d754799b3a088475a547780d204e2a3ac5e50b0551ce90885f328e316fc3ac546f85e251b61ab826aa8d717cc90885bf0ea551a62df8706a8cf119428541278a4e0e4c16c812728414e469c893eca8cb0b941b15463916e51863c88e40a8bf3d8410a9048a8bb1e4474d545ba072052c7c55459a87a515e034813ea8ab0104135544b847a0a648b080c10caa512c6eb4dcb8376372aa29d39b03e21d4aa28c29f05321724a27c06b0fc9513611a822d247701ac91d544ba2564f4a9d0c13127414a8e1d292a2a89314947645447874644ea77ec6391df9511609a831ea88713546ad54418a5a47c2948c165102603f4948543f81fa4d6a598c337065a2cc291cc539074e48e2a1ec2c901e20bc2a1dc36b0e4d50e63808758a86f0cdc5bd54358dce1d129e0c4f7278200ba6e8c63d1ba150ce37386550e913c661be8f1905e150c60d6826ea54719e433b92a2a85f18fc13753eba7d60d9c3f39378a85b450c08b5429874a19e414d85cd24014b1e39582f4a47348e49639200a84f18ec39e53698a524da2a12c0070985508e3a29421a25605c29a1c745268605c29cfc4f1273d507e0ce92baa7ef19d424151afa7a646bc6eb53cd8e52456c74d53c98c1e4b7a9d8c4ef274d4ebe1a782f0a7031c841208362a6fb1954351537990120eba9b7c6c11d654d963e08724a6bf0574164913a81b70dd49a0816481b3036c06c5351a1020c0c8195341a2b6204a99bd3eb26671fa43dd532d8d821c9a995c07503e54c9e2668d5aa64b1b6c17a53238a5647c298cc32d19b94c468a383aea61f144c21c5309870e37b4981d12f075d4bde300826ca5e70df41ab82e504d548e691c887500e22c0295cc56525714b1e963887500ea060a978c35706920d7493552ed86ae0d2417940d981b200aa96accd302422a72969c2cb0d7d285617982f51263012c0e2492f925e24c42c14a13942628542c152c98c362f4295dc2c900554a8e1be913b22a20b2c2c1529d8a263cdc24252999cbe0e3c9e452918d820be28ebc6ff23ad496614d9259053d49fe2108423049149c61d2871d0dfe1be4935d15125320d8a92dc04925ad496603887e4a4a70b2c1b152478ad2159438552359e320be2914c36322a209042c1522180ea21d290fc021027d482e35c8582a40b106c208806d2329480e04f8248a40314e41d38758a3c719e42c151d78df2160a8e1c45b0909470612092fea3530e1c0b951a78cee4bfa8c9c39f06c5452e0d68dd105e1446e120860ca0c31f2c6ea5059824e149c0b84f378a0210e2796c6190e513c9e0da82349e330d5c1394663858e198a785c1ad04693bf61be81bb1deb08f41364ef18cde19cc2c14eed84224caa774c37524a50c5638a83149bd70e5c6f548fb87e223ea106c5af04193b8e1b893509da716648e04ecf844a4bca764c391275d175e2d485d68b1316245c743cb87963bf275fc52728413aee296936e9d6f0db49b24eb386fa4e02757c03b263112ae10992d4843308642554ea780b6469a3fec3bf0ff920061df88008ff70efc3fd4457877e115a162c19505891e560ca87948f0306543c04e9f86e2507a3a2c52d0e890b661c682d89d370dd40b34e95807e4c0a747c06326593a2e01e91d69d0f081c82c4e8387824962434c06110d124662d189189cff0dec9e64e7184524cda458c0791161395e1c9912d1176395a72dd3b523ba448272bc52d0e8a05c43738e4f823213023a2c3930e8939161ba87b7226205949be88129c83041471dc37502c938de0ed924c85b3149416c4e2b887210f428080a7091a03f40b04e258a620e843aa4e1d8a1e155270ac51f0a8538460ef867322c138363b1889c9bef146c2a14df3a3c605c26f7c351068a09b26f6c527024205c26f5d14b076937a629087150a8a0c5442f8655225a48dc0608172952b0e3454a4de78a8637968ee87449bc70e749a04ddd8a720e9c3aa4dd5883e13b26e8c357068e06b41364dcd85360a7c04c93789b970df49af82f29b8f0df40d6935f270137161a883450c7e09c26e1c07124753626323873c9b0f0e9433a8752979312644014b01874e446a48cc04904ce0722484c5a11b0923ee2d6858b24a200cc43c887722f6483495984cd1b1d2316295913902dd22168bd91bd2591175e2c385d690e717343f2486f8b7e17da3ebc06923851f3e09081231541025e0ae815f012d1e7e25787088f3718042e3867a8e2f168493f405180de0372017c02f1b4e01440338e7e80a31c5c734806d00a21e6676e8ec307de3bda38bc0511b2639a41ae84ff06a614140ad806d010a01ac0348083053212fc58391a91c5e38ac13f8dea80a31c5c028806d1cd116ce05d864880a31c5c0288e6887971e6476e40519dba) (ReplayFast.packedGroup 6 0x173ca0e55b7ab6e42927d4c25304a23ea2af9c21b043a3e22af8cf67041241aaaf7c59d0b3e0bcaaf6c6f11a1557ae89794c4abd30dfca02873e9bcf147c6f34f5d843a086c1018f5cabcf145c21c55e582225372af1c2c92bc536ee2b48dbaabc70d6c1659466abc30e3cadf55c5832e57120b7c5210f2e05baaefc1b300995776a9080beabb702e401555d9858e0e8418d51ef859247ba99ac5a32669220e2b2888296232c441538afca7eb14849fa816eabaf0e1c1d755d58db20bcaae9c0270b0557463688f90ab9f133c26b8d28ab9b121c1778484ab971b4450a53558da20bd223ec47d26a952ce36894b2a4530df491455c988be1bdc26055c799ea3a7c5e155c5833208aaae1c7b71d3d56961a7834505f129aead28a6aab830e8437c956aa33b46740b855bf8a424fd40b855bda3ae1d62922c71d058e4912addc4d716a941be1ab834905f13d66add906f04423d62addc20904163daaadcc4d309ae349aadbcf9b085e4242adac06f00e2520295dd15125760d8aad9c8310a894216141827f210942ce14290b2ab6315c42b286daab5f134c5624a6b947e29ac1528a56ab5b14841c395ab8a8a46740b955a9840e3a3aad3c4d31a015696ad28a39054e28daad2c2ab05622942ad1cf6902a23fb2ad0c2f50d664c96a609324ab3f405c7b481451fd9567626784d31aa9566e28d91e6ab33133c685521f8032487aacbc57d0ae61c2a8d7c8bb225a08f41ce91aea28f3a7c8a394c4ab2b15f42b586e0a9930e9ca64559387120e1c56d5591871e37b292bc075097d070e0e192570879563e19a8b78aadf0dd43db91311d361ca4053956ea5ab1f046f65155a2aa1ca2565cacb25a956362cd9166ab17076c0948de2ab13051c800520ba286482c28554c982b61c748a894c8ab0f1aec169558580ea468aac1c53724e554fe1ce953eab030a14839557f87565566aac8ca2aafb0dac39452138b96484aabdc38b07263382a11c5650b4652e2964d1311e5934fe1ce81db072614b471b942306392fae5f58d4317de18746ba4beb97d618649644beb9a7e2faa6c4c3811b1155e61c08362aa5754ac3e15577836209baa3ac5eb28e955d613586010b461922ab9c0a1084d55c6318864323ad525e1d3871d02b645448be8631292d55be307826eaadb03f424646bd8d7a1184169553d872e0de4a9e556b859e0c72ab4c1db073a512aab3c1db073a4582ab2c4630d7d558e7c39001028a40caab0d12d117646baaafc60f0d821c92a9ad15704650dbea9a915b06dd205e3628816aabb065c0cc822caaa75574aa98c4aaabb19a432c8c44aa9f0eecaa7555b8bde1aa2aacc3331a2536de1198db70539555e3598706a8730e84a1c55558b82160aaa9c65d1aed52be1cf94aeaaa3076c6f1829d29af0d5ca6b554f80c64174747554d873a076caa687c911861d149e986e70caa4f7aaa6c3930a5a375c0b880c10232552e6f183571c6d54ae1ba952a8523117422d82d2813f0a4404f53e583b604a49f281771bc555062d19540aa93079c14c5547861a0a62aa2c2cd06c5550e2cf81c6aa8301140e3553fa25a22ec9a18357235d54f611e9159117e1f0c8d7553b8b3a17cc2b886dcaa73167c13755378c1e10f2a9ac36d021205928acc3750f6e44c48ac51af872646baa99c043021d41661c59058aa63159436e51599d364564394552f871a4e32a96c7b702c954ae3db913102ca0b8440955298b3a1b72a93c397076954964099523916e1e4475b547b86ea51ec74d55218092011c178551f99ba35ec3788d66aa3b4aac74f551b87124e328f1c67723c554662f78234aa2f04c45805515801e0442a89c37f29761cfaa88d1f929b9543e1bf8017280a543617a804b05e5542e021822aaa1314b41c98170aa0f0dfc36b85150e7d375e1c98dd6aa0b04348cc55038a261104280848caa03537402282f09d2b0fb474a5443a88634aaa7fd3191a2553f6a488b7aa9f7167436d94f98ae217ca598cb3119720cbc5a054f784163d82a7ad4e9297534fe3118d3ea9e7167c2ce82f69597048c08f8acaa9e31954a77c0c1053953b62bb856f0e1553ae26d8459233153a62d0864aa9cf06fc17b54e58b9a1c2aa6bc74b29ad538e0cd819905354efe0f393bf00de0a72a70c5350eb1537e9e983930a5a4db2a6ec2f129820712a6dc5a30c9553660ef829ca5531c8495454d7851e0c72a6ac45909b6534e2898484a9a3166c2f994898ade192a184c8bb29121c541c5912d1176375c18480c10ffe08dc14f54aba9560a72a67c131025600aaa66d30d299701d414c4309871a14b43a2830902e151fea3f87b4a4a71c7c929530d853e0a642e487e49c0b144c702409f813e4c32a64c5170e7a18bca4b54c788c2142aa62c367075d4c76a60931d05e1530e93f843ea68714b41c9912d11764d0aa60c2f10b4a0bd2a5fc39f06394e861cf93a0a3270b1c8c9529984724a6212dc2f306c6067c11b825a9be7149c2668df2a97b186439254bb85e6168c50a474991861d22a5cc22d046a01ac8d254b7a4fe0d8a999c5170c761cfa12ed33304b952d609a9480a967042c17a54b18a6e060aa22c2c7288952be29b8135030552b62e58706a533197494c54ab8b9a1c1aa54c7911185529e1cd87630769529610b906ea8f71efca3d54a3871e0e4456d54a18a0613d4243549f8a72))) (q (ReplayFast.packedGroup 6 0x380c1fd877d1c01380e1ad8355063a0fb47468eb11e3e0c14671868d0f4e3c6a700c35f06aa0a6c1ad831d1dae3a047528ed1060a1a341408c169bf30fec7624df19d1a3ac478f8f1b1d8e0c14140858b24de074a61ccbf3189a0a9c68b4c11860a0a0460c45dd9d32074410fcedf07e23b120e8c223045207e41aa835b043e1a0c2ee8e911d6a37c47218c391dca0744191840b1e5e0c7460896329873177411481f9043e1a0c1118e911d6a483438e80630b763a3c445922725063a9c13b82fd1c0e12449428f2883a3177411481f9043e1a0c1118e911d6a37c4721871f0e3a30e4700827f00b63a9c0e883ad0b4e0bf47018f2e987308a411185dd1d6a0f040fc821f0d063a44390835f0a0e0d8427e835509ea065c82b829b1e5216d414081d318720c149098f2e98733ca47658f151d6a13d428185a30b4a3c94795848508de1a2c3518c389be31c8438e805f25d20c0c94185a703a2388c79445dd843e1a0c0fc85dd1be216bc9748e3c8bbb17742d78df08bbb07e410f8ead0d061c7c38e85dd1be23a1c95282fd1c0e37e42e58e0389761c3a6fcd20d03f21a0c94192a505fa3a1c283871f09fa13d438e85031bf21c3c2e280e31c0537e624883db01c637e2703c1f9043e1a0c1d680e31c0d37c61118e888bbb17746f8808d012937c610f8ead0d0637c407195a89be3088c742805d01c637c2ad4ce8700c637e28eace8900c63b7a2eec0e30bb9415e046931e8bbb1774111821f1d5a1a0c7448e87060a381a2eec08d04460d6c1aa831d1981087e111822903f221dc10f8eb51cfa16bc2ee858b1d49087e114822303f221dc10f8efea0a715943824e9984523bfa711c2770d093046748830506be0d542e3829b1e520a0460883dd0816304c78a849702aa390c3eb8e22843f415c1e087210e3e065c74c85830b4e171c10f91d51da13a662d185a5114216bc7498e990d1e414a450c8a123d63cca82bd69b2d425a7c13b969d1dbe56a43f08821244e124476280630e3a162c82b88910d0e410c78656a18b5a16bc742569f8e3a155c3438680ad3b3a14b498e80ad37475478356998b7607ec753880d0d6d59661bd9658ad2f094c90356958c3239eab49c58b07e24942b48c5bd0b9208ba994c2e526515a3e289968d8bc212323a4c52d0722397c33487c90e91551e1ab9546ad17196c18a56898c7e1a92b43c3870a4247a294cc0cb25315a161b9861b1cf54a8e38e92a2ab571484ad555bd873a56f2b41c1051c7645e4265403b8076165c0d5568186fa44ec9c0867ea8bf01a40fa521981ca3eaa802c15520013e2e7c38f8b243243b27c5c3f721d13d1e8028f8b02aa3d1a802c15702a240127abd45f04123d5ab3cd67921d148661f990d88577018c140928324320aeab3cd0f907a659e2b3fc1fd20e559f60a79032acf701541028080a44f16ec9135679a1aa0fbc874567785be4342b3ac03f03554c46988911e8997132c6fb56738a3e56cc9dc4f658a1a12127b1cf6307de3d92b38c5210a8a47743a24f5783fa3d5ab37c50109e61212b36c52f26fd563e2868485208b13e42aa4f5fab1e32827aad0451eaa07f47af5045842a0824822566b81ca10f26f2c51f1bc959a603581f2aa2b006ca8a535d86f24d72b33c0bb04dd599630e8afcacc70ddcb0583b4acc305941b88afcacbf143c9448554acbb0dec39c565b823e0e2cadf56598ed61cea89ac50d09b244d291ac37d035a48d2b2bc53f22ea204ab2ac7b722623a6c4809537814e54dab29ce3b255605c2b28ceb7255637b2b27c2b5298959361b582b50c3621b4a62564b8d2659264478864ac8f18ec3ad8736ac8b0dec3b49426ac8717041f156418c5e4bfab1fc6410da61cfa9b8c0cb26e158f63af84b8ac7701c471056038722379a7c4cf8907fe0fe4847556586d2580a8d3c245234d4da61c8936885a30b44ab2563986ba00bc307834b04e158de01880089bd30e4c6f44dcda9c63732092c05902494e961b593a4a70b0df49c2481b80de206a59cd1f11671372e2ce8dcaac6b0e4446653958a3e4e542a1563389620fa2afad62f017d42ce1e081992be93f6e2678be49f8342147e08fdb05023f1a842d085216641b2b18c3730e4d58be0108110ac5b0dc40b3562b8a8621843db81629ea7087410d820f1ea558a628f8521149d580e1b89602ac4f006400780be83ff3d9c0ff906aac4b147c290851b15a5588e8488f6707e64262b10c7b71c81587e8ad885aac3b0e1c6f6561b80ea492ab0cc7b71d36029c1be827106ae3912894ce451d360d5c894561785961b4435f5615ab8a17daaf9c8610a890fa603b83e8a33b46742a2509d8b9e160a84ac4d71a65091e123860c9f1342541f9909c9ef357cc85782211ed13dce8618f731ef23e22b09cf6b1ec60fc47b2561186e20592b07c37f0e7d56cead988c29bcb37942a25395a72a217ab06c51f2771582e1a7834505e5582628f838923d13e461658f9081eb03d4088560783f608447ad55fb832e57eaa3cc389062936be6d79478ac0b0d5c1639258ac070dd45e2560187d608caaffc0130592042ca6e51ef88ba47baae8c2cb2ba157f61ff90c8a327056c8c94f5d8c7a541a6d7c21b1b5d3d667ae8f58a1af0da40b350c3a186435c1f990eaabf7066c1364f7987e23de2861c3f907fe430aafcc5a30ca157de307802eabeb) (q (ReplayFast.packedGroup 6 0x1a3c4504b4b8bb6229403387210e3e1c6c78185a30c921a1c6c68eff0b5a228682d846708e61b6c78445db80be386c98985db08ce22940338f090b2a3ab44508da900ae00cc97d45db9c3622940338d911b52015c01985db1bb22d2c8ef8efe9697017c5a58f03085e2d7a5a5c59f11ff1c8438d8d8d0c91176e02f93131e12165445283d300ce065c7298f031d5a176c2cf8b5508261324390871f1e26381c361c5e31226160a2edc3d307761c6c77f84150b5a1a3c5a688ff16ae2d2c2ed86c30c2644926c8ce1b1d5a2294450cd9100be4c4c025806706be0d344508eff25ae039413848a19e063c242ca85ad114221e48bd8cdb01ca376266dc03919b53646390871b0b4619246c88f070d363c4a6c8c44901c637f26c6c69f1e252106229884127d934be18e82092411062628184f5090a13f41e984bd1e663b3478b8189220d131610484c4933719743348d2e932b0a04583418988de124c6aa406780ce06246d483f31d8906260c48ede914b017c4528e530a0e13d421c48a58a0e13d421d45639b520fe476f406783123b7c2b18189043e01ac033801f0e421c7c0cb8eff1ce2167c1258583132a1a1c10f88a4932b0d541af82991bfa1c7434084491e0d158e1f68562914b3bfc7568e8923aa16f4101830f1e0d225e0c8954e87c33b1477d83ef1dbd002e3658893112e1dec8c4800b015d062676283c10e420d7c283871f06c213f41aa84f50e3a0d6c0cb83b9132a162c1ff818910d2484c2c185a70b8e266c027807700e601b41f08d91064a0a8c6c68d991b7a36d418582850322304c60e81d90cbe1ba4452499b932a0ffc1f685631b5109366da8d9906be0d5414d8d9d040e09322b1c05f25c11576346820700b60c3a0c4c99507f60ffc1f685a50b4615942c583b906aa0d6c17d92e3009e01dc03c806d1b2236646d58db11b7236342d7855d1b6a17fc14285631b7a0c6c0c4456383221ab4185856324c207624cac4771dfd1c3e03692e088ef065c2cf8e42849b0a0458141898e3e1c742e5870e80bf062412683ed24ea093423b8189044a017c6d289951dc9093623b8edf1d5a065c0c48869036a06dc2d285a300f2173c7628e47044a07e4390871d1c26266c6fa824c933707e40c482251c8e065c43485a30b4a3b142e78079036e06d4709899a849b09340a58e48849b155c43c917b049a3a2c0a5846702263822709ceff1e123c0c08a868f1c36155c8b48e8a9beb1a1c347868d0cf63cc208ac4f50a0603c498b811490d31c8438f83c1213911de02f8da90312089423b8efe8e2338f44348f0c88ef37d41fc85ad03f21c44709803311f60544b49887910ee45ec906824d1db2363c2298477083e148c4204e139bea3b540ab815102963b1c7098e35090245ca6fac3f90b5a06240fc8e4d23d621dc9068d8f09221c8438e81510296384c71a887100ea03c4925813f0fbe4f940f18df50d0a11247684e4d83f20fe402b803324ee4a9a718c71f0e3a52b2608c4af0e0909362c583ff04991e8641187a12cf51576390835f06aa1c742e3931f05321a12270c68b061d062602f82331c8e13841a684fd06aa0d6c28181970b3e390c2ae85e50b7e179c2de831d1822062425e8e03076a388e660832d19d906260c4871d198234cc69486f11e71062638d871d0eda1dbc0c4813c98230d6c1aa831d032e167c7218e2318223bca711c3f71e26381e7018efa8abb065c2cf8e431c8e138402f87210e3e160c76f855d07e638c4711835b06aa0c747038e4d0bde276a726c71d1c9a28c427e85030de23a345064e4d86b60d547264e8d897a380c7504e2386be0d5438e8ebd1d3a276c2f78e2305363cd4140896b0cb22572718c55d07e607e438f871d0e0a1c1c24884b305fa38c463692268abb07e438f871d1d0216ec7468ed70e0a1c1c24884b305fa37e4445855d1b1d3a36740835506b61b9c1828e4d863a2682723c05f1b51390e390871f07825552718c1571d1938b693784c4986717041194c2f986619646174e238e3a525266dc42f241d266e0a58e428e1f12bc387499587fe3b023d4c5870f5113861ad83550636017c27e8503046637c44ca85e50b7a1704263899b1b7a3a747268ef309c23c7c7018f3893370d541ad831b133630461af835505363aa47428c111dd5266e1af835505361c744cd8e2d1d2e0c1c24e8c1919b6196c66a499b860a266c7238c19050238c24cdc305093a335a4cac19706b60d5418d805f0466167c6f887210e3e160c119899b07820d6c1aa831b1c46265474c8e071b7a3bcc1f98ed69d33366474283f31d01388e1ad8355063617bc7018ea11e72381e18289a09c071c6c38e85530ed9266e1ad8355063607e427e85030782131c7018e2d1d0a3a3474e8493060e266a701c3c11bf2380c7268e3f103a38e2701c3031341265627e85030782131c1ad835506361c744ca89cf13c61bc474e83031c9937e66fc8dab1dc20fcc7634df99bf236841fb8ec09bf30fbc1fe8da49be31c7c38e94688fb337e477d45dd897e1c220e8c4810db5017e74c81d1043e177474c822300da0f04022835f0a0e065c07280e3014a00ac0748ec5077238f47448dd91bfa017c3ec81910072024c82e45dd83a20fb42ee8df11c0312c499e4df183a20fb42ee809500d23a6411181f91c021a1c6fc8e8d0b5e1df46f84e0187da) (ReplayFast.packedGroup 6 0x240421488b70f2220c42a3949b114101fe47b83ed003e005c04788f700fe2412723cf7112170fbc7bb490587da15cc2b583c11ee23ddc1f88e4680ff23dc485807f10c2151c43dc3fd10f501fe47b87b72262392474d8901014e183c21e807f120939362648542921723dc03f890a9c9323dc1f685730ad60f042d590c107f2391e2fb93f29207240c71d4e35858e0df49d94e1bac3e3a7a709d1311202183cb0c4e0790c2151a6dec8f709ae151c43087b722622404409858f1c7603fc75b8865105236f44f78df58a3a135c2a3885f0e26107c41e8dd38d5e200444986ca9b7b0f540a884029a4b064c0ca87f8920f0abc8e34805900a240247bc9e9143600ee01d88818aa615242a78f0f1e26450a01dcdbd00763bec77b8d2521f100ee47b89db0782104c046803b1102241c0c58337135536f647b8029002e04446de8551200936f62a890f89b63518c4804d258a96450a47bc9db1a4a137c47b4dab86ee36461638e449a4b286c4f4d12113d200ec89088610b571edc8988e9b085e2402275c0c11d7d0f5eb1088608077349450d8d91014e349450d803b13de10f428e860f076f15148ba89008077349450d89db0e2615ac00b80ab015a02a42758a1f1276367428e841f0a8a217c430883d0f6e20b4898956f1c7610c440981c70c2611b435782d522622404409858f0f6e38ec6928a1b13b61c4c6ce83c121823b0c76285790ae615ac1db857d0a3a20f4076803b001216ac83a819100c616ec9de403b81da063c01d87cd0ef20f5c4004d9d878250aa6c8ce9b1a731edc697c861224113ae1ba96951e5a186427588049a4b43547628ec316b527e62a990d48f731ee4422847493d3218489889010f6e3a6c053860f087a27ba450c9f913d2144c4504cdb81ca1052608c51d0a852d6e2a5855122852d3620985730ad62d2e04685f2965f133c5064b1389a62802486c4d30a85240e8ad890091ef0f1428688f7090e23fe36080fd01b523de1e28f64914b1c74298914291430f0ca04843b0c1e224605393cc910311bc23880da90f70f041fb90c088e711cc1e84869a16e127480b47f781ca3e940048251214100f601e8599041e1fda40bc6010c0a0a7a362c5650ade1932312c3ed0b3617ea2edc1051639075603581f48063015c01881d48baf46c41ce8e208b5706642c1887d002e4b322cbcf892c2516462d0872b249d162612b84e08aaf165c1288e2925dd128610e8a4a88ef085c10790a287932dec6b985d51a550d8601f92b2849b1444b2c420d84a6083c9034205967a0cb459741d3866e342a08ac21d0bb5019e18e8dbd060a093202ac055040a138202fc0e51ba501261aa835b0b7e170c7798d2f1d09000e2c8806700be1c841af85070e3e0d8427e835509ea1c6c38e8197114a3b7c76283c108ee3bfc02480031e06168c32493bb10d2484c75685a70b8e3a2414d8f0d1e0e081c14092b116262c1c43b83dd0d062c2c37881d2800701241258ec50b223b7c23b8eff0b160ee41e0806700be1c84283836109fa13d40cb860f041a3c240018f070bfe1a242d485d710f221dc44086251d5a1a8c10e890d0ef61ab43628f0d164606ec90940038b223b7c23b8eff094201240cb871f0e42164476f83c10b8e160c0de81bb08ee3bfc5a5820d0496019c02f855710f221dc75680030b5e3a24444827710f5000e7848ec522f63a2c70d8eff0b160ee427a871b0a0604544508efb090a49ec237800307922db458e8613102d045677f8f091d8a162c1dc871b1e1a1ab408a80071d12064444883050ef645ac3098b36822b0d541ad831d063e01e408a44a18d1e3ab2106c5911dbe11dc77f83c11d8a019c02f87210a0e1c7c1b084fd09ea065c2d2931310d2484c2c18e1b0b4e171c78386891e1a3a242c5835506b60c7410583051c5a2cb42508da908163bea024cec50b223b7c23b8eff0b162294033805f069a1c6c1ad81970092376447b8f03085e336c8bd88790b123c242d2931311fe4d344348b6115e25404744861b041a36a22c4cec50b16336c8bd8879085e0ee436085d71e0e171c2d58b4b0b122d322d5c71b16c234942d58221081636a247bc7210e3657e22d5c6c11d8a13d438d85031df612142378d388093164476f84771dfe017c02481c50b4a3c242b28e531e063b142c583b9114a019c38d8b4b169a2e142c4c71f0e3a16246088f0c8b13162435685ab10ee240c57888f70c261dea481c6150c46240c3bd4b4d9e123b1427a871b0a063bec242846f16b62bcc3118b6c91431c7c38e8c108b2316444508eff1697087475648ff8b4a017c0e28045044236a2450c8a50b3e23fc2cf85910e421c7c0cb88a10b06170c74482031d59228602f801725ae22842c8835f069a09c4756805f003e0d7c1aa821b040636a474480df053e3882450c8a10d3a3c4a450c7210b7a1c7433d48118e420d7c1aa871d0cf61a042e482988e23172434245db841639f22c8cec51142167c5a585910bb600f407e88a500ce017c0cb8b4d1b1a119ca5092b3102248340a88da9008a103c934886f0e21363638f871b0db52d3607e87210e3e13d438d8503091a3c245aa847316be2db448386190b06178c5b448a19696176c07e88a500ce017c27a871b0a0622842d2848d1dfe16b4784847316da2d6c30c905a91433bfc2d68b4b0bb6019c38f871b1d5a))))) (q (q (q (ReplayFast.packedGroup 6 0x447a8d8c36b23cd4676267965aa2e70abc81050938736424a8b5c3692d0d45a69648808a24b0b1ca6e496780fe259a862c3c1218a4fcc1f883f987f23dc2862c3c1218211cc86f5005875606327b2c4cf024256fa79ac3a51e6934e6ae1886092ef056c802491d923a3a824a3d1792935247648e83ab0a7a06340ad90051a7224741b485152936280248ec9bb123a14f42b58017294e0de41bb81c90012251c2748d9d1225251e4dd8763030a251c25c8b2f21f1251e4dd891d0ae600a400f8025224a04e433a90c501ba46947e79079214209fc4b1447788ee002248ec9bb0a3a15ac01480170afa0f144a39169021e12342438f650dba1324b22854110c21edc75b89771d3e2472489c913130e068449d5169905226ea4a3c9bb0ec60614277851527b620a428e856b0052005c2be810f0dba122c264854110be218489687b711da397c75b8946a2b70e6c79a8349294d44963b1839b1c1a1d4c29a9596a18b0f041e284c92b3a14d425f50c3a2f23ada85bc513091942761cd83b4a13701fc478509386ee0ed2841c39b0ec641861bc83b4a0bb4ebc1da505b883e4d2282bc0032599401638e949e9f130e0431e87389eeb0e049bb4ebd8a2e3af27b2c56b0afa1b743708f398a2a1da431e93d69e6b19d414f4f33872e3cbe1bd83b49dd308e41548ee89e571da442c4f298a56114c830961c9e4b0e948b04f1f86ee4ea278dc37f05e93c5628a848c9dcb0f0c32380bb22dd3b0e28a8486945728ac76b8ec29db343542178faa9daf14547504ed5858e0e5418d4ecb80fe27cc49f8e791d3d3b0e0148017022240040828a0093cb04144f24e9980fe04145014e798f6e381a724c391272928ae5158f0f228537d603f8a02969b0e246f34a2b80060d341ad82f3130e000c16f8e788a67477429f403b8076062c4dd403b9d3200ec3b0853113c6155428693db12c628ac500836b29361ed48968e5f030e23b201dce4900761444750403b80fe28ac74c803b0782104c29985ef0ae6007c9c787671d7a37d49158b4d01c60a743f2839d053e0d5c1a4873b2b2a524ca804b4d9d321d9c0148017169937d674c87670ad600a400b857d22fa1cdc1bf86e1021e37d275ec3c327d1392674c85790ae63a843b38e490d0a28c400f802501ba23b44b186691d5f032c7ef4ea180fe28aa74ec229038d3a6629985730ad60f042f889cf0be53926288871b07860f14724481da1c643cc885881d20fd2d366fa8859021d278e28885310eba15524e7c08d0825236e1e08b4c8a670f04208803b834e00a400f89e313a63a6401d89dd0ece15542978533139e236c09d812120652d6e29784bc93c7069c5ad89e30a623a642aa875d0076277274cc5111d2f01fc4ee4b5b8d0e15e42b987410cb219ec7838f0516b64432724c15b1c913a3674689eb0c4624ca746c6190c36249a4c1c21303f6420a434c8692135241629784be880f01fc4e0420d872e485a0d3c1a707da15cc2b5820d120a17c44c181a71d1a083448284070d3a433c07184491f953a3610683c1218108360d3840707da007c00b83ef041a023a6fac3c523ed36f62c9969693070f04b3c4905878243041fa90ca834f069c86446258a2214bc2aa41a79bea36f420389050452002411381f907da15cc01f907900c63a3487889830c4a4c1c87b81a721e9260e6fa8e8d21e224141e089829d1b37d42038dbd120a089c83c8229001242847428e8b81c63f3a0d3c1a707593a1612996989c9314cc2854e47874255426fac3c121b936f620383ed1427007c00b808e93071a7cb3c492f81ca09ba482d0c907e243ba47bd09307e6426a459d0c307ee10041fe90c4914314d4285487b87de0fd47ba482986ee529a203c4071ef60f04864880d87e643722d5c5210716467203fc8f700fe162644083c10b561e642c445ab87820f822c4c3c116b659e20d3c80d260101fe47b807f034e1624106c40707821324b3c81f921820fec86f8229044e002483b9099007e16642d590e3050220a4343869f21c2094c714820c90530f0486083fb21be0fb4413c5730ad617c22d5c3c121820fec86f84c92cf20fb42b5918e8b1323dc20383c1099259e40fc83ed0ad60fbc1fa90cb0452089c00490752122018c2c4918f219d162639185790ad64a0c3ed91bd0b12240486688b70d3e1e443258e3b04963aba2c4c25309c1101e43d83c11c8d069e203807f034e286a239c3ff2905069e0fc88f70782151c43087b7226216ac71d8e9b1026240401a80a70b2a183c21e847310321e240d380091d6e25dc0d6892704ae4264b1183f10452428a203d0d50782430447b83ed0ad6101c07280e11ee23f2c1fc90cb231e20a2203cec31d8a43541e090c100fe07e447b83ed0ae615ac00f80171f42101c7b8805707f2432c2f8918f0d3e433c84890cd0b12095c83a92cf04de24ea203d0d5078243040718fcb080e209c34d88298892433a413ca1b0a8e21843db8375293610f46de4407a12201f447b85790ae615ac2be88a1219a101c3dd87b71052218448244079c76228486688f700fa424441388130b1e3e8412b843d0782430403f837529363adc07f88b30a8e219441484070d1e27ac1ea8df4916715e42b9856b0afa24bca188982904f15e42b9856b0afa22cc45b88271062241620385470d1e284a450c3750e4615e42b5860f0c92) (q (ReplayFast.packedGroup 6 0x1da4350482783fe4a1474641ff8c1e00940c58a1b000207fc352876913ba069c2648eca83ff00944134057804a4a1400090fd2196015c85140df9246272430e89d280af3a34307856b002e1a2c4f589d312660f1c12989fb0012541c0e440258ad60f0400b81ff082a0094004808d038900962bc856b00ae193401288c903fe015c000875f11b6037c87e8913126619644a1491384a6428a06fc8db00ae000406f90a70d13094c347893281bf236c1e081ff082a015c344893304b2094c7cd909901be11247e248db83fe15e42b580570c9a000488190fb143e1a3485248c9878207fc20884c9031645ba0ffc05703fe236a361c25904a24292012c017004a442405f8ed9124e3eaa0ffc1ff081e15e42b580570c9a270400f802506f64a9c1da8185072e03720ffc40f0992015c0c58a1b254e0614060854710be218489687b703fe1d7c464858193ea3a7c4a141ff8af215ac3268e8d21363dfc0a593f480af015c3b48ea080af4a1400b856b1b3a0714004818b1436009405f80010af21a94328805713de24ec48980ad1e562c4c7d24057802e15ac6ce81c500120fb4014840f03fe27a40878e63078243a47d590d5215a3e1c2cc80571dd907fe2c085790ae615ac00f857d0fca07fc36152b1841e3d9a464cdd711be3a7c46452a7802e009405f80e6a50b00042bc856b0d4e1a8c3b486509d63094c758527b81c20a7a937c0031cce39642378e7493bb2724491862313b9477e070843aa3ab1e2c394492784b2249a8b5c0030012094c75647ab80ae1eaa782c35f24dd37ee6fd8f07089237f26fdc3c11dbd014e00083c11bf6014c7825155934228c43788a0c9d3300240ffd60703fd2d2e01d854f01c2007c0029143135b0d341af800304d500060008a1b1103220401d43c593de3b8c49d40018caa3a640009479078a0c541c981852135000674c8655000251e41e2400180021da41bd8e990caa0c541c183b4878b0f1474c851f0caa0c542a2839307222d2c4d688d5129e443e06b94ae9f2f4f4cb1a874683a307441784f01a1aa43a41f98f869d33000448e8a3097930f04851909107e242625a5c389071a264a4d6c7150caa217c43088bb230a1d1c3a18389135226b420f89f39792112a4f4c377258915361298f9688830e3418a44079cf23ada1e2c0011d7a000448e8655078628d428f83150a8a0ce443087b702ce0594053843b0a263a62169d15527a5000600089e905a652545a58017078600941e28407088247cc05f44078a224a9c1a5917c878b15344f483c505a62d2c2648a1b1276151c435879310c201fc20387b707863c04af389f29e030f0c5158371221e059a203c4071442426c49f8ef5870e593a4e0ce8d221115361e282d3292a2d2c26481871436151c43087b712ee1534289851700fe47544e0454d92ee3b2c28a8ef4800327a41e282d3292a2d2c264874f0002153450d87770a2a145c77ac54710c21edc5158ef51d3e279488f4ef5a93a24a24f9c54710c21edc74f89eb056a27ca515c9211d3e26a2000c71d003e005c012897722863c04a0480bf1d1a00043ae8a1b145626cc490861d135128ae4f9916b11ca187446449f3a2d6237a4f4c2d30af215ac325860f292a27a450d802f254d27a6a4a82d31a7225dc94383c5a92a1c745a583c5031628ac4f4860f09c614d4017914293d328ac0c589f305a62d2c50d84c9281227a2515c9f3078a15ac2be84ef1dea1b6c5154ef5a13a525269cc5790ad6477c32644418e3a14c42a785790ad6192c1e1914308823a3478049f3a92a113e3af8ea0878b5254169871d169615e42b583c3089e0f143b2875f0c9606144f991431e0210e474649f38a26286c264807f127e27cc47885211a7214fa510c07f14413a367468a21127e18744f943c5889e525438e8b4b1dea0f1428a95f727ad3bd616985790ad6192c5a584c91dea1434289916f9d96286a77acef50316286a77ac2d3169613241e1930f13d1113ea4a853114361d3c27782d31696132422789e98af215ac32693d71d95113e2bc949507360b4c2b583c3261e482432542d3a92a1c745a585790ae615ac014801f002e15f493d844f02b625dc1d381850cfe08f406b8299160245bc6ee877707021cbc1368363259a06b4aa382d2889f49ec0c692b106f208f4a4a83a524f6286c227871d1696132432a85790ae615ac1e089e9250a10542f992c90176038414c82252412192477a52c98ba60de4138860f0a8e5924348528581c60de411e928493d30de411e83a514361c742b9856b0be227a486280e3250b0394942829893d348244f452b18af215cc33f516f89660c64acb49e993d22772887c0a722dd28ae515910ea54f144445252a58ebe3622227d49524f6286c5a584c90caa15e42b9867f0a3a08f41d2871d00fe1504510885f10c23b941c091850f6e27ac20f844f01820a6494280a702ce0da490489b2a50b15cc2b5801f002e0014073826b04464b3293dc881169549deb258546a4df000c1365227872e418278ad0d521d20fc488043c587860f1423f847d1e29485e9fe8e9ea4270dc412b8166a13b1d7c1bd909c946b01fc51a51eb8a3e148447a4b4b8ae615ac1e08b4b23d548261bd875f076947ae0d389da8bfb43dc86e90790bfa40a25a5c413169610428efc5170c953f960a88fe4a3bb0dac79651d59d32) (ReplayFast.packedGroup 6 0x37c496584c692bb01ac11381f4903b13f41aa835b0a0620746f888f5063649d425f481d86aa0d6c18f881d12a3170c113944e903b038c001881d0012083c0fe8e7c903b0d5427e81830a0613044ae835f06aa0a64021896b011e44f44a885eb07c220724a8c001227a0d7c1aa82990e421c7c38e83e1103a17942c188d793be254401288d6903b0d7c1aa82990e3a2044490881c92d744f438e808307c223c24b3c69f0c95258ea94848492bb25740a3814f1c3d257670481551c7d255e0018213040e39424a7cda908023bea4a1c21303f63a4249fd16b1e0524ee001893f127639ba49fc25304a2378249dc2571b910846001800880ab0d7c1aa829b00060d3413680551e0e084477d83fd1b51084649d893f04a608444ca8e92927f140c27a8485000639449378281185924ee28184f5090a2bbc5e5821124dd01560018e811d9a368472c8ed104a60152108c1fb04223662494c929187e196462149298cd219746b64921933630ba48ec50309fa12f4001835f069a0d542fc869d0d3e0a6c1368ead1d122474490892905022c1c1ea8b0a9253000c73982531e61248600181fb00112476001891d03f6399c7398e7709260a045c9491d95de0f5457a48f58e3e1c742df870491e32d64583802514810746001871f069a1c6c1ad859d03a254a2472c45909b2121246ac10502c50266000827104da02648d948cd847a378c1ce83631c6e00bc037860f078209b2452c001073a08f416383cd26be057cb1c9521005656d4aa4488187365382396c35706920bc2344c21304a239922edc0010166576a2c4cb2506662d122c0c1030bb515f62be8b67099e2d922bec4d3099a2dc22bcc2b1056e2f4a2b9c0010b4636121e0c001012e0012040c0331c6602020c0c01324b905fe00095c123c505be8788fa5085e4322014c0fd223d00969b4912b1cbd007e1639342802f0e2428f91b080030f0400f81871436005c014851d02b63a8438d91430a6e2cbc2a1885f000222ec518936912c5000600f83c102b63a8438d9143030205fc00b8187005214dc0bd802514361474000877510b205ba000c8610f6e217c45d8001233615cc2be8705004a3af45158581053e4ee41ab831f22a90f0676b80168077035c1d1919a8053286c0128001123a120c4bb85150eed007e00f80170052286c26f858913b500a60129286803f009401d818c802f005c00f8025031a05fc29b8a1b162600041e0802909c615ae86e844f889243ca029c449221900a62718fce802f005c2278ea11d7a007c012818d14362474000805310be218445d87b7223e00a44f286891d3e0e8c06b829f047a24a2029c01f2242286a014c369128d005e22780531d423af401480170222007c50d851d123a00944d589c71352134c38a8105083e40047f892c30e5a11a47fe4053889e007c50d891d004a06340ad91430e36014c06b8df512ce28d426983c3872219a49ca401f889e00042bc856b078600ec2a9854f0a92007c8a1871b00a603843528b4b08761942029c0011bf5007e00f879d00a5113e0008881089e00ec2a9854f0a9222941a98756889f22040128001089e1ddc241818c889f286c440802500020634900844f004a26ea440c881004a286c46689ab138e26cc269851f0a86217c43088bb0f6e3b244a788d50582248246ac025000208f447288d511db0e8c9a948e58a3e150c42f80252cb646bc4c948cd9436239428f88cc91cb281c47284d31cf2447a472c105140d237e2988750919b51e42a288610f6e1964a4e89fa8d13281c9b48956889f0cb44d083690e022cbc6088a0d10be218489687b72c3a526c4768a010a2a25da0b7c02513760ccc4c3414587421d5a03fc53526fd00960c58a1b030a113c8f5854510be22ec3448025028a01fc51a88f11d9237a44b341458316286c0c2844f23d6151442f918511761a2401280010e363b940a288f511be3b244669237018224ea0a2c18b1436061422791eb0a8a217c8968689028a397c47241458316286c0c2844f23d6151443087b710be44b4012837900020e5c91b823d119237a4060816f02e647c475b81190672269c4c7816525fa07dc0a280e31b4d239645d896b0cb23e5a227c44f0736418401246898d122394512839b24122882472c689030a23941c9818b1436148401280010a8a217c89688bb02e6030491b936912b924ee32c937a926714e429f4927872a4bf2491c51f1d91244e1c8968a91b73f24ac090ba91930e5c8b04827823e16aa344cea1004a000431e87690d4914fe3af889c878b0e4c6f641ffa09e08547b541a7a00e083c0fe94a481bf0e6c3a94025927600941e180df0876145c75040df814e037c0c58a1b07821474b1687b710c20394726841281bf276c06f85730ad6069c2f890c4834f009406f80e5078610ec69c843c81bf037c0d3818b004a0f0c0ff930f09d107fe30780df03fe039406f81a70992062c50d80252c8a0f0c21d85130a3a14fc43087b72262240449f8a0305830dc4a4d41ff8782431434f8f0081bf0094b228e96804b00941e24057841e0022012c1ff00ae183c00080250d1e48f2012c8db03f207fc01280010c1e209c46480df218a015c1d5856b0782005c4f58bc90d1200240e482232a0e490c4fd83c7219e430483a806305020b0246dc1ff004a000430788271192037c50990c49193))) (q (ReplayFast.packedGroup 6 0x28c61ad800305e203f4179835f0a0e13d438d871d2bde1b642d0876d1e0a10e43518a310caa0f845fc8a632ac20e4c3da8e3b062a2fba518d5dd2a4258ba515c2c7114a1c7c0018f050f3e0bca512c50d2302137c280848694431c4c4014a1f870a0a9c8a34a1b8f6e5272509c9c10f6928361229640940f44bc72f4a038b3a460a500c1150ea927ee230812d098127d637e86f700cd27be2678df693d7029c8a2486d86d621b41d74845a7da21146f649df847a277a4f2c23d2336277e14c914f0ae609aa4eec5350ea1276e1a08dec93a71edc8988e3b22821c9a4e4c75d138f0dfc39d49c1a25a397a4ddc5310a221d5408a875693674dc472f49ab824237ca422c8450f8926a6130826506c5269e2df86bb00cd1e862dd87a11b1d26862988680860f0c1c18190709337407c182900a932b095c0574993a66a10f208ac5c522fa180408a498f80e646da4c3c6010b8e019a4bbc36b056e575a4b5d119060a422213ac52f04e9258e38592450e090276301809d084d00060009136929f0004ade493f800248a249dc0012bd12476000941e9213000495d48fb800255c247ac001299d23c600091e281b3000406c48d780024a8a453c00124d5221600092f090f300048eb481d800249c240dc0011b99025e00080968fb300046c2479f80022422388c00127751b8e0008ef08bbb0004a09458d8002501a2c1c0012821158e000941c89570004a02436180024eb21aac001272d08c6000881a843f000491642198002488a08bc00123d90456000811680cf00042c1402b800200aa02fc37720b901260228e9c80630d6c38e835500be00c40338115043e086402480e30ac5045604a831b0f3d019e10f8219009200c474480e30b5e04540018563263e019c0048ead1e0e3c342c6868d1c59019e00185d3045a0d6c1aa8066843f00c402485d300060d7c1aa822d053208c4744821f1d5908c60248031022a2c3a10fc27f1bf9086601880490ba6000c1168049006204545aa42118a3e4752018c0490ba6000c118823504220d8499585c9043e1c746d78b590e362d5c58392750cd24da47758e731b6a22fc2c691310062213410c43618092174c0018231046a36bc10f821109fa0d5438e835b03a201c40c188f08463087c024823101ca3ab47838003001212ac6ec4231842208c210fc04924ea087a118c7210e3a1c42108c04924ea08442b180490ba6000c10882351b5e2d52108cf130092017c701868704ee000c75680e51bb21a2400441d1a55e0c7c0f7405f8fb208c4024805f1d8e49d40018e67042e163438f871b1dc23b4c92882d503a221e48bd91bd06c21adc23386e30b423ac478b405f8fb208c4024881d042216342ee8ec1042e494443c91bd02ae36847528d9700bd17762c6871f09fa1c742818217265e221446b88fb1dde229c01f858d0e3e1c6c8bd91bd06c21adc0d4846705aa1b8c2d085dd1dcd235e2c6871b1b4a36e4769925105aa21e48bd836108ce194a442c2170b1a1c7c27e871d0a06235c44288a790f22e3c4538ef2910b4b4470b8885029e38e246bc21725a24cbc2c684f50e36140c2d68ed324a20b5443c8877241a3d4446b836f1c4d235e71e888581e2010c442481da4ea08c23ecc04904623bec1fa92751dbd17761298ea8846301242ee894f009204542e980030bba08c45aa45dd800601242e9822d022a0d341ad881d0bba517c17887d916760ccc58c45dd80920d541ad831b0006174c116811509fa1c7428185dd09822e1c59a8b750de23c3240ec0030092174c1168115069a0d6c0c288d728be0bc440e88110fb22c6246bc0030ba608b408a84fd06aa1c741ad8503063617742608b75170e292c0938b348bbb13f438e85031c62177240ec4f50e36140c1b7c4870ca5074616f8f1c80ab01540e88ba10c322e920e8c6230c36321202acc891752187465540499dfe3c4c00187210e3e1c6c1b781d12a520124701869f103a3ab402a88d700120b7c78448d780060d7c1a6826d127e2baa40ec0012b8a51d202ac003041e086c6ca40498e363c4c38e804900aa17ac0c4c76f03161db202ac71b0e3e0744a9480490b3617e434e8ead031249d402a418980060d7c1a6826d0e3e13f438e85031bf220744538ead03123b8472e8ec126723bba0c4c0030312235c6ca81571ccd235e129820f15dd207602a8eac8093000400187210e3e01220e8c00100061c8438f834d06b60bccaf781d10093207472185830b86377c2e185bf1bf2179448e80491b4920762ba96149023000c4088e7505c2382a408c2df24291c362cd896687c3000c49d8e551b9e096475c436f9dfe3c4c1af8355103a0dbc2e182272656038c14f869d10210dbe789881d12d60d3438f835509ea1c6c38e835b0a061c3418e86e7012a23d409a88d70d3a463c40895ef12c603041f0836f1d7634ca1b7cab715020dbc55848d79e2620744b5870d06b60d5418e88f5026a02542df835f01ca1c7414d897707c2235a4bbc00106be0d34001826b0e421c7c2c1859b07c23ab449d8bce8e1b13f42818df112ee1c3498284bd030a04f24bbc7210e3e1c6c38e8977000201a4047818b030e1dbc09c85e50bd6574a4bbc18724bd25ae001834d09ea0d6c281855303a213a4179848d00861b7a40ecf1309fa0d5427a835b0a062074949855303a213a4246895d0636) (q (ReplayFast.packedGroup 6 0x15b40cc8015003a009c0ce95c5011a00c44ab88af021e2334575924d07022c1c927813b0966122a4abc19d06fa23344ab4c2f874a0d8a48fc0e104d523e63a488f900460cdc48f4c2d9bae0a0c9e945b38af615b40cd819704d616ccafd4bd3806e376c90349b19362234c4e1852d26da4f525e5c63d2bf52f2628f93fc92970da4988430b833241cc81090bf11b60c2c4a54b8f9362253432d89c296e3196ca104b65833a065c1be82f096b30ccc4c24b4b8f6e21844f748c991921d2459dc337122124de1cf94b49193289c464856d002a009c2bf893712e6289a597c7611bb92cb629493b892f31b044bc49378dba043c89a8936960f24dc513497386fa2cb2464cb07030e009c00e813b075625cc46488ae92e7009c00e813b033257644ab493792e624dc06d4b2d833a065c4a14b078aea15fc3828b0712ad2c4ea958170960f06645838320942f14c450b4a318a624f8a516d12d1176267250bc7611c39275e29091f0927b056c49e499d9bae53c49e9499b8a2e591a4c0c52f09b215524bcc0fd226925b6142828320d5259e0cc819b07462cb249ec71d074e454249bc105020625e23a4c7492b8a02344eb4749804624dcae280e301ca55740cc819b033a259c4db8749030e05e414c893d063a255a49ec5750ada0fb42f88199032e257c15388e9142e135c8268f9d1f8e09648428699216123a625984e68e930464ae2801d01c606640cd8027033a04ec09c8de311d20c7437387010e9123a61d088e9127a0a9c4af493d945a0e0c49e496792ce26dc0cc832112ad259eae280e30332066c0ce86e712ce378c18d88c90e020e7c3a4ca2d11d21d244af4967936e255e196899c927b57aca8448af946225b41998990860f0c1c4cd4023832e008c1a288af033a0bc407e82f30d8224f406d8a26922b15b4ae2955d0aea245249ec8af032e008c1a2819d05e20bcc36b8015004e0442492c199032e59fc8284915811a17c2457c023072a267419489848f17195446d828305023f0a2a6c239115d01fea3e87b4804715340118027002a043c2b6857f0e361b74408898480471e2c2a6834d0e3615ec2b6819d032e008cae283b505e60bc44b386c101fa03941f080db1279008e3c5854d0a0e0d3427a871b0af615b40ce819700460ed41788967122a3ab403f8439041e0f846e489251cde10bc72c478baaba15343c5834d0e3624560ce8197122a250e17988ff05e11e2e0cc81970f163ad472a82011cf91e2e0cc819712ae250c735454d802a066c00e819d004615341bd836309ee00bc002860f017e1cfcb2289810f1606640cb8ea3045e24424c0c5750ada17cc983808d2b89153649b89810a9a1e2e0cd801d033a39a41b1454d876626043c580e5032e2c4c2a68f9f1627065c12c825720a1260658995c512220ddc4c04b13876a066c0ce83b306c6065c0cc8ea3162525ce4b989848f1700bc3c59150965b035c14c49fda082081c832478b86ee1e2c4c0c335130925ce36389fc8f172c4c4888377144e1e2c467d52312011e2e4c4808d030a062c4b988cf1302135c290878b12012c4e0cc819704562442583c199003a009c0ce813b297e04fa575c199033a412a55bc15720052ac67a08ff307e63fc2520c5111c3a18ec9d34a35856e448a518c329065a25c2464c575033215fc0ce831b06420e84382460d8eea45f2279c62909e61d5c27784fb22fa0d2430644f3868a0d448be84f30c1922ce43c91d2901b1bf44ee47d98cea1d62328c5c1257917f686485fd101a3dea2cbc1db2391025e0ae815f00561e74a0a407f808e10e405f4071872e0ddc11e807f00e20d64b1c82f1012e5264070859680e308f43288071072e0ddc8a8935f00fe039407083610b2f0a6403a85058a0a3d2c0a88fe28a0b051c0a58f4087970a7c3ec829880e319441e68397227608f41bb914504d606e4038891d01a24c32038c377047a0e5c929807101aa277a038d23700e2232203fc23d0ca20ddc1cb807f25e658e41b1407f872e08f403f912706ee19441728363012e52640d682ef278213fc27b850502b657ec45281bb008e4d7c40d824b076a09dc070818b053204442e4800700ea12142cb84db098e17dc3a583cb0eda1a1c5188dff116528c651a8a409167366c9728dac8b2f001c1cb8377076a139c20a869d291501fe328860f005e0f341338047072e4d7c11e8a310aca190c2cd80e10532165c55887e5289e001c03a841703fe062c0c2811110f6290455b807f146921ee4598f73121621ec7b74ab7965a29045a8919d169d2ac6518859b1561165e11e839706ee28c407082990b3615942c286510c1e00bc1e6804726be206c1da869b04ce195412582d504ee165c558c0e51e15165e2a984c90756513c003841503fe165c15c87f1237a069400445978b2e2d4c93b8b5083ff3d4c0ff821704423d3a51acb592a7a2d5a518c3970ca2183c017823d06ee494c023935f1036180410c80e10419036614f94e301b119461bb835b00060bc41cb83b500621c841af871f0e361c740c58185146228d4086810b0eda2ac43288ab707c22baca7186a30bc6019a575c0030e421c7c10c86e30d3a08b40d388f8956f038440d821905311946390835f0a0e13d438d86510d36206c21d4ab180060d7c782826b0d36206a51ac39706ee0ed40c5818514620d6c0018d8d05e5) (ReplayFast.packedGroup 6 0x22aa487c5110e7d23f6b0594808d873ea436146c79946356c3638d7883fb07f4107906a91f719a418a48f59c82134c73c48f18c7e45b2464cf6d041241ca459c243014922960aa8f3e90f3035c14e486d8c3221b23a4c22316791c462d0860300cd005600a8c428dc7005458d453f802a14fa36ec01511f919f600a890e8bbb005448f45db802a22ca2d9c015130d163600a89f4822b005408a4583802a16ca2bfc0151149026600a80988af700542ed417f802a05fa000c015000115d600a894e8adb005449d4563802a482a2acc01511f512ae00a88f4888700544784399802a21e21b0c015135d0d5600a87108617005437142e3802a1772149c0150b1909a600a8582846300542b1419d802a12aa0cdc01506c1066600a8354832f00541184117802a045a033c01500cd00ae00a802a82fb26a40e2402385261cea00ec60f26f900562ba856d033200540cb81a703f200742f9869f002a066c0cb8337066a26dc4c29127004505e698785012331007600a8199032e0074101820f2091009e0a481531e91007649280158886232400e89110e9215ec2ba819b0afe06740c6815b12ce0e6400a8269070209f449e839f02f205f433e87070615005600e8399002a3fbc6ef819720a215b42bf86dd05c6261200ac015004e377c0874399919206342ac815b119224443a4819b033a09a41cc827c8ab323243bb89110e9206640cb822d04561a7c49742e385c642f2221c9110332065c2218558919324443a488c904d224526f0c52f232923260c588c9136d377e488819b0e9245140cc8197088500764888749049600722acc19b032e15640114ddb86fe1b82503ca07238d376630d91329b9f032cad64dcd8cba3aba6e5c35309fe1d5a6e4c0ad266e3a7a5e9c09317a536f60fe908a9b73143426f85549b5f22ec896852d1b5e05c26dac37d248936be9d187449b5b116426c84c09b531a9c30086a89b4b06e448e4da180d601142d2905686270c4c18683629b3b03ac02c87789b370b349ec4d999b7a094c7144d9589f613e48fa943f2331363e3609340969716742cd87369687004c007813e967b011496d4b23870e593258dc15d06c258e2515cb4b1d6d27963da88af828e0592131c39d282a08f414c81e713ca34e4131963906c60de48cd8a2b1bc61622131c23d1bc60e74a0a8c432336195414c81e71a72029c4f2836102ba0d8c1b28379115e3cd458d826314563a6cab787b5117e2c8c294852b0a3a293c0c38b7e96472c8c5a4833316512c8e1ce953f0e861d1c3738389063e04ac51f4b1b968e2e240b3838928fd22be1ce9415047a0a640f389e51a720d840ae836306f202ec053919b1456310c6f18b3d115e2cf49e68b230c322c6a591c33316452cf65a18b47167a363630c93cc9b0b29245268a430c32416c3944d39873a1c7c38e919b0e4208f414c8219137618e48ae49e5873a0d1c16682cf06c22792621c39d047a0a640f3871b0702310c1b0815d2a89310e1c0871b073a08f4b1c91cb13c928ae1be8a2a97970da48f34b8f873a0d5c16783ca96370ccc58d46c38d863e6a5b2c64707ce4c4c1374b598742535a4c4c2a7131126a600189a894831d9c5204b3b82b6511a485c3fd12151ea615492988b5316a43d44b0780063b3a4c0c50d130113ce3ad84f2934f06744d34aeb8d32563213ac4d904e927ee29b89fa8fb30e943ec4a27872a4722472c50d11c9280602386de92bb103c4ae49f18a2e58fa4e1c5992ce927062ce924e910b0d4444249bd80064b6204ec437013901262cf804893770d3478249b18c6647024d7c71b285926462898e2a93130e149f5497386b2578a4b8c34f2c0925962cd942292bf0054a87495b859652ca4abc59b1b9525361c09496910b0d7c442491f8a6a476450689f4921f14d44fa875491fb14d429fc37b073614fa47cc2cf0d7d14fe3af8a010a7d234e3ad9426915f0ccc593479188ba121a3c5c9c110bd16ce3ae89ba85af0e04323937284d30e045e5420d817650ba00ec8f90af615d40cc819b033a065c106801d06f257ec135860f005e0b5c134863d04fa19f41d8895f01c209e63c58fdf04fe4232134c26906f257ec307819b032e09ac05393cd04f10b5e0cd819d0e3a0e6c1b142798336065c1bc826b014e09e40b180fd16c909a6134898906da066c0cb837904d6029c0b382798f7620bc0cd819706f209ac05d89f1014e57ec307843484d3066c0cb837904d6029cafd860f2799007647c819b032e00748938b59136d007610688f90336065c00e8269068a09ac13c80e505ae0abc15595c5121d0b5e4ad82b72b8a23f213cc19b032e09ac053860f0c7a4f3451342698c1e00bc0cd819d04fa09a413c427d8e3655e213cc5b306fa2d62134c60f0336065c31e826912ca4f3448080a7116e09ac3c8837d1d6e2612134c63d144e0e141b4860f0332065c3898901115a22dc3c889731c76261416b82dd0ffe09e413e90490d36411a00ec60f041a23e445780a7003a4f344de401d84d2183c017819b033a1c6c31e83630706038400e88d3030e24f44d78b8f062a270a00ec19b033a1c6c1b18383129a00740138169031a247c4d883a10eba264409c8fba923f032c4a648af8c1e23e40cd819704d60e041be89bd119e25c2106c8af11f206640cd8197136e0de448f820c915f23e459d89670756)))) (q (q (ReplayFast.packedGroup 6 0x27744068360822b04542d984bc93b714d41a2834b0eae506433e49d98a6a116428a871b0e6e45f43698345069619f4a0b875688070eac0b48403031927364e689d182d2100c80289b90ebe272a4e6c83f0a4227141dc49cb933228ba4e2c835107d26be4d788e3107d26be41f882b06823d945054999907e0efc1de940f1a5d265e1cc8140931b17a435449878a2a045c39b4765877e0ef43b2497986f61d7c39d496987421be43ac495988be4b4a1b0c71d0eae372c1a283610a16180c8be44f38cda13ca427d20108b214e4580884f0981255638087d892a7035c58042898cba0e3c14449418a6e0b8c0c1492b848208fc9a548f38e960452477d66f0875238e2678a0a91c304649bf483589a627fa419d121106620d246ec6c11e3d23663b489e891a31a8c39586a6919719c440648c78a6a11641d382e32402060cac1884f898e136c98f484b874e1c04a22483f8806286241ac3bb077a1474225482b877e0ef429092c2904b377425984bb21d9201606980cf00550ee61dc83bf077a3b6c96147cb8c8e4b7229fc5150a7d1ee633a95668807100c0c589b88ecb47ec71d4733a8e217c22afd1310f6e38ec4bc88128ab71d9c42c44ed8a5e36b2218c2c71a7d101615783ae8807100c4f68405145e10c40c389e3142e23ac51488dd143910162028431899213b44ec81870aa623ac2af8981109d101620184ed13b2061c475855f080a14bc2ad84311439158636b83e68abf282c41a892a880b14b438a83bf077a20f420287b52939156e4f68a290ece3872218c52907760ef43e54403900a28740c384030a621d849ed89db086226042ad855f09aa213a2afc955130e23822adc4ed139623644a98a13293910c62768431030e157c2ad89cb099a27322afc7650806278c4cb884b11dd156e26a84d113ed10c620185310ec21d942868554880728bc4028a1d0f721d94201876710b2061c4ac8998880b0dac1de83bf0e2a20ec45b87270712200c3e185610ab637b4199855f0e661b2a201c187100a13b41dc83bf07760ef420289d11446238c38a83890a52271441e8825029e052c2014405830e0ee41df83bd080a23cc51983870a561c4c4c38dd5107e25a43df882f1d3e3adc74d8431131a2502202c4ed0e2a0e244d787b50a52101446c89c50867051c88f44058a5226bc41588250f6a0ee41de84310866183c0538715077e0ef441d880311861f0c2028e9f06664da446388d125be232a202cdd701820ee41dd93d30caa1a8c07385d300fa10124d7c715077e0ef4294883c906b134450547b9830e1ee438a8389109e20d4470852d077e0ef441e89c50f6a052488f483589da26bc2968834935f135446c483586d21c541df83bd107a1ed4a4d47b9940a1ee427684d513c11d9641a8765135e2844264892b030e23ca4edc385070e232a4d7c8350992282c49589af0aa613b41dc83bb11d6431c7418b2e935f201426488351412061c49588e291df283c49588ee906b136441a476593b61d9441ac4c9109d1d9626c8764900b276c0b48429100a154c29588349257149c4d791e12c3920d64ed8369070e0efc1dd83bd1e22200c41f8809106a20bc1d7892b0895261e0658986900b201451489e30a56279438a8a2e931b029c9e4898c93cb0da41c383bf077a20f44f289c493cf0e942c14805900a237646e871306d60e1c1df83bb077a14ac41d8803101620d41d7868b089523761df83bd0a564e92402c3b9077a201446e44ed89da276e0c388ea93330ccc46849978f722382492c1350e02560a427c9ff0f730ee41df81050f72527241bc9250d824a74b37860f112247d2276c4ed109e278c41b498787760ef4295913902e520de41b8a2e92fb44740334837909e13b441b89598a221554297876492570ee41de868b086120de27687670a5a1c541df83bd100627d450e47cbaa36196441b478f8f1e112a3b2ca0b0a5a0e4c38a8121138913b627687cb0eca213c514884b0a1a15542988a110242146438989c5070e276a425c713077e0ef442589f71c821ed4295883c909727fc29383bf077a1334510884a8f9713b45148713077e0ef429687cb024224ac58d89f6925713b43e5811f024226642968765109e28a42868555130e256427f84fd0e260efc1de8375107a1ed475b8d9512fa279c1e68e9f12551f2e296839314521c4c4e244ed8eca213c4c08a290a561c4c1df83bd107a13b43da87cb23e2265c25c8b3d140a38eca84814921f12cf638983bf077a2c6e41e87b51c81265e7208996938b0efc1de84ed134b1f2c0b84765945214ac3b28713077e0ef41ba883d10061ed445687c31c763adc39391f10d8226940a3950902e20e1c4e249a581fa051ca84898d1e3e26923b2c713077e0ef43b283870a5620f440187b50f8638ec0a381708ecb1d944dc484b909626ba4fec60f22d9157e1c385610abe22fc3e1874524fa05c24fac8bf2769276e0c589c4936f186448048058c322012427c4dd136e282c2648527135e213c3e589db125d26de26e852b1096132450589af877e0eec090849e930f0ef44c2852b077e28824c2c7c31cbd260e1bb922492cf260c4fe494f8da2019a104cf8d0412422a198c3310b1124f689688bb185924ee1638f1a925f0ef41df8802924b144c06d881301fa22dca2e9148923f18bc033491586520cb4638491180e6) (q (ReplayFast.packedGroup 6 0x275c5814ec388b23b0a782c4d316d53c0e2cd95389dff0f742df84c29df713bc94444199eb2222420c4e5586023952779c53528713bc60a59028844308741108f669ddf043c28243eb87d650346e182330b7e3932776c23f01493bae02184869cab395433f4ee780d201b49bf4ee58a6a4884770c23328e23932769c45f1da530ce0d68d6c87d70fac6194edb88123b6a76fd27518653b6e20596009db309c435e86489d4b051c7d74d9b825e366a0d8c26f04e206b40d88357043e3a9407d4ed7a34a3932619cc331c993b4e37d88f89c9b08cc726822a8133087c04c4ed199ce596c571436f86de12224b3c53510ea0fac92b420192ce41348368201215d3b3e2b381c69d5f57c410d8eae841742bc105906c9d9b428485183fb2121140e1b185032b0e1302765c5a11d6936f66de820b042e41226decdbd20d13b2611e8379271645b2763c7c112012296ad1815711493b062b292949d7b3da40a78f488d1f1a3c91e4eb9872e08f41bc916d0d7a205c324468f8d1e43ec34691028d1f1a2c34790fc9d6b4d1c1374eb1835a4bb48a24da98d4e36a43424eaf84063d6a754c2031ec11af613885a304d5140e28186bd06c53a9622f86bd2702019a084cc09021230ea200c40107f63dc2751d4d305de46621ebc3d712193a8629a93da9d3b14d4318864311ae16348ec4e9789e23cda749cf8909e6232c0ce4e91a4be47e2746c4590eee1b5c28a84849d130df48a54e818bd2104273ed4a92c1939e62e585bf083127762c689dc9cef042c8cc4e698e9639a273ac6d929a539ce22c84bd00ee49ca737c5c1098534ee0828d3a9cd7145c2b64e6993621632226c51d083e1132733c4430bb9399638083209cc7535447f94ea92ab14d44aa4e4d8b3e17c2257c4af1c9939760ae94c69cb30da44574a0b941602d40154303860641e272ac24104e130be38e823d185d394693a90789c9b480498f8b009c87235c40d4e3d8c0e55ca714ce291c7938fe9c084269c7b245465e4e399c961d5a714c9151c5138ce09b812f005538c60d691269c5b270c0044e2b955a397c6134e2986663182713c32d19cd387e1968c18917b22f47054e17874e18b431c858d0cfa1a6c9004e0b858e0c926fdc6450c66019a505cdfb005521f638186fb10f9082650582089c134e7c25f4e0387ba179c2084473800651921fcd3f308e60fe48604dff865a0ccc6324dfda1f240cc0a68f869bf7087c8314df9905632aa35fc45f0d7d37de0108461269537d632186e09be7134c6b14df1866632c26efc2cd04f915de21385770ade1c1a6ecc835181507c69cd81f1110137261ef84129b5b09ac137859b26893676213936a963f14f458f4d959d6e326a6b6c72d27060bda69fc1ad228a09bc39592ec991b0e646c34c43ab3a359a616c30b0d49300e26f8412967b03dc14c4b2f8c8618c40334b1fab3a138c85c4b1b8cba4dea519cd0f2bda32da517cd6d26ce33520fbc1f70d765392514c5691f7927964f28c3e9447258c1ab968094431d8c9ed4a1d8f06214a50cc54522ea216a508c7b72251283e3e08e5e94170884a7b4a0986fa258a502c4df253927fe1998c9a93ef163c4fac6cb113221424f6c71f2395215635686f58dea215442849e5a6d235b208ac1151b39003608a800c8f0f04543c34779822a1de2429c11510a5214608a88508ef704543bd4783822a1e0a3bfc1150efd27861968cd693b7076c6f180e30465276629589d89377397c62040d98206041464640bd8746056c31f837d047a3bf496f9253137602f4185935f01b127661c5811f13a30414b2949cd8822172c9024733a1de43c42cd8732939708f41d1815b0e3a14e43ec867528520d8c8b086bb03ee1c2a4e2c33706662c7a2dbc6650e8616dc22549bfa6be0f3409f49b986e637624d7cbe51c3634f24b1d25312c5268e75b8c98933f3adc62d499982321b9c4938c029317047c66b4961aa7e217a4a1c9272c36289a49cc8bb28691f1e29587c6925f188c6e447c78cba032c72f87c726f523ae1be81ad058e250a41fc23d2ace378c32a80c126f503de07b883e91c70e243dec36726d20a9c3de401d842200749ca48af855e0e148f4483f80ea04fa41dc5c50e36392cb4082c729d920d6334947890670dd41db96090d1651e2415c65928f1030e02c80c308071edc89884028f470e3c06595aa880704541ba8e3b02ce3cb407580350f450efe72283ba877b1ed4456921312010eee3e188bf0e8a54241dcc6e70232249a00fc395003d0d86289857b229104561dd836113720ee426489cb022a20fc41a8925065a267a1ddc83f11c60ee61b089b9022a272c1d3883f077e0eec1de851d25860ee4201871314521d6c50e8833055e0ad432a919712c224e4060919a8ecb163446343b9877220fa201c369107e0efc1de92c30682479a08ac11511d50d8608a818511d5045641f8521022a0d843b2882b0a861c4c1a0885f10c256fc89687b70232100c4df81211d6e47c4507898b1346203638089268ecb271408a87650e2628a23b2c115077a0efc41f8521107622dc3b2880d0d82204c5144765907e148408a80fd0eca28a2406c4c909150d8608a883f0a4226645198713125e57ca08ac83f0a420454415854306820cf443095bf0f6e22ba08ac9af139a116428a84c913a2272c29a89d92836276c39d86cd022a) (ReplayFast.packedGroup 6 0x144c4774f378e2637520bec5a302f912be3b18f3688e712c425742eb85d611ca827c37d276d400e28e968486630eac1984983872a260a6d0c3670bbd088e1118da0861b0c34ac24fdf870246327e3c23d1bc5165e1ce8596812f0d4c04b457f86fa15fa536c385070e29b27b0c385070e29da39cc75b09e60dfc749819d09e21ce431a82930b1a4b4a749c37f033a1cea3c5c5210f16150242ac6130c3e2152746ca77086714841c3854510be218489687b7086605c250ec8130d5a3a6c48080ab0152184c30f8a1c9c2f0cb46634d518a3a47a2326c64d250d352611f8241084d33de1968aa099173adc53f4bd7835a47240f18f96978b2fe470d8d4e96c7353450f8bf6922f33dc6908bc5122b147c90b48539fae420413f90ac909f04144a547fd8cfa352a3b2ce9f1d6e2e7a326c64d122a1d943fe8c350a3a213c2a2885f10d622ec3c993690cfa2f5a427c51d0a8a217c43088bb26d20cdc1998d5116c6322c0d6956e8ffb1d9461a87650c9a24543fe851d1a9a0dac1c291e9054e2f523fec7650c9a245428e854510c244c419b83330ffa55f43079619190d1ff68238c8916c20da40d688af1fbe35223b2c9150c9a12443b2884f1ba614742a2886122621edc42f91851176107c74f911f293a2e6c5cc891701fe51e4b39940f0b6e55f432f86b10ffa214a6e9c38506d2147441a91e9054e2fe2427c765109e14742a2886122621edc42f841f0922447ca4e8eb701fe3144389957d287620f430f8dd2909f147441a854510c237c47098d828ecb1d944278369070a14742a291e910be0a9c8c28fc71a970cb45da4c5f865a317a69dc32d19c51d9628e854510be46147e38e1f0a3a151442f91851f8e21843db90470a7a0ccc6a5837d1a761d943bb90029a770ccc6a58337208e413469d8f069a970cb46304d3b9c2e50c233ec3851d25193632689150cfa30d469d8369070a14742a291e910be0a9c45d936917ad34ee19983690a3a1514457885f10c222ec3db9369223e322c6a58f5d1a7519f632689150cfa3a34427c51d0a8a21843db884e9d1b20d47464e93854e5312746ca1f17f119f632689150a3a151443087b70cfa3a3431e83810e3614dc0ad90d7293a029c138823f0482109c7b08c3a9d1b18f428e854510c21edc41a90d7014e0cdc5c394311be119f628e854510c21edc29e87750cfa52743d5ceb718762164604467d8a3a151443087b7106a37c442c904c8c9b193428e83a7122a1eac3ad84f3097219f23d5cc351cb2351a139cddd0dee1bf424183a702b60e048238e93129a2cbc39c82a10a2a1824985938105ce09ca326c51d0a8a21843db87ab0c9a213e74f8b968c9b1eac28e854510be46147e388610f6e0e9c326875b09e619f633e8635204238a2326c915209a145432695071c51193622c815b11421b1430184270cfe19340679201283612cc58047ab8a3a151442f91851f8e24544278e291d2614742a2885f230a3f1c43187b310c220b43db853d0f56527461d484f922a14742a2885f230a3f1c74988630f66218441687b70a7a413471487ab88b2056c28a88a1129a092c91c841f074e1c6c29b95070dae3a3430786030c861cbc264939d0b1a08fc900884f12b209f4246865505fe046499480fd0896056400481a707e61eaa826c369293a22bc6af4e93a08e0e9c3ad84f31fbe3e242d2867c922b33d46138e93122a347470d8bc2a09721843db95c6922b147448a85451423217c45d8925a6d2347a48ace93200e411c50884c92b4e249465e87651229284674990070a3a150442f91851f8e38a482387651421411e1d380b7016203844a0476586fa385c7ef8271037206ec11f82410ec93f1e29b9439295e19547e34a119d260df42a088611c2e411c5088d02a08f150443087b72083390468e50078a3a151443091311a3a26dc68b4e9399ea309c74988fb1a3d3a4e7499006a0430dfc36a87389d271d6c1d384f30cfa18d46ee86fd130e569c28e854110c21edcae38eb71d2631c2634c10518d1401e68b851d0a8a218c3d98865111e218441687b710be461420f83a70a6e14f432e937b0896030458094af02324884ae38cbd1d6e31c480395070c1e4e7434883f110b23a3426d8ceca00f569c680810502b20cbc03e93ab16891a4e30e869291f70e4447d50039bba120c37e8e549fbf385c13748538c3e214a7e4c19b04e114ce29993689f8f03047a9469385521a4a123c425048d3f0e09a8701109d3ef632c84409f3f44c47cf4fbb8b8212f243ec379058e260c9c0821f026e21f497e4fa9808a010c39694549d530dd4b4a48c99192086c7544f9fa70e2842767c3790a6a07c4a1c87010b924cac0f98f970cfe249c0078ece9f3b196c7244ee18a6a3b827cbcf310cfd3e367db901504fe40322aecfeb1f5e3fdc7f4855d1ff53cde3368f3691b719746c0427984f2236a7b9cc4d0cd236027b7c40719613dae26b8c309ec3116428a850a9dff3bfc2f94f538a3a4dea7a8c21f04d53d3e2f580669e93168417c4f419d6e2c9279bc39b0cf93cc612092f69e3b14f4a0684bd02321324adf4f1ba3e23062150c6811c960a8255cd17d0e721454a004ab38a6a1d2c2634a9595662ae454a938c8e5f1cbc318934a9e2f01bc8d14f1182aa3d02786c701144d228638e88a09e13134c6664f07970a39045b54b039472))) (q (ReplayFast.packedGroup 6 0x1db43a586550a8e2184898839b0d2e01543fd85351d9e222478e88748ff7151c4309131064204a418e8119026e04bc1a395e110ea0fac0cd826b1d5e5504138469787363c3497e855d8b924caa1f5ca4d136e29220f9c53d001a1db432681b11de607c42fc854710c21edc42f912d03e63d040d38f592a821a3c84241f387d614f4006876d0c9a0e6c29a87590dfa1bdc0d88ef303e217e4019854710c244c4018837703e63a0c259896501c603947c68697011e00643fd824b1606051c2ae4b03ac724bcc71f847e8ff7151c43087b70c9e1a3c85887fa8d2f3ea402284770d2d25968f780311d5e1a5c39980e12c7225941ab8d49127e11fca604965ac7209ac17585048e67039c03d819a8d2f193c3478af910b62e0a305c6d9021a539a1f5c53d001a1db432681b11de607c4170c5f90a8e217c896905d16060b84851820320f50b862ea8c30836319340c2864d0066116429e800d0eda00c439981b107d6182c29e876d0e96151c43187b310c244c41cd85351c5a2acc78e81191dca300403e881302b20b84546460b8c9a00c429e800d0eda00cc0d883eb0e96195439984590a6a38b45598f1d026e04bc43a8379033639542b2856f0b921924094827087d71d2c22c839b0a6a0ddc716860a83630fac29e800d0eda19341cd85350eb21ccc0f984b30dfa3bcc0198031180e020c91d83b301c603947ea8f8d000a1a5c0d889650c92180c23f896d1d4906c600282710362352423f46978c9e151c43087b710be44b434b85d30d1e397c3fd4c079dae006c0078eee87d714f4006876d0c9a0e6c29a87590e6607cc25986fd1de600cc1bb91ef07d6020c0438c070056193c123858d036a51342e986968e67193401984590a8e2184898853d001a1db41cd8535006201541bb8e2d0e661d2c305cab3097a255c772808301ca51dc8d091a3000a008482782f506c611f4305824892af0ddc1cd8bd7026e3c3416381e30cfe1824922815f2bba0012399c64d0a7a00343b6839b0a8e2184898805506ee00cc29a8ef30eb21bf439984b323de3b2c1f5c3eb12ad3b2e779854710c21edc0418c070136596c53b49579dae039cb138f0b12ae17ea399c733214138b676f8083269e1df444046938a8e2194447965b19c61a4c5da4dc3810e039a603c1ad033650c47658eb08e6714d477990f320ba1a2c34687329803101c54748758a8e219444788610f6e1fec349840714a506c6b1c826f035e06c234bc54710ca223c43087b710ea1fec5c686970552298a5c6c6190c3a299243ac54710ca223c1c7965b1b82338c43a869105061a5a43ac6190c3a2eda04dce9f171901562038c0b136e301a019c00d0c9a061401985f90a7a13a42a388610f6e43bc850821d1e0d00ce326853d09d2151c42f912d001a1db41cd83ab00660de485080550136194c08990f51fea0b8472f8a8c83e7428429a8ef30eb243cc83282811b8641e204dc1ad01363cc47cb85652b6219246e3409b8a6a3bcc3ac9065289a03846d64055849607e429e84e905721fc48de805502263fd408284071801015612582d5035a38b486440338c9a14f4274800d0eda00c432780330136194c089864f21e243d47fa82e100a9026e274839b0a6a3bdc0b780e101ca589c8328ee110ea026c4c14033801a193c29e854710c21edc019405f880e3a7c5c5403389d243c40b790c9014e4d6430e81f2801b00cc006805f105b425447d8f6a801b0034326908b0066017c2a388610f6e217c89687690a7a061487c84e91e720f0c72f905a801b1934845803300be1da40c2908d030a151c430882d10be22ec3b4837b09221c5428f90bd08ce1454795917d0c1e107c21a939d0072251485f83930e8a56acadf92c30d62024c063811b001942fe2038a68928b101c4a250bd8a7a13a487c50b1acb6338a490cf6b212a0e4418a84d7124126a6179860f005e26a20dec19b165e09c41378241043e06f40334f1d871e3c72857ce9f17710ee62a3885f117644b453a905d080e54243a283b9180d422e02f908b0c9942962f186a6a0b73a7c5334da994ee244c56e4b9b8a3e151443087b70ff6244c90b8a508ff73a7c53047ab94f62e6c29092168f430674969400d8ff600320f9c8d5172100ce02f864d20b60614845803309a614742a2885f10c244b43db81f30f421eaa537ceb718111e8645d936883e7314c72f8ae480671934856818507da017c248854721f2217c43084db11761edc6d48a6f0caa1a94353863d081e10242f785e31f0e43a486a80330f424204b1d81f32137589c0734a6fa72a4f4c19c8391293629ba6d4c54710c21edc42f9185225a43e4856908d1b52195414082830d4e42047eb85ef2c75423660e89e9080e30326d4d10d1ea6397c0608ac910a623542e480a71b52103c073508b830a41c282dc05f0c9a416c3b490718a3a151442f912d11764214838908b14ee4f4c629508b92261f1c572508595ba397c62650718cba41a4836ce5b18a541a632c8a7aa0cb43cc85082831f9d307660e965b14f53f56853907f04fe3f5282eca752cb6305a02fc64d0a6a14fc02f875f0a7a13a4174d5b921f1017e32685350ebe0e6c3aa86f7113a171482e85350ebe0e6c3aa86f70dba13dc44e85c50a7e0dec38d82a10602159c304965d0dc20d8c17382e900bd417625782931319416e0c2864ca0a3) (q (ReplayFast.packedGroup 6 0x22ecab087b723e254243a2823d1d6e3a7c08c86e71292249c72d8bb29293396c5d249458a42151243ac00d05b621d4572851f113a24862a288610f6e3a7c53148e19d6e3a7c529489d8a3e151443087b71d6e01c45464875801a0b6c077852110ea22742a2885f10c244b43db91f1215e3a7c3fd88d917f5227600680ef05b621d4290839711c244b4ab0889d23e20d242a288610f6e3a7c5db88fb8ed2549a470c52122ed2276a9f800c90eb14841cb823d0a8a217cab0882d90c21edc75b882d00e21e52416c82d00e232ca416c01501c23f7a3fdceb71d3e2eaa3f4c11f07162c4a3cac85f10c244b43db91f11d6e3192077c00d01de1fa470d83090a42298a357c51d0f290c2670d83752d2a2fca077c00d01de0b6e29a8a2081df00341cb84910fd22f1447a851f0e26107c2a28a1910be2184531912d11761edc898940f06ea0c241c995612a121d140b288130d5e03bc22b823702920b6a3f4c51d06f21e562a2915910c11e2e32e82a913711a5e1cd90608d2733a43498bf884bb3a7c056825c84bf0dcc31187131d3e02b43da87bb28f61ffc3f4825e8d2754748f8464d8f6e0b0227cceb7174110b68bc82c087d71b6424543b99a9e461c25c8cc6801b00341dc8c3487873adc5ff43b98c9a061400687a315810ede3b184b886ab134c5ee430d98a2216c5cb403395ce216c533401d89a630ea006c033003a0034326818506190d0642f91851ea50c3656e8ae30c3214741db42bf98020dd47968adc80671e8c290854510be44b400e8033061a1324290854510be0afc29a8ef30e0219548c2912d083e112c1e984bd0986114408c883d068205c215fc16920e100ce3d185210a8a2184898801d001a00cc076c4f902d226dc82e40338c9a003400e87a3006614842a28861226203b43808ef30c9a01544ab869681db1c044938054806714f43b68c5313d203b200ec033001a193415f801d10e90afe326800d006600741aa88fb030a0afc26495af15ca116429a839b0ec6383425789670bd2214c071841a857f0e540c28ae50a6a1d8c15f43558786193215fc7010ea900763d185210a8a217c896801d18a61d8c25c830c803b007426487a30a42151442f88bb225a54243a281190dce130c15f830d8a423c6a15fc85f117644b4a84811927a6195443087b71d3e0afc353840d1bf90afe1ca88bb0e8a1b9c896950902320e4c1d98daf11120d545cb401d8f460074629876309720faa00ec7a30ff614842a2885f11761d14373912d2a1204646eb80c107261e8c43089270f6e1a4c1ba8e9b00be55bc00e80a70092039a076c5210a8a21848988169077226dc34940338c9a00cc18680330f463daa019c2bf0c9a00cc00680ed085a061453b83eb87d60ddc0c284f90f2a529c84643eb8f160fac43a478ba106017a1f5c16907d63072216c64d00660f0e006878b078610b41bb8185294e2b92216c78b0786151c4309131085a420c0c288019802216c531442d830a2b92076c54710c244c43db82bf0c9a00cc343800d075612444f4880110ea148474f8693120238ec74d88130e2610b4217880301da425a400c1850972151c42f88bb0f164da457242bf806619343b1882d057d0c360c2846c857f0afc3268033001a20041868875830a29da186c64d001a00cc15f83c3100221d40c283770a8e21843db8763061921d63b18f6e90031d8c0b4878b183a1e2c3fdc4f90f2b151c42f912d2a12375c02c8393272a379c2d8886122621edcb2d811b1292287227cd65b18350fae2a3885f225a54246eb805907264e546f385b110c244c43db89450236287434942bf8c9a00cc3b18185057e13247b590950a3e0e446f285450dce217c1f5846d89ae2ad21f5d12d0722542408c84c324ea36ba15fc2bf0c9a00cc1f581850ec60f0c57243eb8f160afa16dc54710c21edc42f83751c76595c3ff80eb0d5a0b6c3ca4355863e0c841ab82cd059e078c0f08354861b416c7cf8ae6857f19340c280330ec60fac18640ed857e11b435780ed10021fba186cc5314ee14842a388610f6e217c45d864d072a003429e83930e8a4d0c6d786e7058e0c3444484c3281a13a427c84ef0d26595c71d86c12ad91a4e2038c0a87d729dc2a3885f072a1d8c1d98c5307264d0c6d78357059a0b1c16781e303c2017c1aac3551f91017e2a388610f6e017a019c64d006606141f584c92b723dac49084590a6a0e6c44e84b912ce1fec470931f10a50fae326896d0a6a00cc44e865507360fac0068185076a151c430913106ee0de402a869310e925b6326800d006606144b683eb0a8e217c8968e5f0a8e218489887b700aa596c1bb809b1f3e306a4b6c54710c244c46d48ae7136e2b824b2c07502710fae2a388610f6e217c326839509724b144f4834706f2061417093431edd0b865cd905a80670034326853d0eda00cc26495b905c256ec1f581f112ca04640c287fa92cb14d4939937f269e3aba1f5c4590a6a1c047798e7307d50b86019800d05c11fee26b8ab50b563302170c53d0eda14d426495b90c9a3dac170874b1ce611641f5c77d09790b8622c876d07363bcc4b38ee103e7038c0d8cfd512da3f141408fbe806719340c281f3036200cc006864d0a7a1db422c87fb03e217e42a382e107d6069c757804524d2023c0368ab287d72184898885f225a397c1f547fb8a7a) (ReplayFast.packedGroup 6 0x258452e87b700e2216a4ccc51f13461514489885f10c229c489687b72ce2542475b899893472b3461f928f0a3e150caf0960310c2046437387b7124e268a4dfd4cb137d249638a841f0cb227cc8a94921996631540388bfa91c3209c47048fb959e150c42f88bb0726596c6e093d319aa030432a8913242e304c91b8bae91c333647548cd4913b35ac70d8be290b73adc543482d85b22a823cbc08501cd150642d8be4862b2184490882c80670c5400680330a82500cacc854310c21edc75b80d70746056cae3823d233631c477e837d24a60c2a2a0c18500670c5429e818d001a58943cb89ef099e227447d88610f6e3a7c898854100661fec5fd8dab0d2d15061bc91590a822b9a44ec9ef10c21edc74f885f1176236416c889d14aa2384163837713d239143b48a648f2f00346b8800d0f2e23ee1bd88fa8f2f1994b12879706f258942a2885f10c246bc8ac8ae291b30e4c7b24315801a0c5446c8185280656642a1885f1176249461348d991b258945ce8bc50a7a335c5678d0b23e2596c3e18c430f6e3cac6ca48d9973a360c4f7885f10c244b43db83c51d6e2ab446c8a8c9b07342c5e4c3950ed23cba18ac00d062a2f2446e851f0a8a217c45d8d8305b2061465e4d83830a342a5e4d62517922e765ce8ae497931e5c5e2c9ef10be44b445d82d9078a2a823cbccd7159e1e5c8f84315801a0c544d7c66513de21843db8e9f0682571c6d58bf68ccb26bc6b743158cca0c5446ec1851a3d0c5628f8545062a218419c83910f6e44c40b28c51184e3adc40980fd11ba302218ac315030a19a46134665801a58943328ae5001a58943328b9d98a635c437ac38f1ec9199633286f513de2b3a37ac8610f6e3adc372cae31c262a32332c3931eca15141dec8610f6e36547098d6e877319a453b42db900e0ef4a6240ef8cb25082006c00d01de0b6c1dc80d7295e197e70b8cf487734a1c16dc1850cbe03bc56080ef05b60034290854510be218489691f122621edc6a383b906e621340388bd48cbf0b6c0778ac11cb6351a19fceb715050b6e077800d05b61b946a78f33067d0dce75b8c86867f061428f854510be44b45ce851f0a8a2184898885f117644b41cb8185178a1c5424882fd067e2b041c995611bae4f4c3a282370cca197c22388031a9a1ac41b987290ffe18840ca86f4978b147c1cb823d0a8a217cab08ac08dcb0614077800d05b6353c28f854510be44b43728b9d958247c466346e58a3e1da42a288610f6e217c372886110be54fc6d58ac28dcb3adca9f8a82867f217ca9f8a5884bb187415a825c81df1b94077800d067e2e7450cc51d242d255e28e8a1912ad2e7606b94af1a950cfe077833f001a035c5808133030a52bc1d1823d208e360a372c0ef030a1b94125851d2096151248bc9b718e51b9619f80ef001a245c5ce818501ae52bc38e8bc30dca38a25cec185200d245e19f80ef001a14dc3ec86fd0dee19d41d180d7053a23b4580940b0fc6221417185eb036e021c11a445188a220f248ac1b304690cfe19f80ef001a0e8c06b94b1026604b40c294af173a245400680ef0746035ca578185296204b4099833f173a08f48cd819b261a19548a294af122d2e765e4823d2336066c986865522be2e741c089de929314744a44b9d847a45145e28b9c9a5f02340734b9d973a34ba5e2c51f088215148618c56867f03bc00683a301ae52c4099812d295e0cfc5e28e3f122b352c48a8e43865a33a271fc00d01de0e8c06b94b1025a04cc19f8bc5030a2f2668f8bc92b8d2f160cd8fde867f03bc00683a301ae52c4099812d295e2f1419f4d83a61a45147144bc59c7e352c48a8bc51b0538fe06b83a3047a466c0cd930d0caa451448bd4791bfd0cfe077800d030a0cfc1258e1b122d0cfe06b8185295e2f0c06b83a32336195428e8545197a21842208b9c84bb0d9c8a3833f04b938b633994d894c329843118ade9c1b0e24b274de583b6378c14e824502521c0c33d4daf917644b4a84899d023250926d4c39d2449348633990a498cb19549f04c1b946e165c60d4c1d87122b9260dc33314a5302e06880d50055301e06a81dd05392ffe0ed905f1bc52eae657885b174d03be0779286974346bc3da4b9d8f6e348475b915906fa31d25cdce9f17e51b961c083a5047a4d7c37284f7005e58e430780b7224e1cfc40d81bb0d9e110a372c3a5047a3a7496f9127016e06ec72145898b120cd43724a1daa5e28f24dcca4b0342298a4b6c4d31ac1248642f8861225a1edc8f88eb71d3e2e7243aceb71d3e2ea2416c7b711c11a5e42f8861225a1edc8f890ae8a831484416854086833adc74f8ba681df03bc006887506821a5c28e89208d2f25b4571869715c925b64b68add1f7a2a824b6c51f128a24824b3d21714c925161cb8379047a01c4571801501a20354371827d059a00ac0cd826b035e2a3419a8a4a8d2704dc0978a1c868321d4077800d128a0d044dc896d0a421a4c4b385350a7e3a7c1aa965b176926e6290896d2c7a26e250ec95f005526e690b8bf892db14844abd21717ed0d06006834112ae209c67486978ebe1a5a4b3c52127f9255e006895700e232ba4abc52112910d0611e8379072e01c44ab801501820354371827d13da0b340de81e9053619541a0912092af14846578949a18615124a2c521072e251442f8861225a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdf41d0800d06861b9436b95070c8618c42ac929f00ce4ea48e492fd03da492a372caa70dea307a203c6e5099e146c2a188612262217c163837d0e3a101c8c984eb047e1dec42187b706861de4681477b858e1a5c1784779a2621edc9484407880e26dc61286f515551b9637284f30eb652344cb8f748dcb133c28d854310c2217c94384eb0d561b92275c1ad09d51b9642187b7068655bc68146ab8e3a0df48c9823f07420b1c0ad93810d2e0be436886d9127e0e6433892008d2f043408584ab100a2c02275c71d06fa464c11f83a1058e056c9c081bb03720e642559201117a2c02203cc290dea2aba1ecceb3033a1bfc0f191c8877b0afc1de8029213a06141ec84cf0a36150c43082d50dc90f66267851b0a86218437a837d1f3e31421dec029213a448400683bc857f0f64014800d057e0b14267851b0a8621843db885f225a101c06080d71d7e322a203d1310f6e08f412580151e6a3adc48b8998857f0f6400681cf030a00a484e84cf0a36150c430913110be44b411e8379294e0e8415f8ebf01820a6475c81e703361b8c1668c2e87b30f64203851b099e150c43087b71d6e31c2203c1850a36133c2a18861226200a484e8379099e529c02a86f5057d0f6600681ce8687114ca4d88d5020a1aaa162cc6b2b32101a13dceb71515073e89088610f6e3652019ce2d2a96257c2554029805200cc00681cf1ae2146c267854310c21edc0148e9f17f1019628d84cf0a862184898943b0e2621ac3c9883110be0e148e38151028e01920e7ce431be235c428d84cf066e150c43087b7058e0df488f80fd05e206b45c340658d96224c3bd82c50ef20d0c1ec81cf04f60192170c851172d00a601982e1005213ac2678e1510c21edc34b8e9f1a951a5e2678e1510c21edc4668e9f0ff623b4415869691db133c70a885f1176248c5f948cd899e385443087b71d3e1a1c41a87fb0d2f0b1c2678e1510d61e4c1c493950caa21845a686e711b20b541b483af066e0af43f8922f0d2e165c60d8afd11da0d24722469786d2133c70a886122622d343748b9928761ca434b861f0d9521462cb8afa8ff70dfc2678e1510c21edc34b911f12c22f723c0c78110a10b860148033001a27842758033001a20d41708c41066e05543fd911f0dce39f2170cb4d1c2a1b9c43087b705c2165c74f833715e91fee2cb8b74805313ac019800d00521fec4f084cf169a1bc470a88610f6e0e249ca865511b2233419b8c19047a23b451e836913d6059a466c4cf169a1bc470a8861119a217c45d83ab12462482466cf5d0d2e33323fdc02909d600cc00688cd0ff623342678e1510c2217c45d83ab124a248c267871b0a7a1dd442c84e31e420f3434b8c3a924b133c70a88610756248629e877510b21a5c6af47fb8c7a3d742678e1510c22d3437387fb066e1a5c5b548cd92421c6c492833712760b1c38d837d119a3102492c51f2b66249249dc57f161524964918d68924314f47ae863d18862d3437387fb066e2dd247dc71b0afd1fee0d694311d1237bc05b91f925f900a62758033001a00a42678e1510c21edc19b8e1306fa2e141b4911f02ce06b407e80a728dd00a64f0851f066e57cc3db82c706fa1fec0d6802905e11fee1be8f9f16ed13ae019800d0ff60ccc4ff84eb099e0e245a686f1272a195470a886b0f260e246548c611226593c19b8c09174e559c59244eb899e2d3437888d91c2a21843db8c6106822a341cf8e1510c21edc5a686e7070218f41b481670662029c27547fb806600343fd84cf066623ec6fc8e150666218489891dd195123ee019800d0ff6133c70a833310c244c45d58033001a1fec267833307124e5432a8b4d0de223ec6318337164e559c6ec48fb84961a1c2678e15071220c45a686ef0dd21c541b580170422184c30f833710aa1dec3f78835057921560c9819506851fee28f96730a8a51e42d8886122620ccc4bd8c9d06d60cb439488550e4d1eae37385968d5711d419e86aa8f2b249c513818100ea492ca6e469790861edc2678453020a2354a07842b885611d2299c6d7127513ae138826f06ae08fc0d784ab063d0b8674f8b9285b3304c8f88a70806700cc16c8d1f001a0614b128533099e150c43087b705c213ac3ca80710d2e416a3cac8610f6e3adc3ca8a9089d706145ce42e1ac4a14cc267854310c21edc75b8e9f22620b8413b87ab136e24841bd84eb0ff6416c7b28339293605944b08be089d7133c2a1885f225a005427589448f5732b40388bf485c3589429984cf0a8621843db88fb0f561bd417048fbac4a14cc267854310c244c447d89b70f6e3adc74f8379124a29ec60689211eca0ce4a4d8165187a258607e86d72751249637a8ae491f72b8437a8c4e8a6758942a2921710c22fa43db8eb7193e01c45ce42d98066003429e851f11f606344b084cf0a86217c43088bb230a0b642998925197514ce28f84cf0a8621843db885f230a22ec74f8eb70a66035c492899998de2f041be801522b23462299c51f099e150c430885f230a22ec492851f0a6630924b0c51f1a121514489921710c230845df91310746035c4db919b1a1a195400a8441196d23ee0c288fb0a3e133c2a1886110be461445d88d9124a2b7247dc1850a3e258447d928f0a8a244c90b885f225a31045678de923e22eba4b0c1850a3e26642a2921710c2) (q (ReplayFast.packedGroup 6 0x527474f834117ba352c57d80d71c8e216204dc09b171614cc5c841d7a23e03f4a4e8e9f0ffa0d042998bdc815753041cc406580be01540068029089a199403284cf0a36150c43087b71d3e075c05540c98a7203220ebc5391a962fdc18480c981ae19d43ec80c9160102ae267851b0a862184898830c80cb0da4267851b0a8621ac3c9832d10c244c43db867d06662d8c49a87132afa3a6c1eb841f223e200c30f8613015602a403240c9853a4fc43f14055801a00a402f8055058a0eac1de80c9066e113419d81d686870e042ac433b899e146c2a1886110861edc42f83430576150c43087b7223e03f41968c19074e056c1c082c709d64e0417c83d90dae2c22148c3a7167a2c020ebc029089a14e40ad800d00be015416284cf0a36150c1d583bd0192218442187b710be0e0438e83431d6e435c19680a70eca30bc0eb8c590a2a0a4406b894d229e2c0490f872e83af08f41d3815b070227b48a79429165d0326267851b0a86217c432888f230a1fac1c28337083e115415788af0cba2c6c34a9277065a0cec22580c90b0e0a1c1ea81d688ab0ccc65484cf0a36150c43087b7223e0cb407e904d0a66338a162c3ab077a27fc22a82c518820aee1d3815b0e3a0aea2acc2c727020f62162c51d058a151442f9185066e1474219832d148a20fc54d44558a8235a21dec53d0eb63e2431e84f3070206342038ddd15721acc03380ed8b3a1aa2032c0ff00c90156076800d0052017c1de851b099e150c1d5853d0eee1154355815b074e120c6ee85c500aa08f450483ab0a7a1ddc241865510be46143bd83371ea60304131405581da017c1d5853d0eee00a400683bd099e146c2a18861226211543558ddd090617140ad87b7239e392c38582411b6a015472c855888ab0eac29e8777077a146c267854310c244c438e836b065a5a54355815b074e120c6ee85c508aa1fec11e8a090a36133c2a1886106d65a543db8eb719511fee7258055182e09041be91928ef721843db8eb70ef30cb4631444d8d56017a076c00d0052017c1de80ed0ef2113428d84cf0a86217c896961d15c51de60768029001a017c1de844d0a36133c2a1886110be44b4b0e87b722b23adc1be8a8c81db0034014805f077a1aac3bc851b099e150c199886110861edc42f83431ac232bc0768e268ef3003402f83bd08aa146c267854310c2384c267851b0ecb150c43087b714dd115628d84cf0a860dac1c2833310c244c4abe86132876163c196871310861edc418885f0686447c86b841f020203fc05488552586019622a80648d570eac943454186d2128e28e88ae889b19d401d43bd8a3a151443087b7226235bcabe860f2c32365216cc4eb2add0b162198a70857f487c58040cf9c9619fc2e48a2680bf033c006805f057e146c267904b0a850afe50c8bbe80bf0614014805f019e0afc16282d8862b0ddc962813c85b30b6428d83150612259a18ac9571eca0ce428d8bf32d2a2fda16cc82900510afe06782be858b1d7c84942bf801a07de28e854510c21edc74f8be480bf033c006805f030a0b1428d84cf0a8621843db876480bf14f40c680cf00524274006802900be07dc267851b135e0afa0fbc1f70ebe07dc1bd851d258a0b620fbc3bd113a14842a288610f6e44c44db887480bf07dc84e851b099e150c02f8314857f0c542a1405f8ec6146c267854310c244c442f8849225a017c33a8d870dce20040908ebf09460304224829d063240ea02fc51b099e150c430913110021bd402f41f7a13a14742a288610f6e44c42a0887481db13ac35540cf857e03b40fb8029250e0e9c0ad871d001a033c15dc23d01ae26fc58040cf801a566415d8029250e0df491c87791a16146c2a1885f230a1dec0d687fb089a06b429c83a706fa1c74006853d1602033c0709145286240a481983570e56138c58182f88ff704640918b011976303c0608b1a8ef732f41978b448ef34a1c014800d057614f43bb8ddd09061b96a768e4a857700a4943800d0dca146c267854310be4614430840706fa272c91c868704961de4091877b03f206b415d844da8b208aa15dcb0101823d4c226900d057640523bdc779065e384c5a347799c2632fa372c4070a3a15144308e131a19101e3ad8f8909e6377424185c5033909ee38e83a526be08f41be8f3527320344371819b110e24220fbc18500e200a484e827b099e146c2a18861226207dc42f912d1da226dc84241f783ee00a213dc185005200340fb909d080e2b3a0fbc37d294d03b615f8e29057e03b43728029213a00a40c2800d03ee146c267854310c21edc42f912d04f63d9475f833901823ae405381668dcb00340c2851d05b3151442f8861225a1edc4cf91f110b507de11e837907361c7433a87631e4a372c3a981f7185d03b615f8029213a003401482d9210603b40c2827a8ab33adc655427b899e146c2a1886122621edc13d89b7180103b6267851b0a86218489886f501d90b6689081850a3a0b621decacd150e548c1de44078a4223821dec9b715a10b6642f8861225a1edc16c8e5f10b50afe014871d0a7a0afc16383bd00e22cec0c643bd877a0afc0068d0b099e146c2a1886110861edc42f837d00521c742038559232613ac11f86e5068634021ecc2c707420f62372c2c70dae1a5c17c45598052101c267851b0a86218442187b710be) (ReplayFast.packedGroup 6 0x35c08b45df9b3e3e4422141178bba2c041bf9201053a21c408b4341aa0e27c4317889d00ce48042e491c884b7096c0c285de84b72fb456b834104b655ec3ac8cdd28821f24461938c8fcf0ca4651425b90ca0b1c12d87592a9a54fc16287b50582356a3acc3411af50eee4f482c706f61b5ca838f1f2a1a367c07893bf0eb20a7212dc5df10ca25341ca82c707761edc3f3825b0552311a44fc3c52256242a12dc37b0e360dc4160889f0dae541c307802f04b5255e1608e9f1a6925361a0894c90cb0d044328ca31af6553419a8b7a929b1ea46254341a13a0d04a7f49458036003caf2493d8a2e165c44e88cd2c1d24ee1948bb09273328c499c32919b90d061a085df8bbe344a490c3291971177e6b985df17d9215642a890890eb1b5ca6a48558a2e1b5c086968c8bbf4c6480288551a8221d41b489210bbd249606b81db1bc6562c43c8923848a458a2efc5df1af524861cf815b075614e4abf837f058e4aa4490889d0b2e50da490c5172c1e39ac36a86790ae9224e2688d2a90eb401442a8d410a2e24841cf815b056a0da41d5871b10ea0e14b2788090f6e1f9c449949d06fe0b1c306860f12461b5c12d49238bbe3572449c8931243401429c88551a82145c1cf815b0e3655fc1bf82c7248a49fc28588f3122e04d409584652a0e27c4317889d00ce48042e4831c922f49fc28b8b0124060384317843e90cb219456b460d86fe1832466c37f074a1b54466490b9af6512462348ff8a7218bc320889d0aea3774221872b253d23ce8e789688bbb177431786411cce163436789588bbb145cb0791a71cd61b5433c85dc91db03f48c548cd8d9e233422191c9141a07a40ce48e182e244b4403964e822f27c41d285170e36283414f829d06ae0d740ef88a7022e116c24648cd8a2e23cc506839891971edc404964e917b337482c8d66913f1ea461b489d8c5e19041cc489386660d9c2ef8ca690eb0d9c2ef8c4a90cb1ea4623485b8c8239aa42acd7304ba2fb23aac8f30ea91ce61ce8bfe864b227c19243cb869e0f0e1ab82cb079507de3ad88cb0e710506279875b03ee050437f83c290a31caca5d483f927236ba41dcad5004a3112400c381047a09b48a783a50e3a4d7c0dd881b0cf219dc46b84f70ad91d66068802a8abb0e848e492fd0aba1d623fec23d074a0e0400a80e101aa1e748a786bd13da2cbc22181e91e491fee2c68958880b0adc1578b0c832b0e1c2024193832606543ff42d38cb20b4a291c52327cd1dee32d841f0ef5160e1bf85828ef7032c9b144518a5a1c542288e56891314342444765833609ba393c37513a51bc6a8680f48d7706b48a28eb111fe1cb2355c3890f6a1edc49e93788a7f0e6471242938d9e0a4a1f1c53f07c51a568c8829c81db1d6c076466594263a7a30ec61d1dc5197e120819c84e70e9c2418ddd02b6523446b8273107518d61cc87588c3f027405080e68c27027407345878702190c2ce873e88ab11548794559a19643bc1fe8f7c8a7f263c22644f9847a0e746ef44559216433a226c5c724ea0a72203c41b0b82104a1ecc1ad03c64eac11680e50b7e04a48a243bd801e0372130c2610e590cfe75a83571e910cee08c84ec86230c4440e409b9bba026c385405590c20ce4a96402980aa00a432f8185001a00a402a8d3d099e331cb2d8ac0861320c44f741f78eb613cc7498565067d01560fb8029001a0cec02a83731a7a27bc43087b7077a447ca4e80fd06110ef61de8cf487871be41cc829320410ef638e837f23261d7c4998ddd0c121bfc1cc819d2042168c9764055867614f402a818d03ee1d7c4f4434186f61d7c962433f8ce2176a02ac029001a015419f89ef10be218489687b71d6e0d0219fccf108662aea02ac33b03ee0e8438e8029001a1d7c1bd80551a7a27bc42f8861225a1edc19f8eb71eca1bd475f833907860304a4d8c810a7e145427f897927ae1b343698015171e1b144534055867607dc014800d00aa2b0469e89ef0dea21843db83c28677003401481f71a7a27bc1de83730676353443082d910c244c45ea884d1a8d0cee0148d4d06e607dc1de800d00520cec69e89ef10d61e4c43082d907b22f5433e80c918690f660148cf486e700340148d3d13de21843db8372877b0cec943434198ce587419f433b830a00340148d3d06760b1c1bb89ef10c200a47228d4c8677003401481f71a7a27bc43091310f6e217c896833f1eca1bd475f8339078603048ad833b1d6e059c64480a7109a1ca44fe84f886773adc642430d899e0e343788de6858b145436b951283ef003401481f7058a34f44f788610f6e447c07e832d293a0dcc66383098a6634da162cd3d1a9e0da44f7832d10c21edc75b949d2262133c1c48b4d272a0cdc37486ef061235346638b5f058a1c9c163936f17a90c264ba8c8904221c9c2ff89f6858b0e2428f91e71c2a084443087b7242507de01481f7030a33d215fc243005507de0fb80291a9e236456041f7801a00a469e41d7808e57d2076c4830ce219b46ee863d1f12101c4c386b301da1b8204dc4830cda4fdc6ee83a702b61c7435986bb1f120d8c1249203057d01960918121152501561bd8a2109de015202fc333151d0156279875b191a18d48be402980be0154032800d005207dc4f788610f6e21ac3c981d7223e03f4196949d1d6e3a7c355809b066e))) (q (ReplayFast.packedGroup 6 0x2e0216bc3e70176191ca1888470daa0dfca64809b0a720e9c73482d72401211e05d8b6485af02ec323837f1e3206e416b8e55047e171c3fe484180520c241b4809b10820e1443e83ab18724a3cacd8d6890830c241b4809b1096211c1c2884110fb0abc6a848658dae462a420c5170756357c61c86d711da252a184c02906120df442083a70e3a0eac0ad853d0eee120c6ee85c51446120c29c83a70e3a056c42582a1070a34ec157894b020a213e1968ccc8543381421082a0908f0e14082894b065a0a9c1578bb290830c241aac65f00510c26014838506aa1474184959d1796150c153886117ee58845ee430986120e145e5854310820a9c1558861058e2fdc57d91312afa4e843078961101704ac8f7430989923f6c33e883710160c246b74355908e212c28e8369070a21041aa82a723d1211e7e187bd09921474420c38517960a9c6a547bd8a721c740ad8e050846108422c8e750b1a231c73989fb0ef704341b0463d8c6e1aa2251c4a30c7a1dec1d5853d0eea3624014463d8ef600a431e92dc8ef720d43de8369070a1dec15388408f7b00a41c2863b17f2541c153884f1ac5128e01488351ba61ef41b484a31b0121061b48d509063202c4189120907708fc83147fd92820b8c263846110091ef61be83ab0a7a18fc9ba82410f7a1a142de87710d511ef63b896888ef714744578bf48ed31b5c42c93330ee91d56909957c85b344c4a1d86c12afa183c3db82d9223e435c60c80fd014e0cac91a8b0e8cbf02ec31f843c8c531d8c33a8dea89ef1bfc37c8231087905d61c781748807221414d4301860215948b34401aa56397a1ecc3d923e905ce1c391c7100e20248968173018605c21ecc421087a53a48284059818a016420143bd9ef60d0e200855880df01bc8e2805084e701dc09d41e580220ef20a0c089010a00aa019c1e5030a00cc0a081e5070202ec323914f254a311c56b80251af5079601981410176191caac9431286d05364498d66828307940c28140804f567c0138fe1029a3cfa0a0d437006605040d681e502b60e041a1948d04e618f47c48dd1286237bc367938107b2019a139c141068600cc0f2827329fe06b40ad83810e360b1c1cf919327023acc0ce81e3126e04a48ab822c87b31794072969111a10d0e01981e5028253fc0ad839f068613dc3ba41e58066050431481e50cbe0f64a7e465f870206b41da966326ba0d4436791450cbe2cba0f2c03307b20504a7e8381035a34fc6b680b70eaa0b240f247559a7e06b475993850d9e1b5412080670cbf0394a4393aa83cb0444a8386d71a7e3acc0cd82cb01062cbc0f293aa8c5353fc1ecc18d213a2b5c0a08033070223ec4f483d9058e0e543aa86290daa1cac3b4894d0e36197c0dc93130ef62dec62382ad1ae51dee1ca8d731af6356c44f81051ace383c6cd887c8cbf0e54019826f0cbe03943da81ff26862dfa3aac3810dae26a4a83465f806609bc05380e511aa07fc5b34629858e3c7ca8691f902223b54493801b255d0f6616383d9270a197c75944058c52101462282ab16f113de31e84f71c6118a66118d11055a2d0227bc24106a23d7431e9431035a02dc74492ed23f206740f1948084b713dc27f87551b950506aac8185194624cc019955902821ff41cb823d002a0354371838109f235ec4f681bd03d2512c56b4141927200ccaac8381072a05043b483b4828355640c2862904b630146508ca71512528c0a0425b8c523adc3da88bb04b62b545398adb29464e3212dc6290ef618a412d477b9d6e1ed445d93d310ca20ea350c00f021d18a684e9558887f142c397936086f74c9c6214287811a08ca12dcc4b1aee1f1c6a241f7855e0a1a0a0c77b190501fe72f82af260500ce5f6825b00665914a7f81f70e2a096c1bd837f00664ccc360863b2a0e145cb22871b028233f4314807f1a0e0dc4082852527da2104423841d0f7e4d6c21f462984b600ccb2289668283096c1bd837f00664ccc36085170c76541c38d862900fe356c0a08d668c53096c01996450f7907de12d837b06fe00cc4698d7a82830b04082939080ff464ca5780e101ae530a019cbed06f6096c0198f2b030a1da44f4814115ae01fc66e414186f6096c0a081f71af505061bd803304b61da44f481851e562b5c4ab92ab117900ce0198d1281371d6c0a0809a806753fc350803312ce0dec1bf825b0e36464c6a08e9f12ea52bc06b9203013e18a435249758f7e0dec42c8d5b0e2a359c29284531ba91a8635094fe81370dfc24181f70ce2026a019d4ff12ce25d412d815b06f60dfc38d82c7073e464c4bc8c4701ae4aa41218033286d25e61c482a7228e35024bac25b0eb635ea4b3cd1329fe1ef61bd87bd0d4250dc56b8431188d1ef6350825b06f60504ac987bc8d43096c1bd81411af513ce31d875b09e6234c4c383450ce21d4c2df86a09277145439b86a50da61b34185492181a2502a1bdc96706f624ec5d1407f80fe255a3f3d2ab2a110dee3f3825b124259144b38cc5030a2a741bd87691d3e1ed4a93912d1cbe30524b4c63b12c124864b38c5d12ce0ccc490496784b62f24aac4739872644b445d8dd72a12030408c93f128661ce24b0c57b0879096e12d8d72929b0b1caf785f3291616fc513490b88b22282432c6590cba312a3acc7e325da0a8a08bc37f29921b5ca8389f10bbe) (q (ReplayFast.packedGroup 6 0x21e2306d1f905e918261bf82d501be035c1d1853d001a52c42ee8517026604b43ba85330c1a15ec39d862f033a132c4a08609099256e404484068c1314f43ba90f90746035c00694b1025a04cc2bd84cb128214f4274808901cd132e121906287cf1164a8243099fca3d3206fc3e70612007404d80de84b72b1c1608a6481bf1bd426582c70052037cb22837713de2b8c124ce4510c1037e06f80290a7a096c26582490ac214ea124c4cb04b6037c01484910a7a092429dc76d13d10926163851306ee1c6ca8386d713e2544c307862f1e3e5434179810b128614ec76a924b0032092401789828a7707840f1802b0782108c29d85628997096c550830d15c9096e12d89ef09472184b2a802884b7037c57181238ebe216206fc02906ee037cb2289ef10c2096c09182c71c8a2b8a12dc82901bf037c26784a315b9048e0918ac9061a2a62091c4cb10be22ec4168ae481bf037cb418ac481bf00a40918ae307361c741bb85170ebe096c9eb8609113a037a091c4910a7a138c014813d15c6133c28b92a50ebe4f5c81c860f02462a7c3728a548eb71b04a8147558a7a5674271901687cf026c00e83e70f462b3a39ec53d0992310c41b8d6e8dd7514c83944d389a635921f3c3e70dbb1e8c00e45478a42596c1eb8901175a186c66545418a42150c43087b72cb6333c1608bb68a0f19a432e8ae087cf0c2400e809b07cd13ae118911c87cf00341f3964510522b94571851f07ae2b14731846d077239221f3c3e709d600341bb850715c6398c236854710c23e7c531450787ce2b8c279c8f5158913ae1f38add20062b8a216d003224210b456343e795ba0f9c00685170dba13ac2b0891314cd13aead784a39f3a2b921f3c00d0a2e1b7456e800d07ce21d4a83846d0c1e1b921f3c51d2b5e0dc47ce8543128e2b221d3c84d14990d560128d1e86830dfc46943158d0a16f4354430981364a1a180c0bb28610b8e37589f485b33bd45cb401f814e007a105d6450051007600e8c0881db05540a79652803f10f4aaf968e803b026c10580ed0052591453b801d18a2148462983d7003e0a8461d40ed8136082c53b8c4d003a41b200fc5212cb6150c60c801f10bd007601482d91ed6007407685130dba398c62842d9805229dc29083770a7a596c2a182d9183221846c88c5085b30ddc28b875f0dba216439e831509c640e4090811f1826227449341d183a23b5216bc70303c6289a105c09b04150a86264883684173a3461340ed899e310204dc185013603b461341c18ae254c204dc185013603b46384135834e07047ac409b826a03b404d40d385822fda04dc029030a14f404d837d06aa034c2a0877707ce1b5c04d83550a7a06141be802901a615043bb80bb0c8e50c4275853d09c6569c1d3853906fa15043bb802907ce1b54a3992391a2e2d14156820a81a70b5c3bb84a2813700a429c83a70a7a0a8404d88f305b2202c069837f0681034e06981850eee120c180896085b314e4479818510960b1c1d3871d02b61d541bf8517248a13cc18489168137034c014809b101615ec16c409b8136061442595990a3a150c43087b70a0d0a8601481850a7a0b8c3ad82a10eee541c3fe860f2b32345c5e186e58cba0aa493b42a18a720e9c38e815b0906377415086e48eb70614ad38185178614742a188610f6e0b046804755aaca1d544188d028eab1d5428e878b07ae2ef2171d2390052026c0c2876905c6566460888612caa3472239c501216d0b8e29c83a70e3a056c70287bd0846108426d847305c6004c00780b9021a2584b4786370da21c442c694710ce21742171c2e30eb51da63b48d032aca20c628e8805928e24323b4c51d07ae34023adcb0123de20123aac8f519fd1ca60da95d48c13033c30489828a830e9c0ad84831bba392c2e2824112c5141e8208d00826b03b409a80290a3a14f40c285332b4e28442a1413581da04d2279c507296d134e1608bfa872344c43db83751d3638ec39480a701fa183ca8141358052061446e83910cd24e5468e84c9106e569a076c13501da30221b9c75b09a503b609a80ed06e5134e6ee8517133613cc31d86b30dc22d2c35440ed826a1d543b480ed0a8232a2076c38501da13cc5d38c910a3a0a9c2698bca8ed304d43b48835108232a4418890690830da464e8cab0a3622ba41ac3850a3a326c2678bcb054e197c5d34769826a1d543b48caf11ea32423b4c1351f860eac7144755826a20d4658466389ae150a299c37f0ed1034e069951689d713ac13743098256519a16cc4f71bba480434d843c84d31edc8988754826b00a4184813504d2198c6208c4d13de21843db911f293a0cb407e8c3b18320b642998c5085b3400c16c8b968cc709a41b4809b1882147462884cf0a8621843db913102ce54dcabe426990820da46298c4113de133c1868861169a306419b87b722621b9c1638b0f02ce198c9d080a7025625a421e8c510c1e55f209ac309026a09a4420cc531056313209ac309026a09a64258e1e826b0c24420813518a609a45a686e70cc509a600e8f6b1cc609a462848418612387a3fec37f0a720e9c38e815b0dae541c4f88e05108253543de862f08460434239858d0ff9210628b8864894702ec1be8ddd0906171472a4309894600a4184884101360e1405d83e70c8e1b5ca1882d72b3a14745e582af0556) (ReplayFast.packedGroup 6 0x3484118898d185911ce0229314857f0afc986413f827e00a215dd029093a43720bdc3572639056e1ab8729110904fe16a80df01ae02bc248853d01020b5406f82bb0bc206143b840f7ab1240ca040c2d501be035c04040ab8b2e076c821829c81030b5406f80f7015602bc24883a301022c040c187692a961c2409f885902b600a427783a30c1a14ca0adc4910a7a219209fc4910a7a138cace884a81030b5406f80f7015607e40578491036614dc3ac871d0906377433b86790e161b4401484910e161ae4923846702f614f40ad84290a26158c23980f10fae04fc027848509ce0fb404047dd9a76345a3acc0290a6e02bc24882d501be02ac29e80f70eb2133c87c47598a2606cc38495d10746139c0468769082a1a5c40b911c8d2f179c2f680668367076c6f181310256090c0d9802a8a6f03dc2ba80ae822f46443ac829c81570b5406f80d70a6e2c0407b8ddd05aa037c2418677015e124408b86790e3a2cec1d187e305320d2412180ab2a22257c3fe802881571f7434b80aa8fbb491cae5870a8a6f0b5406f80d700520b5406f83a30a6e060c27d80af106203dc30685750fba0d244234865ab9e139c425d03921da127488c47dd874618340c184fb0fba0d5c423c29f22ba459c98747dd8fba52ec77d47dd8dca3bea2bac4910a7a15d229bc53700511e96a86860b129d14de41882d501be0e8c306853706920a6403a930d025615ec26580e7095610f44c980430dca0bda29bc2d501be02bc24880f710621ff430683a302b61da43d282c7026204ac95489610af61b94a6d853701ce517c17c47a585aa037c05784910ed203dc0c288310ffa18341d18b43243e1f74aff94dd0056515c07e807511920a748ae92812aca28540b284810f7e59e420b88b90f491ff630683a302b614f4271959d0ffa3c8c1638131025636a42bd824301ce12ac21e899300861b9417c483181ee02bc248853d10b215d62718291ab3a43e207bc0f7005105de221845b1061045e1ab82c7052103de16a80df0a7a06143ba895302ee0b5406f853d030a1ddc3ba80f7022e02bc24882d501be14f40c287770eea03dc49e83a30fba2d0c1bf91f9258e15d207bc2d501be035c07b45618a2e0b1c466951281ef0b5406f8185015e124429e877516021ddc28b837f0746211c36b950713e21584a8988ff01ee2102423c53d0eea2c043bb837f074618342ba87fd058e21420d9c1b32a161cb2420c3570596110c14d48358e3a1c6c3b64831a07a585c221482d83be179c1194825abde51ca3fecb432a221f761ab8b3c84033de44c982008f7b3d640038414815f061405747a596ae2d4c4268aee8deb136ca7583e70de9034e43087b71c82034a3c5cb6d16d2400c57946f5821600aa36ac2e72c1d0a8e151810516d50a8e0b2837115f502be01482d501be02bc06b853d017a0a8c15d85e10ee2147439e95650a8621843db816502ce03f405390f909c6139c690843d2d1e1b4411845e181ae14e40648f350cea1f64580835706920a7443885cd23760bd215dc37f0c764ccc36a86cf0616283414e86a30b860672151c0d7074652c4a578133025a15ec26580e71282021c02280430e5a4c32057c029054602bc15d82d501be18342f086f50ed3035c1d1919110f21d6614c915f22ba171c44246f58dea039429e877721f2104cae746f58a7a1ddc87c853d07b2310a2f0c2d501be1784306c0d70746056c11e837d007602ec92989de8bc30a8c05782bb05aa037c2f0860d00ee46448fe88788dcb205ca74460d81ae0e8c0c191911df61e6c43c45e1854602bc15d853d09c6139c289877705aa037c06b83a30a66060c29b80b9016612ac38490ad222228bc51982b517c914de26591f5087a1084a74864b2d1e166c086810b082a12aca2b453389f63bec21d80e5102e10542cd864a857714f43bb82d501be035c1d1816902b609dc29b800d296252bc099812d0af6132c4a085df0a660f9c6e182bb0976001c2f095b91e0a0f740a082090c1349b421e45e19fba3eb488c908912d6024c02d85b905d31f740ec42bb8a7a1ddc15d82e88a670b5406f800d0af6177c265853d0962370c29945df847a0df444345338af60aec01884e91c0a144c4b0810d084253a48c542bb828210f4a688414815f00a415182d501be14f43bb80af05761cf487c42bb85aa037c29e82a30eee02bc24184e305761b64368844285770b5406f853d05461ddc05784e309ce0fb423384290576035c5808ddd23b6120c1d18533261e10f4211847301ca02e434b810b082a00ac923946b009e07e4040d0d501023e1a299c6770cf2035c58083a31452536c3858319037f4bb414c40af81ae2c046ee91db090619dc1d18277001a12cc25b858d026604b421485851cea15ec2658941005a06fc05795b90282104a057cddd160212cc0b488251fba3eb486c805d012603343d6917b0f4a483c05787f71f150a8e01486090a7a0a8c3ba85331886138c87c42a38c120dfc16a80df01ae0e8ca648b0105760a8c36b950713e2177c47f92011686045c9e787588547182416a80df054615d628b960f234e1b54367819d08861b92151c0d716020dfca64853907461cac320862f0bc219e490085750b9a2d0c15183570c1917861bf94c90e56190431780d71602145c03382cb0c1a02e45a1889d0bc223e2372d2010b9a)))) (q (q (ReplayFast.packedGroup 6 0x14f4040962509c60a8c7bc80e5132611da151c54310c21edc15141d5852208cc015891d1212077c954888508c61e82069c7b71d3610b202ac53d106a0b5406f81d50bba1ddc1bb80551de620345ac812f026e120c6d4405585aa037c0ea853d0bba1ddc16b83770a6a20d4040853700aa13a406985f10b3657bca7982c91d2254548dc857b1c11034e16b83770a6a1774148864d01c6020c0728e61099624740158461097a12fc74895a080ab14dc16a80df03aa14f42ee877705ae0e9441a8081011a19342f680d306ae0b2c93288410886019c112935725fe0bdc060860f01fa015437ec903085b2b7c2168a6481a714dc16a80df0a7a20d40ea85dd0eee023432685ed05ae0ddc29a83a50d261bdc22f8a290dfa034c26046fd8a6e0b5406f853d106a07542ee8777011a19342f683a506ee0b5c34986f7110228a422f84091566034e21e8119014e034c29095bf0a860ce443087b702cd034e04080d28dab186c9e640d3982221840698e45158d1a4e36d88a7264a362c179464d86ee0e941488f270466077404b864d0596247422189208c9b0b5c1d288a706c61bdc14788808a6f0b5406f81d50a7a17743bb82d7010214dc27485f90a8e16967bc80e5289e08022a3c5a50a42150c43091310a8e150229bc64d0ace14f416a80df03aa17743bb83770a6e57bca79870d059254544b045378c9a0b5406f81d50a7a17743bb82d70102058c1648537087a3f9c2d182f701fa044404487bd01ce03042d280558a42370402a85428b4b29242168a368a6f03942bd83df0829058e2b4853d0eee0ddc040932501fa54543f28537297610f405380e50f7a058c3db87bf10c222e42a18521074d14de36085a5034e14da326c2d501be020429e81d50bba1ddc1bb83a50ed20b5c29a9473090a2204221845f098219342744485874a1d2c37b84848c9b0b5406f808106ee0e943b485350bba220433b844322ce0b2c22f87fb0982131c360840b087a1ef498e861381fa14de06d854114990b5e33c86fd1101075629e876d0ffa1dd416a80df106a075429b84ad1bca0b5c0ed80e30be208ca29bc2c70a2e0e5c25687d705ae076ca408921141a1a4a256c2c70ffa145c1bb88512a261b3c256870312f912b6163839706ee289c49381e903ce04bc45384838af600120eac4ad0a7a1db43fe851705aa037c24181d50bf617c48c785c30b820a7495a91de83ab0b5406f853d0eea0e5c256848303aa1db428b837701020a4429b80e301060394265843d087624747f382f305ea1d24748829d22ca4fe229bc53d0eda1ff416a80df0eea0a4428b839706ee20d40408edf046608d443d81dd03be025c2ba8921141a2474015819d00ce0bd423086bf1d2212fc37385190a86217c45d8a950e8a596c66141d581020b5406f85f90a6e3de407180e51326514410081d50e5914deb148b6b0a86217c43088bb0f6e14dc41f82c115fd120e256853d0eda1ff428b877505aa037c1bb80810906023441687d7141a0674033895905961b9c179841b044a53bc3264575a2be46b436a88a6890712b429e876d0ffa1dd416a80df072e0ddc04087690aea184c26192b71ef2120c43981a68c270f7400385f31eb2039410044ad8a7a13a43b687fd0a2e0b5406f883501021dec046882d0fae28342b6819d00ce183c16586bf005e12b42b186fb0dce184c060864d8c9a2b1475d965b19a1193640585211d7637042a1838b10c219345dc480b8a3a150c42f88bb15ca454c56e47d7811a20b43cdd1ad0fad1dee29e84e90eda1ff428b877506ee0b5406f877b058e2534428879b141a15b40f48703144d1e6e3cd8cdb08791ff62b2856710b51dee16a80df010214f43ba8377072e1da4274876d0a2e15d43bd880b072e24841ab82c905360504a4587bc8aeb0b5406f80810a7a1dd41bb83970ed21db428b96290a86217c45d85370ffa15d41ab880baa26283439586cf033a579c77d843d07ba140407094ab098d1ff629e876d0a2e1dd416a80df0ef70e5c940915f0ef607143cd841501c60214072930d087a3f9c976479b87ba1e6c3ebd11d0cf51dee05c8089087a16cc20a4769a4be54441ab8f1729991d6622188808eab0e941638e47248a076c2cb948104860004ad046b98a7a138c3aa814b1ed118367ac8993034d0e9e52483a7146d17863e781588aeb44b4ab08b388a6f293c50e8a488a670b1c6d4800305e5127630c84348873144ca69966f093a10e203dc08303ba01ea24ec45b04611236a968860857f0afc0154485910a4962241c415074703944c94133acd608ca096c0d7074652c4099812d12820afe2bd84ca8523021c48a41b3abde28520c1c151200104fe4a88229037d02f698682bf06ae5432057d62d1d362f7a040c02905aa037c06b848503660a441638081017a04fc9fb8687015e12441d184cf030642e424185332072124488c8e0b093a464487644839016035c098857b09961dec255418385aa037c06b848503660a4409f8081015e146c248853d0306139a0d9c1b32a95060e289848308b61b4424680fd2ba215a405e80d7074624c429b818309f647d42abc0a72c5514de3f181be8a6709dca2d831b01ca07a47d689932536002488b820f0aad0a4605784910a7a138c09f8290890b020409f82d501be4fdc05784910a7a1c242ba95d10906573c27390f88907) (q (ReplayFast.packedGroup 6 0x520204fc2c7072e0ddc05980ab1de6203416b86770f4a38ca03dc53d010201540c682d501be0e5c1bb80b3013e132405e95cf027a01ec8f7812302820f64209841b01c2464414c829d06ae57bc0bb40bd872e0ddc41a8459015639d40698163033902ce12180d1084602cc05240af81aa0f0a04fc05501020b5406f853d031a0ddc1cb813f027a47bc03d809f017a05dc30580af03ba0a5415f40bd9242301c2bd802b021a021caef409f8a7a020402a818d05aa037c1bb8397027e04f403d8123013e159436c80bd09ce17e424580fd0b4a04ca05ec055013e1b642b28081027e0b5406f853d031a0ddc1cb813d00f6147409191ef017a045c2cd94f3087a03f42ab40bd81c6021405e41178a7a02040c682d501be0e5c1bb84150f7a464495e813301ce0a6407e817a813f14f40408055031a0b5406f8377072e04fc09e807b024647bc0bb8921013e139c2fc8117142a215c420897103d6247208bc08105aa037c29e818d072e1b0408b8f7901c60394372843c822f14742a1885f10c244b489883a710262ddc82c8b36813f24840a08117082a027c8c888411429045e2f994730ade192c77d409f883610548e8919110820a6c178931d048a536c21e407ba3de20d43b695070dae027c30782c52a1a0bd4179802f05d6090c01580d5022e01ea09fc53d010201540c682d501be0e5c1bb8513106a116405582d7027e06740b185690c161ca4057815b06b2077448484231141058e16b81630be1067616b839706ee0a4432680e30106039404b84cb121200ac4ad815a82c70b5c2ee839729aa136ca7586d107b20f9c0858443110a206a09fc2d501be14f40408055031a0ddc1cb80ab05ae177428980d30db253548c585f901fa04cc09f944f03fe0b94608808110c2058c3db96111c8a596c5db41638f6e0e440b2837114c904fe30680e51eb104ce70387b707225982069c2d7090a57443ac40ab906a1db4a8386d70c1e18bc017809f058a543417a83630216090c01580d5010607746db409faa0e183c01789f106ae0f0c06880d501c2215202ac055013e0b1cadc959d0a7a20d416a80df0156177477987010eee165c513892706ee3c144a6828f2a2236a404494848157567404095af0a7a20d416a80df0eea1db46f9954d0959027e04080552b5e56e4ace853d106a0b5406f809f011a02ac2ee877706ee0b5c32685ed1e120e2c06983570596110c9ab80c12b55034eace853505aa037c1d280812b5e132434985ab0dee117c72740abab72023416a80df010256bc264853d0eea1db46f983770a2e20b43eb819d0dce555c3838ebb05960304179829d044a106a04fd5b92b3a132429e8f0501560e942ee85350eee0b5c04f80d301c603940998993289e06fa069c3770f7a104caf7859b07be0b244b0409fa8e61ef4a27809e81571dd43b68377072e1ff43b48eff013e1ef4003944f0b9a130a04fcf59034e02240e2405580aa020416a80df01560e9404f82c701a624f40ed8597290240f40c093c5277e025c3aa40d3813e0b1c29e805509c6034c3bb8377129a304443087b7027e3de4072899302660bca09fc51d0f160f5c1608afc81a7027c16a80df0ac202aa04fc2d501be02ac1d280810a7a058c0ea877706ee304443087b7013e06d405781dd01a60a4479380e50266038c265891d05e504ce7f3843c81a70204a7980fd1c76150421640af836a08b4115859d01c604fa04fc53d05aa037c04080550156058c0ea877706ee0e942718835013e07740ef80af000a034c06880e3051a242414893ff0be102be60880af10c1034e0ef81dd1a5e132c00285f105222424122864b0879027e040805505aa037c055853d027a058c0ea8777182221843db8377074a20d442081330182035407180e10f3a08cc1b192a90e1a027c9d891d92b4203f435c80d31b820ce40b240d38f6e020406986fd04ae096c52e968314b504ce16a80df0156058c040853d03aa3044430829d0cf2459c09985f11a5e02be05387b711aa02ba0b1c2d501be02ac1d2853d00aa138c04081d502c6001c23b80e301ca5144a2789932b624bb20b1c081015614f402a81d50eee0ddc27182010aca058c07192bd08ef223423b416380aa02ac29e82d501be02040ea877706ee08042b283a509c60a7414c874f06ae2094a6081632a2a151c0fa8f788403020416a80df074a14f42718841142a1b04ad885f3040211de7bc85468403020407295010402184a0eac75f031902ae29e876d0a2e1dd416a80df072e015404081d508ee076c2cb9481015606048fc80e32a6a3c7a23bc2c706ee544c36784630e0a07a476a81812a21118e16383770f290a8e0c094dc83ab14f43b687fd05aa037c15181d508c6038c0468951231e0a72231c1d5054607e40408055027a1c2429e876d0ffa1dd416a80df06ee138c0ce83e30be2077c2fe419d8ffa145c3eb882d141a019c0ce82cb0f421bc417a41d585460154384853d0eda1ff428b877505aa037c1cb8377106a020414881d500fa038c041808d01ca132c48e843d08763f9c20e82f305ea1d2407e84630102589416a80df0a86217c4318a2d0f6617846b84463ac4a14f42718ac50a86217c77c8523159d07561488235046607740ef80970aea24840ea42a38a7a1db43fe82d501be015427182a30bf24a04a45829d01aa038c9ff42a380aa) (ReplayFast.packedGroup 6 0xdb488786591056110462b436d866225241b684cf06e720ac635436d8662147c0b38029057e0d844a4854310d61e4c7068c7086c325244158b9e86630c344a4800d0662061463a4331929200341868167066e37fc4928b28861b0c344a48a8c861b25246548e5b001a25246584269817623c200bc4cf13de005c1348860818b22ec89687150726375ca8493d30e8a064c06242a1817645b2105c659184907c68dc86a281bf217c331409b94263ada006c055001a25240f8853901361f6433a80df0052058c06480d710f22c043f1820b078604b2105c32d18b507c64a48a8d0866037a00ece330981003602a800d129232a2006c00d003a25240f8401d803a252400680df0416035c150851d005225241b5830d11ea151473d88610c1e44c4a1d832d0d820dcc62c430d81ae0cdc13142a1866e0cb45938fc718c5082e01480bb1292003406f820b06d610cc28e912111ea39ec4308a850c1e1edc898911f287603f43ad420b88662a3a0f8c20b195d00364a48ca9003a037c01482bf0866252400682b5174d00360148949001a2a3406b851d0a8a21843db90d7014e38a419894af061a391c58f40df801a2524638401d9292037c04d8a8d03e225246e7801c83e3252400680df18e105ce5918172801b059c014800d06f2020495289490d5e32ba006d09d129207c4006820b80aa400c5d3400d80aa003465441f192920d820dad56703b605fa0b3c0df1292026c00e87a31519003602a820b030a1d8c0068ea102ce05de0b18c9a82cf1d8c33a8ea10052058c35286370c5632341948cd6801b059c36e876300520e9c0b1839b14a62a1c25c800d0369059e0b18167159e1d8c01483a7097200340f882a102ed059e290802902c61d8c1b6841d09724f4400684af03e20b2c31b843d014e059c3db88610a86039446495ba883b35bca9589ba8833170c19043e780d204ea172c41d05c900369e8800d095e0f2e2f5863c878702e46e140bd86ea1c4c0908453020a526cb2987b5225a212429180bd1d7d0efe30e8a5687771174a0c43a786f202ec6e283b4803f2e9c65783712c220b04b1680fd003e32421c8c10318d10e3611886a48717397c60c437b8ce21a9a1b9c7b71c7603f405d9502861b23fc21e42bf8176191c1c0914e82c7133c28d830d02c60afc515836180aa32ba0b1c4cf0a36058c186c4a30a85058e515816300aa0c341058a8f11b232ca186ca2b02c601541868a7f11b231d2186ca2b02c601542198a8c82c728ac04d805502c606140648e2882c706140b18a2b00aa31c20b1ca2b013601542678cb1061a51e45a68c6102c60cc215fc0292c8a0afc943420daad208320cec507033a29d21acc2b716ad05ce1578172818f17e488040c5888e031c062883d0f0e126c3588456841b18fc10682a101764b7a1a1c71d074a097c9af88011816183c32183cb005e44ea1a0c3a5108104d60fc813486730e749ef41f7870a07da175c37712990b9629589b283ab003c0ea42e3808210f2165c63713190afe1a08372854f56741bd42a589920d0a150c65f03850a46adc944284bf02dc2ef425b82ba13e212bc01d1809037e16a80de816b02d441d42498b2e2f5a110c71b0e5d08060fc841883d70df461941df82ba37da0eac01306c1073629485b680471c7c01141bf8d8600220daca3b14fa00740e682a50dd50676283906882ef26e45258a7702ee2a820bdc521091a150a0bbc1cd209105ae43b85a882c71b9c632415b9cbe314209fc2a7140d04ce81890f7092a439a091c23904bd045e1cc92fc817b05ac222849e815f44b4a8440ab85da19aa04fc2212146086c7be40818e3a0e949af837d01760204b1c8c2e81030df411e80bb0166177c13886bd015e00aa02ac53d05aa037c040805500e2063202ac029013e02f402a8117024602ac41482a1058e0ddc1df8df28157048c08b80bd00aa5914099851309ae133c264873d08b2398c39380ab198104ce4138f088247045c29080bd06ee150c4308d9100aa0ddca5382d501be0e5c05e81170246596c67441238a42150c42f88bb225a2184b2d83932ac254249e98745046e046c2d8913110261ab4898871306ea24044098d250ffe163c2ff8780822f02f40408117099e56bc2368e63159d045e05e8117058e0ddc28e82490a85045e02a8377294e02f408b846705aa020428e854310c244c45508ae514c6239c1c6963112024e546f386210c2a16c41714117810213ca05ec05506ee529c05e80552c8a0b5406f8117016604cc09f84cf024635ba09fc2c70a420e5c1bb854310be2184a9f87b717f65844b1680fd014e4ea496094c10da2000c18593bf000a229c0f48ed5053a046406093f482671484099890d1ac104ce42f88612a7e1edc2694117817a0154b228117027e04cc267873c82675914099413f85aa037cb2280b30266048e264812300f61bd40a08dc88267596c673412389ae34c208bc96d0a8102f602a964501022b8a055c7c313ad027e040928680ab0154014407b88ba39da02ac53d0102063416a80df072e0ddc1da80550a7a20d404082d501be063403d809f01560b1c1cb8377017a076c2cb94811c8e1ca418880d381aa1e7205ec2c7072e0ddc05995ff08c61d2c37c86ff277e15ec002802b0c16229a055c53d05aa037c02a8081031a01ec16383970eda0b140ed85970776))) (q (ReplayFast.packedGroup 6 0x3f448146938e2a3ca22acc0330ab119f628889c88cef14444e346758786345c3b58d7e8cdf0ab415484628cc7198c7b18f688cc723dc1fe83f7211d138e0c384e3075603222bbc1850191138e0c284e2896f12dc2bb850a8c9b00cc25141a188ee06842574637a9524ed22efc5a105e516c62b2948889af40ac0a38ff686130c240ab81551e790d6e5c68a590c362b0a188ca61157d08e679081571b7d07de1ad800305e104de01982a1077a183c03888cf0a3504c628e80cb0a8504ae0c5812b065214f2095d4a706ee062c25740c98b62177c26b8333095e04dc26b8333095e00cc2ab85b10bbe11dc064837107120b6c45d812b11c60f5a095c5970dce2cb2064c5b10256135c19984af0bbe0b1c1d0803b0cea032471b8955278e06041a4835d026100ee1eb84770066155c26b867d007659544044131858e19d40ed8e370b2e2554188829d032e5302095c3c309ae0ccc25785b10bbe00cc2ab8777026204dc23b812b1646145a09bc03311d6155a095c3c3066612bc15a8137025605540fb83d70b2e3db485c808d11d107de0198557070a593209bc39f0066155c1638e3729020f5c0e589070472197440387eb03ed04c626b8333095e00cc2ef82c70b6205440a581311c6e18dc1eb41318066155c1e1812b0a2e2c8c32684770a4204bc09b8662825700cc2ab83c3026204ac331866b88ee186c48146638066155c0cd86ba8c9b00cc2ab8527070e594a325c5ef046518f60198776885b21ec1198f59085900ee2a284d7007611da31bc4d70eee45cc1e1462186fa0d8c4848da5016e185230bc6191205147e1de8507136e147a30ac34728d905c629581708c270e8422193c68c231c6cb07950711510536293812113a1002e005814c8c1b002caa9440580161012019c00b0065182e00586c68793002c1e445ff80163d7a2fec00b159517860058bea8bbf002ca7f45dd80162cc22dbc00b292116c600594368b57002ca5145a98016334a2d2c00b125915d60058b948ac3002c539455f801631222acc00b1ae9155e0058d788a8f002c6a14545801635022a1c00b182915060058cc48a7b002c66e45398016337a29bc00b19c1148e0058d5a8a43002c6b3451f80162af228ec00b1539146e0058a888a2f002c56b450780162b5227cc00b1a2913ce0058cf289c7002c67544d78016344a269c00b12fd133e0058ba28997002c64144c98016323a25ec00b192d12be0058ca2895b002c65244ab8016329a251c00b17dd126e0058a5e891b002c5e8448580162f6a23bc00b17d911b60058b2088c7002c57b44578016291a223c00b16f911160058b7e8883002c5b3443380162d72216c00b16a110760058b7a87af002c62343c3801635ca1dec00b15b10e9e0058ada86e7002c6be4371801635ea1b6c00b18950cee0058bf08663002c6954287883e1142117c3930a5a157c45f87c30e8a05c4373833a81170db40ed822f035e022c115422f873a076c1989567045e0c341a3831d249a0db47e382871e0605fc0688e3320850a1e0ed828686db0cc4ab3822f06da16f478185f086db0db40ed823286c3152428542cf9fe209967fb83f11fe508be0ed839d066258e411e956706c20c2c4f682cf04ca1a64117836d81c63f1a167cfc701a20cc413781af073a58e411e956706c20c2c4f683791c22059c167866f1f8e38f40ed836d0d3a08a4ab5924d095600040c68f470a9e15242b1436d866209bc0d7839d2c7208f4ab38361061627b41bc8e1102ce1ee47e38e3d0d521dc42a8854b2492302a1b0c6392aed0cc60708fc6861b08f4aba914e854b1d8425c42698022003c12f80dc84234094b21902a803b1c0400e420b843e45120eac0a50281073e243841308ba09ca0bdc885053d05de2cd83ce82cf1c7c390806682c72a5c1958aa4825b2a7c1958aaa8203167c48d40df9c9a17e206bc59f045217d202cc05902e101fe005938d15b5015629283890e2a0b6c89688bb2a12375c3a293d30936111c41e403b9c36287c6284029870e0da403f401f877a0a94afe8558802f002ca8f400d8cd2082a005c055002e0614014894900760dd4006851f02ee035c731800b1502135c2a182112cae218430786c10f6e2642005c167001600a4006851f00760f5c1ba801704d259144a493fd02ca040407f80c5115a007a06bc00d0a3e00ec1eb89491921003601d83750052002c0b18949001a2a4464f852107ae32542898e6318fe135c0bd965701fa1b048c5403b82ce00a4005801704d259140b18949001a2a3c6598c9d175214841b8880527fa324c0b280fd020203fca7580c501be31f200bc02902ce252494380d7002e0dd401d851f07ae05dc09680b901ce010c17180890c1e084426484d703aa31da0bbc00b02c6073a01dc167250e002c0b18949001a327c63a910f1bfd005e005816700524a1c06b894902ee04b488780b901ce0b8c31d877918e5002e186818506620db4186894902ce002c63794790caa00ec5d280171932443c62f400b8662147c1b6830d02ce002c1b0910f106625247de8c5686c325241b9400b8662147c1b68375100a0c3401484291292059c26789ef0422217c430861b0c2e184445d87b722620d840b28e9b102600ec080865528f21d0c4b786ef0dd2002a1b6c30d030a2524654833112920db44158c7286db0cc4186894902ce) (q (ReplayFast.packedGroup 6 0x4b468e8aa306562932096c2230316097c38e83a526be302c11e8299068602041be827b0d8e086403a8b01012e07748cd830d014e0dd46c2816304f6088c0c5808106fa0d0c1d2825f0e3a4d7c605919b061a029c11e82990d8e086403a8b0103ba0dd46c280971b1a04b2111c25f0e3a0e949af8c0b047a0a641a1808106fa09ec3638219012e07748cd830d014e01c411184f90a720cac2234223844610cc279832b0a81088e6c683c284331b8c31040a381460d8a0ffc3a50886100a0f3c44d1cc107164818d30809b062c02641c38ad2414a0dbc29912460a720bfc167114d04a609484ce815711dc30d83c2809b02ac02680df82fe0cd420e404d830a145c026954d06e101360ed804d072e570431486ff01be4b14723874b01c60a6c119822b0b3e221206fc1db2b820d246f1861313b6038c2f680de83671444019404d809a02ac0c581b327c205fa0d9c1b3031600cc026833927c202ac0db93e10bfe4f840e18eb70f7e22e44268476836f079c0559237047a0de437180e301c23b24135800300960c4c28241b383661d8c0c58371030a062c02693e1036e145ca9f87b51d6d070e19a8446836f062c055817f82fe11b20d9c18b00660614026833903d2079c9f0839d0156489c3a983b5068e0d9418f81190d4a183c0e1838d036e1b040d984ad0a3612ac9b29508836700cc0d941c3838a07fc0d9c335088e115c0e18444809b0e74055804d076a062c1a3831d03b606cc20e41ff8a36132c25587e71d3d0716251849b099e0cec0e1c52b07262c4a0dbc6bf05a204ea0d9c18b02ff0cd42574129895a186c654404d8252025c1d9804c8287050c0bf966516c105fe30d861915e1050e6a38af90c462e0a04bc39d272501360c58033025202ac04b8013038a0134069817f03b6050a0bfc18b006602ac1ce81290532038c0d9823304561a740db817f0ed906ce0d981351eb21a7499f85e11ea904d622384631c3610ca094c28f0251013604b80130af600140e2804d1bc60e7414c89ed031600cc05580e700860b8c044869b15d61e7cb47860b09d20a441e49114809b025c009857b038a062c01980ab01c60a540e1843d0456183c5758135009a1abc22341c3838608cc575843c838b062c01981850caa0e74055823d0dc6066c4f6914f04d61af44ef860f0d3615cc0bf83cf018204dca6f872906e5025e055809706ae0b340158c0b0166378c0e2819b1d9107160c5803301a6050e23b8033028506ce34d864e82870cd42238e1b066a10ca069c4ad099e386c2654097812e062c01981850caa0e74055831d063e076c14a828f02321b7c1b189ed0e3a000c69c814310221b04a9480d301ca07fc08185068287146ca1084aa81a71b043cf83e10946549426740ab873a01c41bb82c713d2062c01980d301fa02ac51389270b2e079c0a1828f04861b0498993310a0e07fc0728043000a47e495489ed0db208620a1c0ab144e07a411189268157062c4f48071038a0c6405581b308ed02ae0e281db03ce034c07e818b006627a41bb8071073a1d2c14782430d824c4c35993310a0e1e7c3b681ff06160394021814301560f8406d84a28487076c0f382c705e636cc29941c581a6062c019818513d20b1c1bb8071073a520414682a30e96090c8f2921b03020bcc3b6874b0d3a1c1411985690389090e3a5839d290200cc25d84b30eda1a7420b80e300860a641218e3285470b1c0c280d304460a362e28703277e492a069c18506ee01c41ce828d01a617142e6829d01c616fc15140d386ee0b1c14682f50d6653040fb818b00660e7445388850ebe034caa442a3858e1c0c2e6948104660a8a146c377258207dc513892703ce07a41e08983051e088e0c58033058e4efc1bb8071085a07dc96082f50ebe0f0451393e11306088c98e828d01cd10b60c58033058e4efc0c28377073a248407e924b1c665484086950d0096010c00286c1085a289c9f0850703fe57bc0738167051a02aa283c0db088d10b618c84bb0966280c20bc417085906ce0c58033058e4efc1bb80711daa249c71b81e90eb2141c3af80fd1206036c30786c103661a8a3afc2c7073a07dc96082f5298256841e086d1114d141e1638e37124e062c019818506ee1d7c22b85070c36364c48180fd298220743b6475f858e38dc0c5803300e20e743b6880d0a4200cc1bb812107861074159861b1c5e406c95494f48eb7048480c475983161d560198556864b0e7419245b58b6a4afa3a1c10319511cf62f28f4e84cb135c1328ff1028e408a132c3f104ca051c81240238e7645f40118df489930414264472f8c82247a19fc37d04de0cfc1354729919e12aa393ce410f7e22e41ba8f2d19e9030e32d93d52842537c06188be818b14b406242d38c320dd416947218be6101c2fc4355955a0d5461346ef866e345a322c64524a91b961cc831c8ab30dac377454780660ef42a38558801b1b940068d1a8e2b1c5438fca3f160a00945a44715961e2e040148a4a8e131bd45a2470787320c8231ac3a10c691bf60c092688def0cdc1978cbc840b081419b832f19691bd619b832d16691bc632c8c528ddf45a44bb46eb9d063e5446f46e5801a197461546dd96be292c5c087c7161d0d761ae892a8a8f151c3e3855e8d8f08fc05880a5084a3b6235cc33319511ac62988351047a090471c93208d5f) (ReplayFast.packedGroup 6 0x18c403384a900460bc41648973094a1cca011c5cf0b8609ea000c001033a028401180d50dc6034411e87cb036600cc1c080b704be1af48a785530c62367439d4001804603540688033031600ac12d8e2900460354068802b04b600040ce86e300660e0411e81850f9606cc38d8909123a0a5c07d81df027a154cab140fb8046096c05080d1047a06143e58033271e0e042b3856f0c62243c136911b01f606b409e85f3074900060ce80a10046035437180d1047a06143e5803303660e0438d811304d22474015800101ea142c2138603121e03ec136419d8a9200ca050c02301aa034401987cb271e06cc26c84df07c609ec2c385f10ade109c2a486e3036600cc1c0871b08fa10d2011c0330046136426f898f036600cc011838105221b8c0c3871b01ba02842a9854903390a460d9827b0b0e00cc01184df271e17c42b787cb07021c6c00c842701c2154c2a49639033b11f439d4073833a04844944023806606cc1c0843505c60a4401180dd00e610cc0d9802300661f2c1c0871b01c2154c2a4963922fa18c4213850b23fe119426e827d9e02049a011c1b300660e040af80b1047e09ac13e85530e760b9c011429185c610cc019938f03660e0438d835106a60a4405880a10d7a154c2a4873b0a1647fc23286e109ba12948a285f904f50a46171843303ca00cc06e807303161f2c1a9827b06c20a441d443618366161c01983810e3614c43ae917d0c620bfc21387510a1616349e54291885609ec1a983610d9e00cc9c781b30b0e0d4c3e5871b022238d42fc85f309ba15bc1484361806606cc13d85870f961c6c370930b0d6a109c1b044358aa61cea219c0210036037207dc501084e03ec177930a846b1a5c11a4309878e0c22216c1af11360792215c1b307021cec2a98032882f062c019401f803e106c093432b8656342a20ac74307220abc0844403824e17e400f43f9829e40aa1f0c1051a090f560828d5e879f1bbc5c043c7828e053c0a58f42874f08a42fc43a5896209ea1c6cca90666345a1b3c8e50e5626021b2cf7b029e3d2a1b1c1ad037217e4934827a86b314042308eed00550d0e5e1876b17ed0cf602c897686630cc4326433587aa049a198c7a90abd07c63be81f0865f0484a108d628657133468041a183421072193c53d065212ba18cc6f70e110afe1bf8767284d0a3e1ab924c851b02343254185830a061c064427b882a0fe4093420d878e049a0e2c3b107660d8a0b9c4f71c4901661c3964d100e2024896852b070e01648d4413f8c7e1aa2093c1271a6604fc1068cec827f062c198412789c60cc40c58ced024e0eac198813f179e0664711413f956a04fc691833102e634b45188665186105ce09f861d1a4504fe198813f031633b4093875d13c6139442c82be824f34c4198812704f605ca093cbcf038a34b40938e1b1a45049e198813f142e062c676812709c9071619884e3156a0a3c0e2427b8662062c67683191a5a09ec09f8d29051a4b7482c860f1d8d0c66198818b14621d8461883271c261f0cac883191a510c9e67682bf866631ea13dcced070e348c70d8bcf0e4618642ac886d04f62d5415780a718621aec0458326827f0cc409f81c5831633b209fc3ab0662049c2718ab5038a2f3c15f8d33027e34c43ae83198972388a09fc2bf1a660e1c198964d1a5a28c409f8c30838b349c96e860f0c8e04140e242bf870e0d9c18c8b5505620ebc403912d1176375c9e980c1089219543348c31053a49d484c420d89c62ad419b831916a9049e198812702e7061c55a4127866227540938d33041a26043b0875d0a5634b46988173051e0ccc618808118f508360938d33070e0cc4694832d066637b46608c7b225a0cdc1d0858316aa34c416d88eb179d049e0938d3109c62ad4198802518620afc5e78da11a5a1d9c31d893a824f138c55a8331045e34a4093802519820a3461880551a5a08345e7431987560ccc7118c7b08620094618431389e24112186c335065e315a171c18700650b4608184c8854740ac81183f120490a562178ff08523109c2328360851b3304271828c851f2c8c5e7428d956a0e1cb268333051a1f0c404961d12ee2f3463c88eb169d0a361b587b702ca0cdc07e8387066659345e78e13163238d463d427ba79a34c2121c3a52785088e95c921083a30b1c1ca81d0843315849b483a6840b1d2cae8844283bb0ddc960416390861edca4d8105099a114c19e842b100504b63b38624812f01cc8fe408184be1c741d2935f181608f414c834301020df413d86c70432025ca4c81dd23360c340538679025a14ac0b182051d361ed43dd912d105e12749e6860f04da06ec2f988d723e2521459942058102088c11e871d074a0d0c1be827b04be4d7c60586c70432025c14c81dd031608120b1c2230316097c38e83a526be302c11e8299068602041be827b0d8e086404b81dd1a3a058c5b0832b1991058e09683430446062c68e852b074a08f412f871d26be302c040837d04f61b1c10c809723360c3405390d70f6a1eec896882f02c647c467241638686088c0c58d1d074a08f412f871d26be302c14c808106fa09ec363821900f252640ee919b061a029c33c84350c1e09b40dd85f311ae0fe420a83591d5504b6111818b04be1c741d2935f181608f414c834301020df413d86c7043201d4580809703ba))))) (q (q (q (ReplayFast.packedGroup 6 0xff60ef8d0087f7302c45943f7a0ce421c0fd90b487db0fb495943f587da483a1edc3ed07b5049e1fe812687e7175409343f187fe049a1f7c3fb024d0f8e268812687530fdc09343a587ea049a1c6c3f3024d0e061f8812686cb0fbc09343639bf64b721b0c3a10dc9007629a801c86bb06cca89435b86ee0bc2144c2a9051103ce28a80f286b3016c2da41778d3205da080c5c302010d4e0d98e92869b06cc2b642bf857e00ca197c55b006507de1a681f6865719dc01943118cfa00ca173c1b32c1d09261be8248859f14b439c42c982ce24fa151c1670ac50a5e3b088de852b0cdc5af4291866e0ccc1968b1484db3fe414a8f9284d344fcb21801e84cf35a46858be51b4235c2132cbd91ab2354c6d08cfa84bf18dc75b40ed8a5a03b212dc01b0d4109360099532844305540b741758fda05d210fc3750e261534426420ba4ea08b20f5c2b7056a0abc57441df89aa049a0e7d17d1bb61cda0e3c51706e214b429e87e9095d06f643484950926407a0ced01310d2125c84f419b86b60c420ccced30df647fc9fc84231c65061e2e780791bc1054e2de85110aa62d2c2a484df0be21a6439b898708f25062087c087010600aa084c021021d004e009801b011d026618c83cd0b1101ce0cd8f50802b137c2408127227e0b3a000c71b070206cc019938f0002039403985490aa6362439d917d0c620054b1c840f0bf20e9c043808304d6087c6a481df08fa139200ac07300020e040d980330aa61cec6c4917d0c6215240729639030e1c6c00a84d909be11f4240913f024e109c00c80210276099200ac09900e600041c081b30066154c39d917d0c8603940c5938f002a06644f386b1239e09ac37081ad0631005604c8381036600cc03985530e7645f400080e301ca062c9c791ad0d02500411e8015228a0c6204cc381036600cc03985530e7636248be86430a92000407296390e36026413586151a920d7423e91ff0dc2042404480f505e104261c081b3006601cc2a9873b22fa190c2a4800101ca58e438d8d89013209ac6a4847d23fe1b84597835d01c6139425284a70ba201ac7d48358813301cc0008381036600cc2a9873b008a0264084898102a601b48da808f035a50020a9cf15024d042600080330132049c0398553227e3c5204cc0330002062c046809903320c6204cc03300e61374000808d01c6071a039c7cb006604242a589e30002038c072818703164e3c0d983810e3601cc0a98087010602341ac812706ba45141358049071a38a400a80991d99054e01989e30002038c01981870316054c00080e30066061c0c58355002a0c620a9c033271e073a039c03313c607ac03980330212152c4f1800101ca061c0c5938f03661c6c043808d024e44fc0ce8153037a04146b18ac51aaa196419741bd9fe63fd41f78ff0833b044c07a835d228901ce01981090a96278c00080e5033a01cc0de804303d6020c10541eb8002038c01981c7830e062c9c783cf038e073e18c8337002a1c520e3cd0b155a347c09080ee837b01cc36b848a80e7000407281090066152c0ce89e3030e4e3c1c0953300e6122c369872b04de09c40e38083043d0676b1c81b307021c6c010845d087d04260198001036615542978109011a049c89f967882a7351c6af8d171b022b743498d68821300cc0c5818713c64e3c0008d8903661554297810901c60c6400a86810dba0cdc195800d21e5052668793b515510426019818b10b2162207dc6f10cb6236a039c0b7010e0224022818104d6049c89f85f9047a0b3c1518681029201cc87940f38d9a470a06ac721003d026604c80d5055e302206acbfd14fe1f1c633409986660d52011cebd02ae052c80b40018132008c000809d86ca055c7784023813a008c3e581b300660e0438d852f11ca11641b386d706ba2804138409d804600cc0008187271e0e049258181027a01dc36f84130dae0b1c1b182f28133008c0d98001003e161c019818713c64e3c2458ec3090e1e4436b831303161cac18481cf0fbe04f40939305231e005433184551562003404e868b0d71008e0d98001003e161c019938f004617042f8809901a34ffc03b80a1aa2a0c2204cc0010366007c2c38033271e008c2e085f1082e17cc0c389e30f960e0438d852f07be155404c80a101a2077c318890f03d64c2a068c6e3033604e4073842d1816087c1d491450a0502860008033036614bc2aa801f0b0e4e3c01185c10be20f7c2f981870f960e0408980a10336044421680e6814300cc29781b30e36077c0798241270902660008033036614bc2aa801f0b0e4e3c01185c10be20f7c2f987cb0e3602640ef8d9b059a09049c281128133000401981b30a5e15549c7801f0b0e17cc0c38381033606f4073842d1da61cac04c4023870206cc068873b0e7e000420981270066093400f8587271e17c42de80230806061c050811315621d0c1c880fb0212152c06a41098826049c33182af02262ac4070842d0a0a03e4605810881f7104c09381131562198c14e8414814306cc00084130066007c2c3938f014217c206ac0010366104c09387990f961c6c285861f0441034600084130366007c2c38033271e17c4a0080a18806008c9d5409d9efe054c8784001806600040d983810aa645f40738267016e1cec307802f0a921c6c04e847d0a1603d432191ff0dc2) (q (ReplayFast.packedGroup 6 0x87420e822b035a067c055c377034a005c1e1847701563ba4017890307ae03f408283410262080c0bf93550a45087600b803303f2232474c83b10eda167ca3992b70a6a16dc10dc0170aee0bac19081812a85080e02685770bce0b5c27385fd001604f481a4131802e00cc2d88a2903fd04ae00b803329a103ae17b921b11f9031676e9099018a080c83b40c5a132083c10d821d00123ddc4de90de802f0cf40958016804b15dc232851c802f0dc4202833d0eaa005c2bb81c6802f0e4c19e80c90eaa0dd40128477049e22fc3e1813127a61d146eb9509133a0e5c32a86e7002e030414f8357048a0edc3078903279a24040758035115a22dca3080c4876f1d541ba837705be25442e180e7014e57bc74d80670f7e1afc45c932c849f0dd41bb87130f6e44c474d8901049e1fe41618e4482631f0c6eb94410aee04c2012c7550cbe009218ac3150d49009606483b72a7a00921dbc5451c3611da1bdcdc70c1e11721b5c6670cc227d2091c545024611da19ec33d01920edc3aa8829009a0f5c1bd8405071e0dac6f696510f86133c3db8e9f2caa132a202c5770a2d0dee19e908301910dae20084bc816f3ea405b80e6867b03241b885770a2e0134012c02507ad0ca62f2837a85c34bb414f42d980661dcc202423389560ca429b410788da15f42209241020e3fb2025c22b0466012c9ee419388c2241202cc059225a0b84403890705b10166591805904ee064a02ccb9700b2241a170c7c3225a201c77a89770666352c5d38afb058e4f147224193865a58745918333176a24d45d38be5067a1c0417040598e260dac1c3880703260162151c5e90d3e1a7412382a2880b1014340855881f703ec7b94419892e10642f844978bf206942fd44758e5e0b9a0e6c3751e5a22d4447882f115a461445d86190e26107c9da86590a5236348a981cd26d24dec9ce883d0d22112c05483810932017406687af07b5114e1c388e087ff089c3d8438d84f20f5a0b1d09107de428a0acc4cd020a114c292812107260f14b2889ab108a1f0c3e286e90f6e210c3d9878d11aa11d40ac849f02c6165401c838d07ea1e14364435987260532095c12b01910c3624e81a5231d06f64588496833b06f40ce429185220c32106caf1041a2bca195d17b237a1c641f64305903e0ffc87842df8d461a3c1e14259885e09645ea41f38a9a43420d2c59b0bd617b427081a5044e49d42a183a90a8207cc81f82de83e717b40d29275044e166c2a08543075213842f581f306561d2c16fc2df0d16154c1e142df89ee3e020f9c59f001216742f681a524ea089c26a81f9094e1f4c44c83a909c2161435682df0d96119c93c41a589c2167c004859b0b3a17ac2f6856503f20694866910520fa00fc98087cd0d0607cc73082fb1efe3f4c26283590ace441a0f9c59b034a1674882859f001207e4866803f26021f34341907d0bd617b487080631d1e07cc9418592834b06942f585ed0aca0c147308e4c86b30d647c084c5024e442c74190f2875b41d486783591f950c162cf80090b3616740fc83050fb646f42c19090860b17b40fc81f3a12241ac84c836500c6219c44590a1075a405417e90ab0966491a0d2c1f90b0a16742cd859f0012094c0d287d10fe61f3437686830aca17b41158e6109c217ac18281f3057a1a2c8718e8f20fd0c168ae92b90e961d0413b82b907560c1431e907520ee0d942a99078860b3a3c87390e5060a16e437941a58b0659dc0d244e18b3e00242cd859d0bd617b42b281f90b0e08ac730910921aa420485690e90b06094c03187cd09c21a0c2ad910c8b2709dc95c91028b0f17b4113927504f9150e2a190908b0700fc35b93012152094c88244a78012129c98084d48ae702ac2ab456d878600cc23b861b0aad159e3a5915c87fb077c42783fc8ac71134a9343a98ac643247b883a92181158e2b18127071a43722b1cf7706ca3dea2a0c541219913de27b90ce8ab73a3c13b92b88ab3183485d454d9f06049c87a45439ece0e3484c4541a1c20e347bf45399552047c65b45338d4e025c13d4515811a5462188c6d70621144652e8acd1b422b4a283c52b12021f048f8450386d2448a27cc63705810fc686a8f8707e2440227bc38d21c50e161c28a6d1c3629420b9c76102e513ce5d3885917b913c65ea91dd17ed13a61b495d689c7443432e86f089ab43947c1838d21a1028e051850a89a315c42b286c5039d1326a0092668953164c2cc90cc894f0024b1b803f1ee112961d788090f6e52745ee964d1ac10e26a7992c10bee0d1411391c881db0e24076449d8d3a17e224bced5012a289a0c6c9e9031912560128372890f17ac793407f917601fa23cc5770a2e047c29e44659cbe150a231c3bd023e14e222ec8910d75115ea1e896488ab0ca429c444d868a4a2a15dc39d047a5262099c1330576125c2499024861b0c345958329162d111e34f801e888b3f441f78fca8657434c873838d1f090a4e149832a887f14fc3368144886b3e5413d443380023b02216cc6d07b50a261898904850b16dc20e417582ea0a22141c3f3161d0a061428281050609fc80842819f660a047dc4285a01640741428fb48857384c3e14427827a06049259124851747cc729918082db03040b687ed05151056464841c8807137409643ffa1c20d94866433b9dd2169419d80c30935) (ReplayFast.packedGroup 6 0x94019800307ae15dc256851b0016283c48040258006048a00cc003064d002e00b85770a2e00ec1e1860f0c32151405d82a10a2658e41eb890b0cba0b92001c0c90006005c019853b004a000e00582850032002c1cd857700e201bc4f480511de6060416f82c7000600ec1be80170066183c065802f0c9205f42ef40518e9e1d2c2ae4019801601c4037801901ca0a1476a888904f5006601d963900160e6c00c81b900a205f4163828480a300ec00c81bb00160e6c1be82710482045c1424019800600ec1be8017006609bc30a85df1d69002e001801900760df40378017006606b478580e5021e3ac4a18943d23de1c5a001c01900e200ec1be806f006602ec0019145035a50c41a880c91e160ed40878eb1287a47bc94689272b6252e2001c0c9007602ecb1c801900e20df403780170aee00cc0018051050a27a41638395106a1db40e29381019e3bcc03983c9001606f427390eb222611247ec4073807602ec0378017078615dc3cb868f24960982012c071007615dc0558e13117e1f0c10c93230049000e01d800304820d44038801700660a144f481d11daa4bf43b681ed0df20e646fd81bb2ccd000e01d80bb2c720df4135800313060a1200cc0df0032008401d837d002201cc001815f047e260c03880b1228a07bc069806f01c63d6420e40df807608fc1be80b1228a057c038801705b249142ee40db81c63d62069c03b002e00cc05ac0b50d8d01c601d8071019100ee01d80c9009a034c2bb80330aae145c283853c81a7005c2b6403b87ae15dc01d80df0066155c28b80db01fa040c06984ae81bf15d42bb849b0066128c00b83c30f8e397c24687c30f6e44c41ba8e9b1202204c71d949b014e183c36080fd2a061212069c01707860e3c10f8ee90586067c1ad406f80de034c193406f8192037c03787550d760dec0538d8e80df01bc06f82250aee034c1bb8457044e141407e80db802e00cc2ab85731205034e01980d30192037c037822503ba03f4163837705e61b0406d81db026200cc06f806f03b6034c0648017044a077407e82c706ee0bcc36080db0abe15dc1de838f13d21db42e19307072a07840d2816703961b8c4c182c9046e1b4437c92fd1286046494b8ef30caa05b469740d381be01bc0ed82250aee0f5c3aa80d30a2e55bc4c240d38eaa037c03781db00660f5c00b85c3020e15dc28b838f01a6048c26d812b020604a425e92d5120104ae00b866b0785048e019811305a2182c3298ffc81a700cc1eb806f01be089c069811305a2182c3298ab71e89034e1c78033106e048c06940df850a005c06482eb01bd041e2fc81a50be101be083806f01ca3c0c071812b002e00cc90885f30ade16fc09a81511de618d42ed84ef09f618f41d9843b043636b20a8c29d002e00cc0a84135802e041c03780e51e0604ac2f985bf0ade038c908829d006604d40ba81518eda0e3209ac29d0aee17f409e828107ad04ae037808d034a005c2f885bd031a069400b806f011a17c42de856f092e15dc0ba84e7001604ac0a8817f06c104ae2bb85fd027a40a2083c06f002e0f0c2bb8033020e04ac0d2808d0be2125c2b785bd0b8216c409a818d02ea17f409e84e7001640d43459036831b005c019876d0192038c2b1838c826b005c019813502ea1db48564175802e2774440863c826b15dc09e84e7033904ae083806f1ce2005c2bb80330bf20214095813d2346468409a80c9215a1db41cd853528e61674193837705f104d600b83c3083a0acc23b412b80de04ac0838e7102ea59ac00b80330bc211e4807900903f604d20bac06f002e17e4207840d0256041c01990ad0eda05d42f08479203505d6064839b002e15dc77d8e9728e612fc2ce85fd253a0a9c80b410780de39c4083815101923b540d0800882a3005c0d2808d0831041e03780170aee00cc0a8876d0c7a0e8408381a5011a463c24b88810319041e00b81510c7a0134019876d00de39c41e185770bf20bac044840f07ae54ec33781752436122c30582a707ee041a0bac01704463bca0a8c1190192005c1e18577009a27a41eb85170a5605441c781751626133a0cec307033a16a20c6c31d02ff0b341f3406f80de0322098c57702a20ef2055c017078615dc01983bd08c60dcc5b8855e80df15dc037839707360e541d88755082a08ac0cf80ab2756071a055c017078615dc19d83d680df04c410e841d00de520408c822b0aee005c0d68517009a0f0c29580ab01fa0544b298903071e186c2ba4151802e0f0c01983308197183c302802f248902ae098821d083a01bca408a2723b600cc2bb8017031a08ac0bf874d034a0e642fd82c706ee000c17a95a10156144c2108413223a57dc23e40ab826201bc00b821d083a08ac0bf81ad009a067c2bb80ab0a8d01be098821d083a08ac0bf95c1009a005c1018379035e091436f806f1de638cc2de80b11ca901be1eb80170aee145c1e1806f0f8e197406581510b7a0d8c2a241519f62054479d424584060de41da8131009a0f5c00b85770a2e087420e822b02fe57040d283c306360c8473289a7243a26c43e38544840704c4026821d083a08ac2bb93dd03ca11ca0bfc04d002e0f0c2bb80330eda0ed44f483790a2e0f5c9ee868103ca3732098c21d083a08ac00b8577006604c43b683b506f20ddc9ee804b24be558a098c3270eaa))) (q (ReplayFast.packedGroup 6 0xea415282a100e2432483c887f0b86089c05180090bea189c03f804100861b0c2ce8f03087a05bc245820d0af22eea038c0a101ca06ec038825521f10336066811b023a0ba2066c1910f061dfc3f087ad03b2047c06640a380d62252038c07103e206ea038c1a303f2028c2e981850752077c1f181d306ca01c4119828103e6053c108428187520a04a2f81551fe501c605183a901ca0bcc03841d381460ea407282f307c6068c0fc807f03a601c41d4828128be09a60aa8ff083a70f8c0e941f3a436095c6aa41a3834607c607280a181460ea42e0831303e622ac1f480a0834706ec15281a31f460d947d041bb814607c407381f32279068e05181f101ce1a1c0dd806b0e92089c0048e21011e00dc128827700860af43f891bd0d6e068c0818ff083e3028c07183a903e624420ddc0a303be039c0dd90751f96016c0168037001208a49348125829e408a02dc27f0126016c3438125001209446cc830f219a1a64867412584fe39c41148045049649a415e9023024a1fba0ddc0a30d0e0d9401c81bb001239c41148045103e092c93490771f9a4094049827f024a1fbc15e41bb8072028c3438251267616643e887d50fe646fc15e83d1036210bc34c83048147007c150806d037607c43be80a30d4d06ee150801f00da038c07281dd037605fc21e927504d24d3c3be850109f6108c30784c105da033c8cc8eeb01e200aa0f9c81f062604b4198813105fe0c9c0f9927509223dec83c809d091e12ec87b4331862604b419884b905fe43e2198c07f07fa43e2193c12d0626280c2ce81750db61ad498284c086271704b2181b90b3a17dc93a881f23720c4c115431ba60e06e2189c2c303720bbc12d42f98ade1594900863523410b7e0c08308843b041c2e185bd053a087413c84e318990b46347829d04f23132153c1d1236d08b684c8381212107067f983811fe1028e0e080a3054d070617c82d1004a007c16f872b05a2034c08b802524ea39849a795b10382116416192732b9a08b4a2f42f985a2009417c430da1de42847e78e8720f10c1e68e8bc31c3633d216fc2d1004a183c16f8131026a1a6c17c81b9003e038c93a82ed853a0bb47e082ff83be0bfa17cd13f003d0bb66288db118750b7e1688025003e032c73042d181a600942e0859b0d3e4c1c16f881f2c8606e48dc9305001e0c2407a84c0854f00941504255804a0ea4071802521ba3f3c150830d089d028e34f80cb020d01c6071830d00e243742278fce80e3038c2e98071061a039406981170062077c17c82a7026204d416882ff058606e477381c5050a116402186df01e22174176955704aa38cc00280a285ff061403f8ac51a02358c0768d6085a316fc2e181c5053a06c461d42a781ca0b4408385f9054e1164065808723f2088469b42f9861a061403f80e5159e342c196833319ae326c17c8497020e17e41d38d6927c2032ca1881bf055e2e5a17cc131026a35c40768d6e85bf1a7c2fd4221844209b2150c2df05410a9615290a085e7033c21e843b0d3e13ec09142e5830a1bf216ec00905ba3fd216fc2df05ca432a175c11520450b961b290de82d7433c86690cb05be49d41d6868302d50b7e15083a507de430216cd419048d0b5e067815f22990b460ba8107092e3eea164c90315c50b0e22c8256855305d4ae442a7820e125c73742a5a1320d9484841eb83d62bb41548b048543432486e838121dd064ead892668007064c001429f940a000a14bd17f00050a2e918800282e705cc0014289854a000a142d66d00050a06144800284eb0a2c0014271887e000a130c4030005097e482800284af47dc001424f86ce000a0c3c1870005054e0a98002848b47cc00142438686000a120c489000508fe29f8002846f0a5c0014015802a000a119c313000504b60968002845f1bac00142258c8a000a111c22f0005087e4fc8002843b237c001421b921e000a10cc4ed0005080e6dc800283df4c8400141ed9462000a0eeca17000507464c08002838f289400141c584ea000a0dec9a1000506ee52080028373239400141af93c6000a0d0d58f0005067eb2f8002833b3874001418d9cfe000a0c5d38f000505fe8c0800282eb14bc001416d89b2000a0b3c4df0005054626e8002826f143400141358ece000a098c761000504ae298800282531d7400141238aaa000a08bc5510005037e2a7800281a7152c00140cf8a1e000a065c4330d89032600181450c0214fa061d4ed0ea102c62a480028157090c001409ba57a1a5203fc18b000501ce9258ff280e33f1484c90a308920c34853406f8006143c2de82ff223a19fa028c0030a1e16f43cd403b96b6000a019c0030a5e17342e784c6804b154c0014019a04640941c0902a802f0a6c04b82988017300c001c0190192000c01d80170aee00cc005851b026e548c28f400b8192006402680030066002c22a84ac8017032400c804d0016000c01d953d046500660058003002e0f0c2bb80190ac20db412f8256803300642bb8033077a002c24a4019801615dc2d58019000615dc28d800b002e0f0c75b807f0f69006600580030076092c00b83c30802134c06184aa801700640018017078615dc064804d07ae002c28b838f0eaa009425e95910f8644c44db96550a890096b28852080170064064804d07ae15dc005809b0a2d002e00c80c9009a) (q (ReplayFast.packedGroup 6 0x24640ad418f80fe03ac2c4411d82621a9c33880eb00fe48141448e2881d7061408e80eb011a063c04685ef03da3b6c13d418f826204ac243827082db04c409582711b76220c91f870b046d03ae08e8151022a07b4098816d0aca17a416585a10b4618e40c79669032203ac9234191ac1607ba0c7c6a704f6056c0b9d62723f905b6098812b04e2059603f831882b714cc073411d826204ac08a815b0c7209c4316807f02ca163408e89cc82d71f3c4c58ace82cb01fc098812b022a056c31c8271046e1a6400f808d0631056e098812b03ba06bc03f820303da06140b6816b03da55940b287b5225a38ac0f68f6102b605cc5608a77125e298a0b9c1ed029a26ec144832d0715056e0ad8ae282db077408281ed02d734046b08bdd1a6e24bc61d413f82a2464208ac07f026204ac08a85e904e204762f78318822b04c4354410d9a962f0a085c387183903862e18f030bed035e26482bf032503361498296818f116c3598240815b16f411d40a99e223dea04cc13702161e4202dce9522e2270a027c167034100f60ba8151024500de06785c70f3500c67008019804a087c0e59100802b059c04c8037006200640bf850100b6013c03581f5216e05b400a87490012035c2148467007a087a027c16700fe00dc18c805b01c605b41728019006205fc21080250152013c0b9870707424ae41478298809f059c0b6807f004a016c071803701520c641728019006205fc210804f0d0a1714190404f82da016c00c8031004a00dc0b382e501c601fc04c8319015202b409f899300121a1c06b8673064a4a6cb4781f5009e07040dd40ad8d02410c19240a9853a1a9c13c8c4d0506440201bc05b01c6059c0b68019006205fc280843d0c1e00940c2807f016217e42cd86990cbe18ec2fb886f0b861d4414e80a9216e1b041aa818500fe0da413c90ad14d600dc39288ad225a587462040a980b6059c0188019087a166c0b6886f00fe09340b5831880b7016c04cc031004a05b40b3898f0322039a018c16d02ce026445880e1004a590c05480311f2a0b42018c09902ce00940588019054e01dc01880e50c1e10dc017847f2ac502a67ca86a68133039402dc025005900de58882ab05622e6200cc025013200640b3816d018e590c0128019005b059c13e401982ce05b404c8025021a039407182e5002600dc04781f5005a0114004818f00321d940df84a917aa09b408181ab0f9a3eac056805b1f9a01847db405b81520bac21780a9022a40b200cc01902ce05b4172803703ea135c02d859b0f61016e0b38037011e05b404c8025021a039407182e50032047442c805b1fa2437c02e81bb2145016e0b3859b0bee3ea44414037813200940b6816700d6033408680e501c61aa435285bd0bee167c7818009037e2f54adb81631f423f2c83a803703f6016a0b1c16304b23e8c7c796991f31058e8708fd32d3241f2066c06b009e059c0b68099004a043407280e305ca00640b190a3202a3f147cd909120d6426434c8093007216ec0d880cc82c700640b3816d05ca038c0728099004a0434027806b0376166c34c85f70362169c840821f20663f5c7d5809302c506ee8158fd11f4e432c86f907b0b76024c13f816380720332086c06d02c5006603f85890ba6026401286a702ce05b40dd82e500320434047806d043e072e1c090e883833eac4298688821b003c0868163028e07020ddc0250132174c0b68167018f10d4353401982ce1e9c00c4099804a01fc0b380991a2e031c1f98b44818f059c01280c68347000468e409980fe0f3c03f80310bf242b47879101056e0ad4157828301322bea0c8c06d054d05be17a82f706fa39c20b5c16b064247241cf86fc82d725743a485c3071105a60d981351695058e89e90550d4d049e01281130fea558a092c4e5023f047c0128f8702ce044c0128182823f023408ec07f0b1103fe92d843c815b063c07f80ad01521e0c3ea81aa82370a6418a40fb8082009488440f582aa3ffa06bc22d2145028e919839d036d028603f83210631025661f8c21056e2c2a048c45901e901c603b83088087061403f8aac808301c40208e8b00e201047e7804325f20ea2038c04300e2170404a82fb01210256021881f00e301041d480e31f9a0d947e540438086007c02080e30889010e00f8e8b0083010c05180410b8216f42b540418146010c85090c900e2025402080d7001203ec05090dc81f7028c40f80948147010402190c9012a0a8473081cb01820c343418877214243bc10385af0b16171c879868d0bb102863fb9698812b030404840438182010c048c071003e0ea40738091013a17041f4831b252d024600f83a9260a0c22021c04304d20d94021809102aa207c7f9409180860554051404380e20104060804301420a840b1806d011e07e408d809501e200ac048811d07de43fc2dc88a302d2486c73081e70efa05d417c80fb21f9047602182a100da03c40158091011e07e402080c100e23b1486585af114605a490d8e610efa05d425a816b05ae032a08dc12501420fbc1fc40a1903e053c050902306ca4092050c04300e2517c0d2818523f2486c2fd81c4808301040508071023641d41f7836520f641dc2e0913d063605547f4804323f2053c806411ba0ea049c7ad40a1814249d415040a39fe20fbc7fb40a180e2170c08340419ca2) (ReplayFast.packedGroup 6 0x1c08e400f802607e400780330036003400380570a85003e0fc800e803707e400d800f8bf201fc007401b803607e40068007006603ec34f827c8037183c0fc801b0b3e00cc2fb85bd004a1a9200dc101000e003413d811d03f24b7407f80251ead003e01b86f7001a001c00780310036016c13d4031801a001c13d803100b7040410a800880370e747ac8e9906720a6c2cf85bf1109003e0068eaf001a001c00581f90026522c710801b001e1624028c11129e500de0068eaf013e3d9c0808056806307e47ac931b1d31004e006800704f500360c28013006207e401b807f01d60034022c33706a900c60fc8013006e001c0188411001a07e4012807f079e42b415b82ad184d00de0a98040806307e42fc81f9014a103c06780e502fe13ec09192b729160034009843d014207e421084fb00de01a409e863500fe1dbc3238731084e1622009c1f9000e00c400980410066029495b80e5256a05fa019c5e30bd2036a009c03103f2103c00a85f90cbe39c406b80131c3201fc17b85888063001c0188151003100c602080070821003603f800c803b019429c400d83f20c640fc801d010a0494059814101120e74166800d02fa59aa006c00d034e03940f4804d073a007400381f9001a1044214843d04621cbc018803301561dbc00483cf03f2162485682d50566084c02d90da806746b401281ee806301340c2841102a207e43f18009066e083c10b8d0b0eb62ab200ec1f9001a004c020803102a600743a4806b0af607d421e817f0a0200cc388944f05ee01342c4401d83f200340d38045011e0e8c03f82bb06310036052800d01c60a744a885c3073a05ea006c30b08860142003c1f900f204e40b1800d000e173c0d34007824e01e421e81f90272058c006872f034e05fc211850103f24644003888902a2007c0b48037011200720b4c0cf007a3bcc026876e82c71704304413980f2049c09c840905e504e603c800d087a42cc0d34079824e01e4072813900f2039400f407980fe01e206dc0cf00ce13ac2f94079824e10242e0881f0176003406781f901b6019c88e86050c02058c03c88890bae49ea0b1c81f1d31036e204881f0b3a166c2f4829f048a3a5c0cf80db1d3100ae015801d1b361dbc3fe811281b7108c0fc919100f2001c05c802b003a366c166876f06ba044a006c1f9001a033c2e0859f00ce108488e8e5302fd003609381f900fe058c0c281690002036c100804504ea197c96e93890a0213ec3078dfb1d46172c0fc88890dee0c842ae8119066e003468e890307c20414a108ac482d30e8c00f40db817610f41128dfb0b66173c06d829c82c7049c205813982a246440b4412783f2058c3878139024d05a6012820882c704e40209275004a36f20a9c01509c904e62e0881f24ea07e402092f50b3e3a62093d2751eb104960ae8482823b104c1d4411b9a9a34dc6a78ac106b234f2083c5c1020d043e2b494f882130fac10240ed8d4e3e5400c40a58b3659aa041c4e5008100b607681672c86020c07680150d3a011c0bb802d0092089c07280e3001209bc0df90d502c642b2041c10901da00540d280b10d3a01fc023817723de043c041822901ca02943b28271037e0432087c0ed002a059c34e802d11624c7c45593ab2135029600a80b10d3a020c113822901ca038c087800502361cb417b80a50da2181c39e411b826e11ec24082d92c164bb408d4109808e05dc34e80ed02ce1fd413e92eb01ca002413791091f56096486a40ed821203b48f7869d026e048c27d80410bde03ac03f85bd06320b1c6fe815b009e0d4494d831e81db042434e81370246146427f84fd008217bc0758185008e05dc08c8181027a0b1c08e80fd032e486c92580e72c4e0df42bf831527020e0c03f8185024a1c7c87c8a4b170a03b45c3412580fe061419b8aad2ca6347208ec23304ad042603f811c808f16f40d9800124560634023869d019a45f41a5810902a60472084c109000248ac023869d0b7a03340c68125023b04740204109800248ac0d980470d3a45f41a28347051616f40668169031a00f409681d10bee073c35981090f4e049a084c27d044e0c7471440bf9736351a025cbc71a36187467c40478b7a041c000922b031a011c04691cd05ce1622023c5bd020e012c0a881af02ea06cc38d9281008e104c33d83df0c0e0f0472e941908b212d44078308808f02fc2de8107009605440c281af000208ac02383e501cd011e0a8804706124a84b13925f0cae04e205fc1b30b7a041c0258151030a06bc0ba800124561c6c173834d06fe1b5c8e68607045639741f280e72c4e075c96081390611012e2de8107000248ac0d9804b05ce0d341bf82970dae4734303808d017e0094069897305e2075c209809701cd02fe14b802505ce0bbc14b81b3030a0c2420980d30c220574139404b8b7a041c000811f030a02fc024859f02024cfc0e4804b05bd02fe000922b0b7a06ac0834047808e042405f41ab8366047c0c281af031a1624714808d0456076ca4781e1037a06ac04e8181027639b41dd41ab8366044c9858309043604ec1a580f928310686048803a832729345218e1b146d06465b68b8902b22dda0c7c41f0a56112c4d2883882b7039407181d4822b039404483fb028103ae075807f022a04762f78588822b04740a880eb022a04c40c7808d0a2a)))) (q (q (ReplayFast.packedGroup 6 0xfc0d480870faa1fc48df80e30fee0ae474a83ed04c628dc7948af4809b01340aa80f51fd6124c056809880a3020c95a812f023a045400a40038122003c0298019010601cc00a809d008a02340428089137a254471081850012013405880a1014a4adc142800300a20252058c09d015b038c13140a5802a020c04e808d008a003c00c80a1015a4adc2cd80a5038606bc0a18193024240b2056c09915ea105c1298251279a2dda050c4c30266026657a8b73056a2cfa04ac1130b023fd40a78fe281230054041841080cf10acb0e400f81060054208800f0093020c08e400f80a601f408b8067001e00040fc8019010601cc00a8085011226f402480e301ca0df40488099036202840a08da5012a1e44a7d816e812b00640fc80670b3e4adc03f808301e2068402281330129028600080b4813316f472a409186fa0a7404080ad229d019e00781f900a6006400a80092562021407180e51e06019c11e826b29161132033c1f91c4207f2007c07f03f2006419b8091079e019c08c805300fa020c00a8ead1ece4284042808902aa3fac0c280d301e247e48d0924b0282071422c82d70e02003a048c33703f200641e78083008a019e1598bc2808b40540a790a0804316ec2164019810604740108018805b347c19b8b8680330054002808d010a02240c280e501c600b41f380f9243604d404180eb00321a7c12b82f30442046a016c08300fe0054075805300e605942c48067012200b409992e7008a2dd2048c589058e49340d88045161d00b60e192af0b9a415c94d802c80cf0054041869d0821008600a808d00fe0084048831880430054002811701a60614041805300e602640e284590042050403394768043116409a80eb004203c409794eb06de07dc25b4099802a023403f8099025e0c6204cc185002a020c03f805300e60504a3b80990076019e37d870301421094740806681430054002811701a6142c1af815a8133005404491f9011a001409a850108be056c1ab8349264a1622048c015000a045c069808300a601cc001825f09860504280870305461042043c5990655020e029802500fb00147c34073802a057c0ae81411b4d014e0a5807d023a014c036c0252065014e00a816702a20614012818123f2060a020c05300823ddc0ab90dc80a700948744041800a009400c80c5002a02340028053266201b402090e280a7031402990dd002a02345b5814f03720614245921b204901b62ce8015000a0234998805316d601b42df926313821acc34f809900ce091c0a0406d802a061486e8085011a07145ba815500e604ca029c0150822430486e8089011a0014233846f08e243947f9933121c6010450181a123f204cc5ba4041802a02340029099082e04d439590e10d160f3a01cd12d11762794ac883c5189d005602080390082009400a83f12c86014a00ac041004a014c258801480d300e4073405380820094002827c80730094002c00500a500662088040800b01b400c840f220243547898f0f000a05440448085011a061407280df016204ec7d5802101f200e4217850b08524fbc884400581c601a481980610032103c0448085011a06140728005215a440486a8fd71f5616b401c8429085e4424041882307b604842504083a20242b493087891d0e365c84080090b46415c2e486a7019500e604980390b1642b41fa8815103246243c4846b132a365c1259109279e0022034c019081643a200cd0d5002a006487490ad01060e0488092eb001203947d5806d21d20e048808251085e5a6488490810b360ffa00cc06909620062041c01521d20e0488092eb0012166490c90ad041e09445e9806d81c63f5a029c0410112061487c967d02aa400490d81d123f1005605080e3014200543d38053103e1a9a029c0a1002a1e9c0298749053a09e40508041002a0c8c19093511831014e00a80a100da014c0fa80f680a70054083820a805b582c1704019854e020a00ac0a1003200b407190e9002a125c10e4019a1d20104050801901ca038c04380530d3210f48848091044e1d240708fab21aa0964004405380a63f5a048c6a50b7a02442cf82290bed02468848fd7210200248568e8521a9021e0508041003205d42fc8497010e131c04880f681433e1c0a59032813f059c1199198811f2ab4090800e80cb01fc04180650d4e0b8c0c583190b120b1c066837f0b8a17244a28427064101e665e8d01155a276468e406f82ea05440ce406b80ee492a032c5ef0bc603342c4405b826e15ec21b8734805b00641504015802a0f4c016827c802b038c00a402d804a010200ac04107a60064041804101ca0054113805b0d3210f4016405b866a0a740d88c4080af00c4098801b01d6054c194812b0756015c03286a7046e05143ab81a50e1638a41a7805b01d6020c197816d0da23aca032c05b026203ac34c80ec80b703ac04181310d4a00b43544057959e00c40958131003603ac0a983cb04e204f4117833502d6409a018cae5159e149400d8031006e2b8c09a818b14c60ccc54682bf065e033456084e51a42287c53b403782162b94199832d151a2a844758a6305b622ec3a393b90f560ee2018c3371495006e03f8aad00820cdc5258013811a17bc00f400fab8e347c3f38aac801b07e4003810f0ad2003413d813f01a900360fc8007021e3d62003c00f001a) (q (ReplayFast.packedGroup 6 0x1c09580eb033a059c02640078082003c003800d0c1e0614085802b017626b401d4041801e001c006860f0e3a00ee01d838700560da41968333020a527448187b7003220240ca403b830a0414164402b86d2119c08284a512060ad45fb4021865a01fc0c28ce719ee2c8c086400f802a0034320800f065a008409581af025203240a88cd680430cb41998337000e00041b48185021600441d788090f6e526a008c185056a0abc5318afb17f22e9c5da8431172d003e0068641000e0004391800f002200240ac8bf880230614531810b11960b02007c491030a04ac09480c9027a1f3c8194007801e001c000800b030a2b140048bdc8017003400a816701e61cbc203800501ca1cac8284007801e00440118491002a1a1c00680072c3a002419987c30f6e0cdc0058bf70c662e14657808d035a1b4411a40198082339a005c01502ce033c24588ef01fa029c1b48160800f00540b3800d019e001c47780e5003e166c0054007802a059c00681850b42002c0468a4d000e00640879204801700540b3800d0c1e06140058407003e194407380a7017629948b38989013629e2008c00f001a183c0c28ac52c3a1f0c89889011ac1003e0158021002200ec6b0802501a60054343807f00f6003c368876f0e3a013c042808901c6039450583d8809f003400a860f005e101c3888e051add003e06788ef0372039405d857b023a2f9c03b800e805700ec0128011001a033c00a872b005603cc477847501ca101a015c0010056013c4038ef517b9013e027802b007604a4006872b0022009489688bb2a36014c769932319a1014e00a800708ea380c5b7404f807604a4000868700fe099201dc0110042005434380cf007a00ec42c8d548077033c00a803d000a00346ab8167009e027c0058407003e1b44177919106c608aca68402b802200840c28ac5002a059c343800d0c1e06140158ad1058603f4164402b802a0614000831110ea1442008c021001a183c01780cf030a00540088ac502ce00d402e80d304b600ac568871b0e56016c477402b801a0614127805e80231a1c006807f030a00540158167006a034c02e825b00a6093c0dc84590b42164401d84c107ba468436f8a010022022407383d9003e03743b781b524d9017601a801502ce00340e391990916039422d872b2a52007a029c01502ce096c9ff8015011a271201ac01502ce033c002803d013e096c9ff402b82260084343807f0056355c06c800117b20ad413281291fdd00ae00a8151005606bc1998c92805700540a8802b06663252015c369022600540778a3506660f1c0468b1c8047008c00a4021830a00540108ac50047059c41b4021870e00343078903120222b40a3912d02e1003600a802302a2059c01a8d55002a008c0b38185006a2b140108151023e00ac026961d001200342158bdc801b00d400a802100460094002800d023e0a5c0b38bdf06022db201ac021004600540a88167004a047c14b802b009a0da40c28005001a526c3da87bf225a22e4028961d25ba00d44268ae280a335bc1b4949b0f7e22e4196884d16ea335c4758be4809b0da40c28add1abe526c3da912d2c3a35a2015c023004a005408f829700424b7421e80a7005501261998ca906d201fc6c083cf0fba357c218949d0d563132022cd7f11d61c042cb8c38808331442bf8cae807f23ac02c4035830a298a013c18515b9008e00a843d01ca0474011802701a100ae03f8d1d17861b5468b402780fe067c067911d002a10f40728407006a0d3401080270ede007c34b80230172091428492dd1df6066415491f900fe061445287dd021a0ad403c4027802a10f407284070046007c08e819f017209142118e97004201fc01383df001a17cc5a2802b0de9009e96e8015087a039400f925b006a008c203811d004201fc9ff91912a2a01dc013800d239a2e04ad2906f002e07aa01ac023002a10f4072811d022600d401f804100e24ffa020c01507be366c2bd403f80fe0a4201ac015087a039400f92dd01724f7412285091df6033c88e807f0d2e00d40cc8e28806b04748c8822a8047005421e80e5003e101c74b80cf223a008414f9199239a008c34b4021802a00840b3843d2cd60a7c0bc801f0bde00cc011c6d10d66280412d821927fd008600a8021004a1a9435482cb2ab616f497a80028043008400a843d01ca034408e402180fe005421e80b901ca09142848efb019e054400f85ef0066066418c40198ae2001c06540098a4e0022007c2b50045002609084528007020c0048045013a000c007804101c6039400c814f00c2005418190791f9e3e9401085bb012646aa00cc08300120114001800f00a601f400c8041002a3edc806805d089216ec753902f0fc220841ed849102661d2c05192ac8013000c007805300fa006404180410092002400a8085007e428483c8ff50b76018c0c280e301ca3f3c7d28ea704fe024c01a87e1112e20840748da307b500fe00a81551fd63fa42dd8063030a038c7d784491d4e3fec3f0882107b61244249813d01ea1d2c18b81b7255900260c280f1002a0224042808d28ee492c36f91f9034201fc16387010ede00041624003810600544e7800300ea02442e1800f0032020c0298073008238843f287e3030a01440c0961b160e02a4004818504ee005402690a11df2432416e8ff50b32) (ReplayFast.packedGroup 6 0x33ba006c00500fe00242488011003a34740058527000e33d420f800c802301fc0028d168013001403f80110012345a008c005000e01fc67a40098012001403f861d1786003e20f800b0f8e14ac03f80011a3a003403f80011a3a001c3938617183e02041c8400d86ea1c4c00a813702ce3cb430b88ad01fa467c41e4009800a001c03f800901a60094008800d0312000402580190036002c2968659276a107c460800f0f1d006e005800700fe33bc27c8bd48033002c003800500fe000402584591cae1ed4ae340118012009406980050016001c03f8d471a12346c20f84510f6a3a7c5e080011a3a088c7208cfe8013001403f8d170016001c03f8015001a00f40e881b31a3a0dd4004949b0f6a22ec00893b519f100461ba949b0f7e22e43dd882f00161864a5e939d0a5611a479b400d8016001c03f8cf11a1e187416981a3177d0026005800700fe34141698cee800b007c1968333066e00540048151001a01fc0c28011000200643b7800503a200f47a38dfd047213d48fc8113016e006c1e681e48023001c008802104ba140c6a74019803e0cb41998009001a01fc00a800100321dbc27a803c804300442818bf88033002c00080290031007e0038333066e00540048151001a06bc00f8b851a9a32bc713825d0e020e84779824917ed007e003833300120034005801b0972016400f829511d6321a00fc01b00160e1cb26801502a206bc38e8333066e186430b803b01fa0b0c011401b80160e1c003964d065a0ccc03f8cc718c2352c18c861908b90026004801b001a0da403f876f0002002c19b8333065a007c0089308801300340c28015000a00240108dfd2066059c013816a8043061400a813d0042059c0134021800a06147a3806b02390026199801b001a002c000801f001258743e187b7293a13ca00fc00100fe099a00dc00d0256007400f80210036009e0058387066e0ccc01a964d0046053402889fe80472dac64888eb17b9008600f82fd001a007438e800b000e0ccc01080092c3a1f0c8969131100e13c427482af0032384c8ee8c8680430cdc00589ff16ea00fc6b7401f801a0074005807f065a38a40108e2700ce335a00ec12b000e061400a81b3000206bc094816709a2007409e801f052e0d4c30080c2803f00140899562803b04a400281af000204ac0038145008e09ec04b817300d1006e1018014801b001c00d800b066632a400687b50f6e44b4404961d09d235a403f801502a236043ee83cf035e0112006c00b002a1d04006817502a200743da8e5708b2012200ec0070037447c07e833319520cb403f8ce3017e38d41e7400d8e8201fc00a804d026e059c0068bf300021dbc002811d0246061c00d87b5223e03f47a3401b8e82002c89688bb133a00e2006c0071a8e002c03f8e9f143e1ed462687dd059e0f3a005c00b0086061400a801b02a2015a005c027030a00345628007020a01fc00e8aa50c2e002c68e401d830a00345628007293a1efc45c8369003e001c0c28ae31582000400e401f9e5a2b02006c01502ce00340c2801b0002010c0038ac115ba007612e8a62801b06145718137002a059c03f8185003600343b781230a3200740218007066e007c52181cd149d007e0c28036803b061400a816700362b72006c185002a059c00d8add030a010c003800d003a2b0c12e8a64803b061400a81670036001c006819b026e04ac09180431202240c45c80fd02061e4c19b89070326007400f810914a61874541401f802a0234003818502ce006c327804301561a3c73c80c7034a07fc0ed8020803b001c0c283852c9a2942006c185000e2b040c2800d01fa185c571400d830a2b8c0c2801502ce006c02180070c3226dc9e689031172029c0818793066e0cb4483800d147629f40458a68801b001c0c2833f010206b451c400b80020efa003c01d000e01fc0058d1d001a183c48181051a010076003807f0016008c68e400b802a00740378151035e003431d800b00021c8c003807f030a19d41218d01155a13e468f401d801a18ec0058001000e01fc00e81af003e34245df8cfb05821ed445d800700fe06140a4401f800e01fc0c28aad003a002c003807f1a0206bc391800700fe007a00ec00b0e46001c03f8185003a34046858aad003f056468f401d804a00343178641000e01fc0c2823f027a0074036400f87a6000a003c007001e007c006863b001606140248adc803f003431d864100fe04ac09480c90fb9003e003800d0c1e005400f80eb001e35fc1ea8902801f007c0078025002a03ac003802e803f00343078185002a00ac027801f006600c42f7804102ce106a020c035120624040828147115a02bc6b140359ade58743e18a1b1ac100ce0158007009a001c00a8167005f20dc6bf401f800e00343078015003e00bc0b38040805f0cdc017401f809e00ac03f81850062007c19b802d16d62dd41ac8190803f003431f862b002a059c00f840700661c3421c86d10069013e015800d030a0054002808d004a013c31f801b00fe0cdc0168afb170a01545ba404f802a0014012808d000e010619b8040805700ac00a806f00fe1dbc00a806f02a2111c0064041801a183c5c18837005d00ae00a806f00fe00ac3b7402f96d236c45c1402b802a0544046800d011205d4307802f019e4fec11881990de9003e0678015007a))) (q (q (ReplayFast.packedGroup 3 0x1ca4e8bdd1d3e34da002c005002a000c075800b000e01fc0c289b51a3e342c1c981212ca20f14047942118e21f0c3e4800106fa1edc89888c31a3a4564720881312021d14613858f0d5a0daa002c015000603ac005800700fe06140a8812d1a3a347c18382231a020d547208ba100f1000e03f80051a2e0034003800b00120484002807f000603bc67c4003800a0024006800700160484248807f0f8e107c00183d323222314060800f009630ac11e829d002e19541c1818e801f000c1e9800b072619640c7400d800a01fc00484910022007468e800b0a4e003400c861d001e2ef426680bc803301fc68e80070e4e) (ReplayFast.packedGroup 2 0x260018013002900060028007065a0ccc19b800100160e1c00a800301d6061401a811b1c3600240a68023199900260008185000e005400180eb0236001400580351c360cb419b8be513fe2dd44758cd68003001400a800300160004130813500121ed4896961d065a27fc0328cd7051a078c0664009800a)) (q (ReplayFast.packedGroup 1 0xcdc1998009052a2c94016832f170a088c70d8b7500ce2bea000c005002a000c075800b000e01fc19b800102ea05440048295005a2daca4e82870f69) (ReplayFast.packedGroup 0 0x2a00040b38005000603ac005800700fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40712 : (runProg 6 (evenMask 217) (s40712,get4 s40712 0) p40712).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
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
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h28 h39 h40 h46 h60 h64 h72 h76 h78 h80 h88 h98 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s40712 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3591,(R (R (R Z7271 u40 40) u64 64) u104 104),(R u1 Z3 1)⟩,⟨Z993,(R (R Z4664 u60 60) u124 124),Z993,Z993⟩,⟨Z1838,Z5514,Z1838,Z1838⟩,⟨(R u113 Z2708 113),Z6148,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z164 u8 8),Z3811,(R (R (R Z7611 u40 40) u64 64) u104 104),(R Z164 u8 8)⟩,⟨Z1155,Z5237,Z1155,Z1155⟩,⟨Z2178,Z5618,Z2178,Z2178⟩,⟨(R Z2837 u103 103),(R Z6412 u98 98),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4276,(R (R (R Z7807 u40 40) u64 64) u104 104),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u28 Z1367 28),Z5327,(R u28 Z1367 28),(R u28 Z1367 28)⟩,⟨(R u109 Z2322 109),(R (R Z5735 u60 60) u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3044,(R (R Z6610 u40 40) u104 104),Z3044,Z3044⟩⟩,⟨⟨(R u80 Z760 80),Z4450,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u93 Z1535 93),(R (R Z5412 u60 60) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2520 113),(R (R Z5870 u60 60) u124 124),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3323,(R (R Z6859 u40 40) u104 104),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3649,(R (R Z7342 u64 64) u88 88),(R u65 Z28 65)⟩,⟨(R u28 Z1009 28),Z4716,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R u109 Z1905 109),Z5536,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2752,Z6210,Z2752,Z2752⟩⟩,⟨⟨(R u65 Z233 65),Z3855,(R (R (R Z7660 u40 40) u88 88) u104 104),(R u65 Z233 65)⟩,⟨(R Z1199 u88 88),(R (R Z5255 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2212,Z5643,Z2212,Z2212⟩,⟨(R Z2887 u104 104),(R Z6448 u64 64),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u12 Z519 12),Z4328,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R Z1410 u92 92),Z5347,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2386 45),Z5752,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6650 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z894,(R (R Z4504 u60 60) u124 124),Z894,Z894⟩,⟨(R u93 Z1592 93),Z5434,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2553 113),(R Z5992 u98 98),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3359,(R (R (R Z6993 u40 40) u98 98) u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3706,Z7494,(R u65 Z62 65)⟩,⟨(R u93 Z1077 93),Z5198,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1975 u98 98),(R (R Z5574 u60 60) u124 124),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2777,Z6270,Z2777,Z2777⟩⟩,⟨⟨Z300,Z3884,(R (R (R Z7733 u40 40) u98 98) u104 104),Z300⟩,⟨(R Z1226 u8 8),(R (R Z5282 u60 60) u124 124),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2238,(R (R Z5669 u60 60) u124 124),Z2238,Z2238⟩,⟨Z2946,(R Z6536 u98 98),Z2946,Z2946⟩⟩,⟨⟨(R Z563 u76 76),Z4367,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1476 29),Z5368,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u46 46),(R (R Z5808 u60 60) u124 124),(R (R (R Z2457 u16 16) u40 40) u46 46),(R (R (R Z2457 u16 16) u40 40) u46 46)⟩,⟨Z3211,(R (R Z6756 u40 40) u104 104),Z3211,Z3211⟩⟩,⟨⟨Z930,Z4548,Z930,Z930⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5460,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2604 113),Z6030,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3460,Z7100,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3759,(R (R Z7544 u40 40) u104 104),(R u1 Z103 1)⟩,⟨Z1128,Z5218,Z1128,Z1128⟩,⟨(R u109 Z2122 109),(R (R Z5595 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2802,(R (R Z6371 u40 40) u104 104),Z2802,Z2802⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4227,(R (R Z7771 u40 40) u104 104),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u28 Z1323 28),Z5309,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R Z2289 u124 124),Z5701,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R Z2996 u124 124),Z6576,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R Z4411 u60 60) u124 124),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1498 93),Z5388,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2502 49),(R (R Z5850 u60 60) u124 124),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3298,(R Z6817 u64 64),Z3298,Z3298⟩⟩,⟨⟨Z970,Z4587,Z970,Z970⟩,⟨Z1811,Z5493,Z1811,Z1811⟩,⟨(R Z2654 u60 60),Z6084,(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3505,(R Z7176 u88 88),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3615,Z7315,(R u1 Z12 1)⟩,⟨(R u28 Z997 28),Z4679,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1852,(R (R Z5518 u60 60) u124 124),Z1852,Z1852⟩,⟨(R u113 Z2720 113),Z6172,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z180 72),Z3823,(R Z7617 u64 64),(R u72 Z180 72)⟩,⟨Z1172,Z5242,Z1172,Z1172⟩,⟨Z2185,Z5623,Z2185,Z2185⟩,⟨Z2841,(R (R Z6420 u40 40) u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u14 Z478 14),Z4292,(R (R (R Z7811 u40 40) u64 64) u104 104),(R u14 Z478 14)⟩,⟨Z1376,Z5333,Z1376,Z1376⟩,⟨(R u109 Z2326 109),Z5739,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3048 u124 124),(R (R Z6620 u40 40) u104 104),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u80 Z813 80),Z4462,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1557 29),Z5417,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2524 49),Z5939,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3328,Z6863,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3656,(R (R Z7370 u40 40) u104 104),(R u65 Z32 65)⟩,⟨Z1031,(R (R Z4723 u60 60) u124 124),Z1031,Z1031⟩,⟨Z1924,Z5540,Z1924,Z1924⟩,⟨Z2762,Z6238,Z2762,Z2762⟩⟩,⟨⟨(R u14 Z256 14),Z3866,(R (R (R Z7664 u40 40) u88 88) u104 104),(R u14 Z256 14)⟩,⟨Z1205,Z5262,Z1205,Z1205⟩,⟨Z2219,(R (R Z5647 u60 60) u124 124),Z2219,Z2219⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z6460 u88 88),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z538,Z4344,Z538,Z538⟩,⟨(R u28 (R u12 Z1416 12) 28),Z5351,(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z5776 u60 60) u124 124),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6660,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z907,Z4520,Z907,Z907⟩,⟨Z1604,Z5441,Z1604,Z1604⟩,⟨(R u49 Z2576 49),(R (R Z6000 u40 40) u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3378,(R (R Z7011 u40 40) u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3716,(R Z7500 u64 64),(R u65 Z67 65)⟩,⟨Z1091,Z5204,Z1091,Z1091⟩,⟨(R u39 Z1996 39),Z5579,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2781,Z6284,Z2781,Z2781⟩⟩,⟨⟨(R u39 Z319 39),Z4196,(R (R (R Z7741 u40 40) u98 98) u104 104),(R u39 Z319 39)⟩,⟨(R u93 Z1286 93),Z5297,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2242,Z5678,Z2242,Z2242⟩,⟨(R Z2968 u60 60),(R Z6546 u98 98),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u12 Z569 12),Z4373,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1486 93),Z5372,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u80 Z2468 80),Z5812,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3237,(R Z6767 u88 88),Z3237,Z3237⟩⟩,⟨⟨Z934,Z4556,Z934,Z934⟩,⟨Z1733,Z5464,Z1733,Z1733⟩,⟨(R u113 Z2614 113),Z6048,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3465,(R (R Z7117 u64 64) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,(R Z7556 u64 64),(R u65 Z116 65)⟩,⟨Z1141,Z5222,Z1141,Z1141⟩,⟨Z2144,Z5601,Z2144,Z2144⟩,⟨(R u39 Z2807 39),Z6378,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z406,(R (R Z4242 u60 60) u124 124),(R (R (R Z7775 u40 40) u64 64) u104 104),Z406⟩,⟨Z1343,Z5313,Z1343,Z1343⟩,⟨(R (R Z2294 u76 76) u124 124),(R (R Z5706 u60 60) u124 124),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3011,Z6586,Z3011,Z3011⟩⟩,⟨⟨Z724,Z4419,Z724,Z724⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5399,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2508 113),(R (R Z5857 u60 60) u124 124),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3305,(R Z6822 u88 88),Z3305,Z3305⟩⟩,⟨⟨Z980,Z4604,Z980,Z980⟩,⟨Z1815,Z5498,Z1815,Z1815⟩,⟨Z2666,Z6102,Z2666,Z2666⟩,⟨Z3531,(R (R Z7219 u40 40) u104 104),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,Z7328,(R u65 Z20 65)⟩,⟨Z1001,Z4691,Z1001,Z1001⟩,⟨(R (R Z1865 u98 98) u104 104),Z5522,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2736,(R Z6194 u98 98),Z2736,Z2736⟩⟩,⟨⟨Z194,Z3830,(R (R (R (R Z7644 u40 40) u88 88) u98 98) u104 104),Z194⟩,⟨Z1190,Z5246,Z1190,Z1190⟩,⟨Z2189,(R (R Z5635 u60 60) u124 124),Z2189,Z2189⟩,⟨(R (R Z2861 u40 40) u64 64),Z6428,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4302 u60 60) u124 124),(R (R (R Z7817 u40 40) u64 64) u104 104),(R (R Z507 u76 76) u78 78)⟩,⟨Z1402,Z5338,Z1402,Z1402⟩,⟨(R u109 Z2358 109),Z5743,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3105,(R (R (R Z6627 u40 40) u64 64) u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4470,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1568 29),Z5424,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2528 49),Z5968,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3337,(R Z6907 u98 98),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3677,(R (R Z7375 u40 40) u104 104),(R u1 Z38 1)⟩,⟨(R Z1039 u92 92),(R (R Z4728 u60 60) u124 124),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R (R Z1945 u40 40) u46 46),(R (R Z5548 u60 60) u124 124),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨Z2769,(R Z6248 u88 88),Z2769,Z2769⟩⟩,⟨⟨(R u72 Z276 72),Z3875,(R Z7668 u88 88),(R u72 Z276 72)⟩,⟨Z1212,Z5270,Z1212,Z1212⟩,⟨Z2224,(R (R Z5651 u60 60) u124 124),Z2224,Z2224⟩,⟨(R u49 Z2907 49),(R Z6468 u88 88),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z555,Z4352,Z555,Z555⟩,⟨(R u28 Z1424 28),Z5358,(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u109 Z2411 109),(R (R Z5786 u60 60) u124 124),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3199,Z6676,Z3199,Z3199⟩⟩,⟨⟨Z922,Z4538,Z922,Z922⟩,⟨(R u80 Z1642 80),Z5449,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2586 49),Z6012,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3427,Z7049,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3733,(R (R Z7511 u64 64) u88 88),(R u1 Z89 1)⟩,⟨Z1107,Z5208,Z1107,Z1107⟩,⟨Z2083,(R (R Z5584 u60 60) u124 124),Z2083,Z2083⟩,⟨Z2785,Z6352,Z2785,Z2785⟩⟩,⟨⟨(R u72 Z329 72),Z4203,(R (R (R Z7745 u40 40) u98 98) u104 104),(R u72 Z329 72)⟩,⟨(R u93 Z1299 93),Z5301,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u12 Z2251 12),Z5692,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2982,(R Z6556 u98 98),Z2982,Z2982⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z4382,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u93 Z1490 93),Z5377,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u80 Z2477 80),Z5816,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3258,(R (R Z6798 u40 40) u104 104),Z3258,Z3258⟩⟩,⟨⟨Z957,Z4575,Z957,Z957⟩,⟨Z1737,Z5476,Z1737,Z1737⟩,⟨Z2626,(R Z6062 u98 98),Z2626,Z2626⟩,⟨Z3491,(R (R Z7146 u40 40) u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3771,(R Z7576 u88 88),(R u65 Z126 65)⟩,⟨(R Z1145 u88 88),Z5229,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2151,(R (R Z5605 u60 60) u124 124),Z2151,Z2151⟩,⟨Z2818,Z6386,Z2818,Z2818⟩⟩,⟨⟨(R u65 Z434 65),Z4248,(R (R Z7798 u40 40) u104 104),(R u65 Z434 65)⟩,⟨(R Z1354 u92 92),Z5318,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2314 109),Z5719,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3018,Z6594,Z3018,Z3018⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4426,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5403,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2512 113),(R (R Z5861 u60 60) u124 124),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3313 u124 124),(R (R (R Z6840 u40 40) u98 98) u104 104),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨Z984,Z4614,Z984,Z984⟩,⟨Z1821,Z5502,Z1821,Z1821⟩,⟨(R Z2675 u124 124),Z6120,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3546,(R (R (R Z7249 u40 40) u98 98) u104 104),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3641,(R Z7337 u88 88),(R u65 Z24 65)⟩,⟨Z1005,(R (R Z4699 u60 60) u124 124),Z1005,Z1005⟩,⟨(R Z1869 u104 104),(R (R Z5529 u60 60) u124 124),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2748,(R (R Z6202 u40 40) u104 104),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z221 65),Z3847,(R (R (R Z7652 u40 40) u88 88) u104 104),(R u65 Z221 65)⟩,⟨(R Z1195 u88 88),Z5251,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2203,Z5639,Z2203,Z2203⟩,⟨Z2867,Z6440,Z2867,Z2867⟩⟩,⟨⟨Z512,Z4314,(R Z7832 u64 64),Z512⟩,⟨Z1406,Z5342,Z1406,Z1406⟩,⟨Z2382,Z5748,Z2382,Z2382⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6638,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4491,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1582 93),Z5429,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2532 49),Z5980,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3351,(R (R Z6963 u40 40) u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3688,(R Z7382 u64 64),(R u1 Z42 1)⟩,⟨(R u29 Z1044 29),Z5194,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1971 u98 98) u104 104),Z5568,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2773,Z6260,Z2773,Z2773⟩⟩,⟨⟨(R u72 Z286 72),Z3879,(R (R Z7672 u64 64) u88 88),(R u72 Z286 72)⟩,⟨(R Z1222 u8 8),Z5276,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2233,Z5658,Z2233,Z2233⟩,⟨(R u113 Z2933 113),(R Z6476 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4359 u60 60) u124 124),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1468 29),Z5362,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2424 109),Z5800,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3206,(R Z6712 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z926,(R (R Z4543 u60 60) u124 124),Z926,Z926⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5453,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2590 49),Z6020,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3454,Z7064,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3739,(R (R Z7540 u40 40) u104 104),(R u1 Z99 1)⟩,⟨Z1114,Z5213,Z1114,Z1114⟩,⟨(R u109 Z2110 109),Z5591,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u39 Z2795 39),(R Z6364 u98 98),(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨Z340,Z4215,(R (R Z7753 u64 64) u98 98),Z340⟩,⟨Z1316,Z5305,Z1316,Z1316⟩,⟨Z2269,Z5696,Z2269,Z2269⟩,⟨Z2992,(R (R Z6566 u64 64) u98 98),Z2992,Z2992⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4399,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1494 93),Z5381,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2492 49),Z5842,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3263,(R Z6806 u88 88),Z3263,Z3263⟩⟩,⟨⟨Z962,(R (R Z4579 u60 60) u124 124),Z962,Z962⟩,⟨Z1785,Z5488,Z1785,Z1785⟩,⟨(R Z2650 u60 60),(R (R Z6072 u40 40) u104 104),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3498,Z7152,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3794,(R (R Z7605 u40 40) u104 104),(R u65 Z130 65)⟩,⟨Z1149,Z5233,Z1149,Z1149⟩,⟨Z2165,Z5611,Z2165,Z2165⟩,⟨Z2831,(R Z6400 u64 64),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z447 65),Z4254,(R (R (R Z7802 u40 40) u64 64) u104 104),(R u65 Z447 65)⟩,⟨Z1358,Z5323,Z1358,Z1358⟩,⟨(R u109 Z2318 109),Z5724,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3038,(R (R Z6603 u40 40) u104 104),Z3038,Z3038⟩⟩,⟨⟨(R u80 Z756 80),Z4442,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1528 93),Z5408,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2516 113),(R (R Z5866 u60 60) u124 124),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3317,Z6849,Z3317,Z3317⟩⟩,⟨⟨Z989,Z4656,Z989,Z989⟩,⟨Z1828,(R (R Z5507 u60 60) u124 124),Z1828,Z1828⟩,⟨(R Z2679 u124 124),Z6136,(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3553,(R (R Z7267 u40 40) u104 104),Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3595,Z7275,(R u1 Z6 1)⟩,⟨(R u28 Z994 28),Z4668,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨(R Z1840 u40 40),Z5515,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2713 113),Z6154,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u72 Z173 72),Z3813,Z7612,(R u72 Z173 72)⟩,⟨Z1158,Z5238,Z1158,Z1158⟩,⟨Z2181,Z5620,Z2181,Z2181⟩,⟨(R Z2838 u103 103),Z6414,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4277,(R (R Z7808 u40 40) u104 104),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u28 Z1368 28),Z5328,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u109 Z2323 109),Z5736,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3045,(R (R Z6612 u40 40) u104 104),Z3045,Z3045⟩⟩,⟨⟨Z776,Z4452,Z776,Z776⟩,⟨Z1553,Z5413,Z1553,Z1553⟩,⟨(R u113 Z2521 113),(R (R Z5872 u60 60) u124 124),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3325,(R (R Z6860 u40 40) u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3651,(R (R (R Z7354 u40 40) u98 98) u104 104),(R u65 Z29 65)⟩,⟨Z1018,Z4719,Z1018,Z1018⟩,⟨(R u109 Z1906 109),Z5537,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2754,Z6212,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z239 65),Z3856,(R (R (R Z7661 u40 40) u88 88) u104 104),(R u65 Z239 65)⟩,⟨Z1200,Z5256,Z1200,Z1200⟩,⟨Z2214,(R (R Z5644 u60 60) u124 124),Z2214,Z2214⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z6454 u88 88) u98 98),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u12 Z522 12),Z4332,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R Z1411 u92 92),Z5348,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z5758 u60 60) u124 124),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3158,(R Z6652 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z904,Z4507,Z904,Z904⟩,⟨(R u93 Z1593 93),Z5438,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2555 113),Z5994,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3372,(R (R Z7001 u40 40) u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3708,Z7495,(R u65 Z63 65)⟩,⟨(R u93 Z1082 93),Z5199,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1976 u98 98) u104 104),Z5576,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2778,Z6272,Z2778,Z2778⟩⟩,⟨⟨Z314,Z3885,(R Z7734 u98 98),Z314⟩,⟨Z1254,Z5283,Z1254,Z1254⟩,⟨Z2239,Z5671,Z2239,Z2239⟩,⟨Z2952,(R (R (R Z6538 u40 40) u98 98) u104 104),Z2952,Z2952⟩⟩,⟨⟨Z564,Z4368,Z564,Z564⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5369,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z5809,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨(R Z3232 u64 64),Z6757,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z931,Z4550,Z931,Z931⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5461 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2605 113),Z6034,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3462,(R Z7106 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3760,(R (R (R Z7545 u40 40) u64 64) u104 104),(R u1 Z104 1)⟩,⟨Z1138,(R (R Z5219 u60 60) u124 124),Z1138,Z1138⟩,⟨(R u109 Z2128 109),Z5596,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u39 Z2803 39),(R (R Z6372 u40 40) u104 104),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4239,(R (R Z7772 u40 40) u104 104),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1327,(R (R Z5310 u60 60) u124 124),Z1327,Z1327⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R Z5702 u60 60) u124 124),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z2997,Z6578,Z2997,Z2997⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R Z4412 u60 60) u124 124),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R u93 Z1499 93),Z5389,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2505 49),(R (R Z5851 u60 60) u124 124),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3299,(R (R Z6819 u88 88) u98 98),Z3299,Z3299⟩⟩,⟨⟨Z971,Z4588,Z971,Z971⟩,⟨(R Z1812 u103 103),Z5495,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2660,Z6086,Z2660,Z2660⟩,⟨Z3506,(R (R Z7180 u40 40) u104 104),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3618,(R Z7320 u88 88),(R u1 Z14 1)⟩,⟨(R u28 Z998 28),(R (R Z4683 u60 60) u124 124),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1853,Z5519,Z1853,Z1853⟩,⟨(R u113 Z2726 113),Z6180,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z183,Z3825,(R Z7622 u64 64),Z183⟩,⟨Z1174,Z5243,Z1174,Z1174⟩,⟨(R Z2186 u98 98),Z5624,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2844,Z6422,Z2844,Z2844⟩⟩,⟨⟨Z495,Z4296,(R (R Z7813 u40 40) u104 104),Z495⟩,⟨Z1380,Z5334,Z1380,Z1380⟩,⟨(R u109 Z2328 109),(R (R Z5740 u60 60) u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3049 u124 124),(R (R Z6622 u40 40) u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4463,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u29 Z1565 29),Z5418,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2525 49),Z5954,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3331,(R Z6868 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3671,(R (R Z7371 u40 40) u104 104),(R u65 Z34 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z4724 u60 60) u124 124),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1931,Z5541,Z1931,Z1931⟩,⟨Z2763,Z6242,Z2763,Z2763⟩⟩,⟨⟨(R u14 Z265 14),Z3868,(R (R (R Z7665 u40 40) u88 88) u104 104),(R u14 Z265 14)⟩,⟨Z1206,Z5264,Z1206,Z1206⟩,⟨Z2220,Z5648,Z2220,Z2220⟩,⟨Z2893,(R (R (R Z6462 u40 40) u88 88) u104 104),Z2893,Z2893⟩⟩,⟨⟨Z550,Z4347,Z550,Z550⟩,⟨(R u28 Z1418 28),Z5352,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z5780 u60 60) u124 124),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3195,Z6664,Z3195,Z3195⟩⟩,⟨⟨Z908,Z4528,Z908,Z908⟩,⟨Z1606,Z5442,Z1606,Z1606⟩,⟨(R u49 Z2577 49),Z6004,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3382,(R (R (R Z7015 u40 40) u64 64) u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3718,(R (R (R Z7504 u40 40) u88 88) u104 104),(R u65 Z69 65)⟩,⟨Z1095,(R (R Z5205 u60 60) u124 124),Z1095,Z1095⟩,⟨(R (R u39 Z1998 39) u40 40),Z5580,(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,⟨Z2782,Z6286,Z2782,Z2782⟩⟩,⟨⟨(R u39 Z320 39),Z4199,(R (R (R Z7742 u40 40) u98 98) u104 104),(R u39 Z320 39)⟩,⟨(R u93 Z1287 93),Z5298,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2243,Z5689,Z2243,Z2243⟩,⟨(R Z2970 u60 60),(R Z6548 u98 98),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z4374,(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u93 Z1487 93),Z5373,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u80 Z2471 80),Z5813,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3242,(R (R Z6771 u40 40) u104 104),Z3242,Z3242⟩⟩,⟨⟨Z936,Z4563,Z936,Z936⟩,⟨Z1734,Z5466,Z1734,Z1734⟩,⟨(R u113 Z2615 113),Z6050,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3467,(R (R (R Z7129 u40 40) u98 98) u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3764,(R (R (R Z7570 u40 40) u88 88) u104 104),(R u65 Z117 65)⟩,⟨(R Z1142 u88 88),Z5224,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2145,Z5602,Z2145,Z2145⟩,⟨Z2809,Z6380,Z2809,Z2809⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4243 u60 60) u124 124),Z7776,(R u1 Z408 1)⟩,⟨Z1350,Z5314,Z1350,Z1350⟩,⟨(R u45 Z2303 45),Z5712,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3012,Z6588,Z3012,Z3012⟩⟩,⟨⟨Z741,Z4420,Z741,Z741⟩,⟨(R u29 Z1504 29),(R (R Z5400 u60 60) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2509 113),Z5858,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3306,(R Z6823 u88 88),Z3306,Z3306⟩⟩,⟨⟨Z981,Z4608,Z981,Z981⟩,⟨(R Z1817 u103 103),Z5499,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2667,Z6106,Z2667,Z2667⟩,⟨Z3536,(R (R (R Z7230 u40 40) u88 88) u104 104),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R Z7334 u88 88),(R u65 Z21 65)⟩,⟨Z1002,Z4694,Z1002,Z1002⟩,⟨(R (R Z1866 u98 98) u104 104),Z5526,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2742,(R Z6196 u98 98),Z2742,Z2742⟩⟩,⟨⟨(R u1 Z195 1),Z3842,(R (R Z7645 u88 88) u98 98),(R u1 Z195 1)⟩,⟨Z1192,Z5247,Z1192,Z1192⟩,⟨Z2197,Z5636,Z2197,Z2197⟩,⟨(R (R Z2864 u40 40) u64 64),Z6432,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z4304 u60 60) u124 124),Z7819,(R (R Z508 u76 76) u78 78)⟩,⟨Z1403,Z5339,Z1403,Z1403⟩,⟨(R u109 Z2360 109),(R (R Z5744 u60 60) u124 124),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R (R Z6628 u40 40) u64 64) u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4472,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1569 29),Z5425,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2529 49),Z5974,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3339,(R (R Z6909 u40 40) u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3680,(R (R (R Z7376 u40 40) u64 64) u104 104),(R u1 Z39 1)⟩,⟨(R (R Z1040 u88 88) u92 92),Z4731,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R (R Z1946 u40 40) u46 46),Z5550,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨Z2770,(R Z6254 u98 98),Z2770,Z2770⟩⟩,⟨⟨(R u72 Z277 72),Z3876,(R Z7669 u88 88),(R u72 Z277 72)⟩,⟨Z1214,Z5273,Z1214,Z1214⟩,⟨Z2225,Z5652,Z2225,Z2225⟩,⟨(R u113 Z2921 113),(R Z6470 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z556,Z4356,Z556,Z556⟩,⟨(R u28 (R u12 Z1425 12) 28),Z5359,(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u109 Z2412 109),(R (R Z5787 u60 60) u124 124),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3201,Z6680,Z3201,Z3201⟩⟩,⟨⟨Z923,Z4540,Z923,Z923⟩,⟨(R u80 Z1648 80),Z5450,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2587 49),Z6014,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3434,Z7055,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3735,(R (R (R Z7523 u40 40) u98 98) u104 104),(R u1 Z90 1)⟩,⟨Z1108,Z5209,Z1108,Z1108⟩,⟨(R u45 Z2084 45),(R (R Z5585 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2786,(R Z6354 u88 88),Z2786,Z2786⟩⟩,⟨⟨(R u72 Z331 72),Z4210,(R (R (R Z7746 u40 40) u98 98) u104 104),(R u72 Z331 72)⟩,⟨Z1304,Z5302,Z1304,Z1304⟩,⟨(R u12 Z2255 12),Z5693,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2989,(R Z6558 u98 98),Z2989,Z2989⟩⟩,⟨⟨(R u12 Z580 12),Z4383,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1491 93),Z5378,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u80 Z2480 80),Z5839,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3259,Z6800,Z3259,Z3259⟩⟩,⟨⟨Z958,Z4576,Z958,Z958⟩,⟨Z1765,Z5477,Z1765,Z1765⟩,⟨Z2628,(R Z6064 u98 98),Z2628,Z2628⟩,⟨Z3493,(R (R Z7147 u40 40) u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3773,(R (R Z7577 u64 64) u88 88),(R u65 Z127 65)⟩,⟨Z1146,Z5230,Z1146,Z1146⟩,⟨Z2156,Z5606,Z2156,Z2156⟩,⟨Z2820,Z6388,Z2820,Z2820⟩⟩,⟨⟨(R u65 Z440 65),Z4251,(R (R Z7799 u40 40) u104 104),(R u65 Z440 65)⟩,⟨(R Z1355 u92 92),Z5320,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2315 109),Z5720,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3021 u60 60),Z6596,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4430,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1509 29),Z5404,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2513 113),(R (R Z5863 u60 60) u124 124),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3314,(R Z6841 u98 98),Z3314,Z3314⟩⟩,⟨⟨Z985,Z4616,Z985,Z985⟩,⟨Z1822,(R (R Z5503 u60 60) u124 124),Z1822,Z1822⟩,⟨(R Z2676 u124 124),(R Z6122 u88 88),(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3547,(R (R Z7257 u40 40) u104 104),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3642,(R Z7338 u88 88),(R u65 Z25 65)⟩,⟨(R u28 Z1006 28),(R (R Z4700 u60 60) u124 124),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨(R (R Z1870 u98 98) u104 104),Z5530,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2749,(R (R Z6204 u40 40) u104 104),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z226 65),Z3848,(R Z7653 u88 88),(R u65 Z226 65)⟩,⟨(R Z1196 u88 88),Z5252,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2205,(R (R Z5640 u60 60) u124 124),Z2205,Z2205⟩,⟨Z2868,Z6442,Z2868,Z2868⟩⟩,⟨⟨(R u12 Z513 12),Z4316,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R Z1407 u92 92),Z5343,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2383 45),Z5749,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6640,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4492,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1583 93),Z5430,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2549 113),(R Z5982 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3352,(R (R (R Z6974 u40 40) u88 88) u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3697,(R Z7394 u64 64),(R u1 Z43 1)⟩,⟨Z1065,Z5195,Z1065,Z1065⟩,⟨(R (R Z1972 u98 98) u104 104),(R (R Z5569 u60 60) u124 124),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2774,(R (R Z6262 u40 40) u104 104),Z2774,Z2774⟩⟩,⟨⟨(R u72 Z289 72),Z3880,(R (R Z7684 u64 64) u88 88),(R u72 Z289 72)⟩,⟨Z1223,Z5279,Z1223,Z1223⟩,⟨Z2235,Z5659,Z2235,Z2235⟩,⟨(R u113 Z2934 113),(R Z6478 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4360 u60 60) u124 124),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1470 29),Z5363,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2433 u103 103),Z5801,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3207,Z6744,Z3207,Z3207⟩⟩,⟨⟨Z927,(R (R Z4544 u60 60) u124 124),Z927,Z927⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5455,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2591 49),Z6022,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3455,(R Z7067 u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3741,(R (R Z7541 u40 40) u104 104),(R u1 Z100 1)⟩,⟨Z1117,Z5215,Z1117,Z1117⟩,⟨(R u109 Z2115 109),Z5592,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2796,Z6366,Z2796,Z2796⟩⟩,⟨⟨Z343,Z4216,(R (R Z7758 u64 64) u98 98),Z343⟩,⟨Z1317,Z5306,Z1317,Z1317⟩,⟨Z2270,Z5697,Z2270,Z2270⟩,⟨(R Z2993 u124 124),(R (R Z6567 u64 64) u98 98),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4406,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1495 93),Z5383,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2493 49),(R (R Z5844 u60 60) u124 124),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3292,(R (R Z6810 u40 40) u104 104),Z3292,Z3292⟩⟩,⟨⟨Z967,(R (R Z4580 u60 60) u124 124),Z967,Z967⟩,⟨Z1789,Z5489,Z1789,Z1789⟩,⟨Z2651,Z6074,Z2651,Z2651⟩,⟨Z3500,Z7154,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z139,Z3795,(R (R Z7606 u40 40) u104 104),Z139⟩,⟨Z1151,Z5234,Z1151,Z1151⟩,⟨Z2166,(R (R Z5614 u60 60) u124 124),Z2166,Z2166⟩,⟨(R Z2834 u103 103),(R Z6402 u88 88),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z455,Z4256,(R (R Z7803 u40 40) u104 104),Z455⟩,⟨(R Z1359 u92 92),(R (R Z5324 u60 60) u124 124),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2319 109),Z5732,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3041,(R (R Z6604 u40 40) u104 104),Z3041,Z3041⟩⟩,⟨⟨(R u80 Z757 80),Z4445,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1530 93),(R (R Z5409 u60 60) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2517 113),(R (R Z5867 u60 60) u124 124),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3318,(R (R Z6856 u40 40) u104 104),Z3318,Z3318⟩⟩,⟨⟨Z990,Z4660,Z990,Z990⟩,⟨Z1832,Z5508,Z1832,Z1832⟩,⟨(R Z2680 u124 124),(R (R Z6138 u40 40) u104 104),(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3559,(R (R Z7268 u40 40) u104 104),Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3613,(R Z7277 u64 64),(R u1 Z8 1)⟩,⟨Z995,Z4671,Z995,Z995⟩,⟨(R Z1841 u40 40),Z5516,(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R u113 Z2714 113),Z6156,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u72 Z174 72),Z3816,Z7614,(R u72 Z174 72)⟩,⟨Z1167,Z5240,Z1167,Z1167⟩,⟨(R Z2183 u98 98),Z5621,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R Z2839 u103 103),Z6416,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z4280,(R (R Z7809 u40 40) u104 104),(R u14 (R u12 Z472 12) 14)⟩,⟨(R u28 Z1369 28),Z5329,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u109 Z2324 109),Z5737,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3046 u124 124),(R (R Z6614 u40 40) u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z4458 u60 60) u124 124),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u29 Z1555 29),(R (R Z5415 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2522,Z5875,Z2522,Z2522⟩,⟨Z3326,(R (R Z6861 u40 40) u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3652,(R (R Z7362 u40 40) u104 104),(R u65 Z30 65)⟩,⟨Z1019,Z4720,Z1019,Z1019⟩,⟨(R u109 Z1917 109),Z5538,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2756,Z6218,Z2756,Z2756⟩⟩,⟨⟨Z244,Z3857,(R (R (R Z7662 u40 40) u88 88) u104 104),Z244⟩,⟨Z1202,Z5259,Z1202,Z1202⟩,⟨Z2217,Z5645,Z2217,Z2217⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z6456 u88 88) u98 98),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z524,Z4334,Z524,Z524⟩,⟨Z1412,(R (R Z5349 u60 60) u124 124),Z1412,Z1412⟩,⟨(R u45 Z2394 45),Z5759,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3180 u64 64),Z6656,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z905,Z4511,Z905,Z905⟩,⟨(R u93 Z1594 93),Z5439,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2557 113),Z5996,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3373,(R (R Z7009 u40 40) u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3710,Z7496,(R u65 Z64 65)⟩,⟨(R u93 Z1083 93),Z5202,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z1990 39),Z5577,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2779,Z6278,Z2779,Z2779⟩⟩,⟨⟨(R u39 Z315 39),Z4192,(R Z7735 u98 98),(R u39 Z315 39)⟩,⟨Z1278,(R (R Z5295 u60 60) u124 124),Z1278,Z1278⟩,⟨Z2240,Z5675,Z2240,Z2240⟩,⟨Z2953,(R (R (R Z6540 u40 40) u98 98) u104 104),Z2953,Z2953⟩⟩,⟨⟨(R u12 Z567 12),Z4369,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1484 93),(R (R Z5370 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64),Z5810,(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64)⟩,⟨(R Z3234 u64 64),Z6761,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z932,Z4551,Z932,Z932⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5462,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2612 113),Z6038,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3463,(R (R (R Z7110 u40 40) u88 88) u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z113,Z3761,Z7546,Z113⟩,⟨Z1139,Z5220,Z1139,Z1139⟩,⟨Z2133,Z5597,Z2133,Z2133⟩,⟨(R u39 Z2804 39),Z6374,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4240,(R (R Z7773 u40 40) u104 104),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1341,(R (R Z5311 u60 60) u124 124),Z1341,Z1341⟩,⟨(R (R Z2292 u76 76) u124 124),Z5703,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R Z2998 u124 124),Z6580,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),Z4414,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨Z1500,Z5397,Z1500,Z1500⟩,⟨(R u113 Z2506 113),Z5852,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3300,(R Z6820 u88 88),Z3300,Z3300⟩⟩,⟨⟨Z972,Z4596,Z972,Z972⟩,⟨(R Z1813 u103 103),(R (R Z5496 u60 60) u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2661,Z6090,Z2661,Z2661⟩,⟨Z3519,Z7181,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3619,(R (R Z7324 u40 40) u104 104),(R u1 Z18 1)⟩,⟨Z999,(R (R Z4684 u60 60) u124 124),Z999,Z999⟩,⟨Z1854,Z5520,Z1854,Z1854⟩,⟨Z2731,Z6182,Z2731,Z2731⟩⟩,⟨⟨(R u72 Z186 72),Z3827,(R Z7629 u64 64),(R u72 Z186 72)⟩,⟨Z1186,(R (R Z5244 u60 60) u124 124),Z1186,Z1186⟩,⟨(R Z2187 u98 98),Z5632,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2847,Z6424,Z2847,Z2847⟩⟩,⟨⟨Z505,Z4297,(R (R (R Z7814 u40 40) u64 64) u104 104),Z505⟩,⟨Z1400,Z5335,Z1400,Z1400⟩,⟨(R u109 Z2356 109),Z5741,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3050 u124 124),(R (R Z6624 u40 40) u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4467,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u29 Z1566 29),Z5419,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2526 49),Z5960,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3333,(R Z6873 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z35,Z3672,(R (R Z7372 u40 40) u104 104),Z35⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z4726 u60 60) u124 124),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1934,Z5544,Z1934,Z1934⟩,⟨Z2764,Z6244,Z2764,Z2764⟩⟩,⟨⟨(R u14 Z267 14),Z3873,(R (R (R (R Z7666 u40 40) u64 64) u88 88) u104 104),(R u14 Z267 14)⟩,⟨Z1208,(R (R Z5265 u60 60) u124 124),Z1208,Z1208⟩,⟨Z2221,Z5649,Z2221,Z2221⟩,⟨(R u49 Z2895 49),(R (R (R Z6464 u40 40) u88 88) u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z551,Z4349,Z551,Z551⟩,⟨(R u28 (R u12 Z1419 12) 28),Z5353,(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u45 Z2398 45),(R (R Z5783 u60 60) u124 124),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3196,Z6666,Z3196,Z3196⟩⟩,⟨⟨Z920,Z4532,Z920,Z920⟩,⟨(R u28 Z1617 28),Z5447,(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨(R u49 Z2578 49),Z6006,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3384,(R Z7021 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3719,(R Z7505 u88 88),(R Z87 u98 98)⟩,⟨Z1098,Z5206,Z1098,Z1098⟩,⟨(R (R u39 Z1999 39) u40 40),(R (R Z5581 u60 60) u124 124),(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,⟨Z2783,Z6288,Z2783,Z2783⟩⟩,⟨⟨(R Z321 u8 8),Z4200,(R (R (R Z7743 u40 40) u98 98) u104 104),(R Z321 u8 8)⟩,⟨(R u93 Z1292 93),Z5299,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u12 Z2246 12),(R (R Z5690 u60 60) u124 124),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2978,(R Z6552 u98 98),Z2978,Z2978⟩⟩,⟨⟨(R u12 Z574 12),Z4378,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1488 93),Z5375,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2473,(R (R Z5814 u60 60) u124 124),Z2473,Z2473⟩,⟨Z3243,Z6772,Z3243,Z3243⟩⟩,⟨⟨Z941,Z4567,Z941,Z941⟩,⟨Z1735,Z5467,Z1735,Z1735⟩,⟨(R u113 Z2616 113),(R Z6054 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3488,(R (R Z7137 u40 40) u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3765,(R Z7571 u88 88),(R u65 Z118 65)⟩,⟨(R Z1143 u88 88),Z5226,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2146,Z5603,Z2146,Z2146⟩,⟨Z2815,Z6382,Z2815,Z2815⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4244 u60 60) u124 124),(R Z7781 u64 64),(R u1 Z415 1)⟩,⟨Z1352,Z5316,Z1352,Z1352⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R Z5714 u60 60) u124 124),(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,⟨Z3015,Z6590,Z3015,Z3015⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4422,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5401,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2510 113),Z5859,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3311 u124 124),(R (R Z6828 u64 64) u88 88),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨Z982,(R (R Z4611 u60 60) u124 124),Z982,Z982⟩,⟨Z1818,(R (R Z5500 u60 60) u124 124),Z1818,Z1818⟩,⟨Z2670,Z6114,Z2670,Z2670⟩,⟨Z3542,(R Z7231 u88 88),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R (R (R Z7335 u40 40) u88 88) u104 104),(R u65 Z22 65)⟩,⟨(R u28 Z1003 28),Z4696,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R (R Z1867 u98 98) u104 104),Z5527,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2743,Z6198,Z2743,Z2743⟩⟩,⟨⟨(R u1 Z200 1),Z3843,(R (R Z7646 u88 88) u98 98),(R u1 Z200 1)⟩,⟨Z1193,Z5248,Z1193,Z1193⟩,⟨Z2198,Z5637,Z2198,Z2198⟩,⟨(R (R Z2865 u40 40) u64 64),Z6434,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R Z509 u76 76),Z4306,Z7820,(R Z509 u76 76)⟩,⟨Z1404,Z5340,Z1404,Z1404⟩,⟨(R u109 Z2361 109),Z5745,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6632,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4476,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1580 93),Z5426,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2530 49),Z5976,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3340,(R (R Z6951 u40 40) u104 104),Z3340,Z3340⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3682,Z7378,(R u1 Z40 1)⟩,⟨(R (R Z1041 u88 88) u92 92),Z4732,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R (R Z1948 u40 40) u46 46),(R (R Z5556 u60 60) u124 124),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨Z2771,(R Z6256 u98 98),Z2771,Z2771⟩⟩,⟨⟨Z283,Z3877,(R Z7670 u88 88),Z283⟩,⟨Z1216,(R (R Z5274 u60 60) u124 124),Z1216,Z1216⟩,⟨Z2230,Z5654,Z2230,Z2230⟩,⟨(R u113 Z2927 113),(R Z6472 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z557,(R (R Z4357 u60 60) u124 124),Z557,Z557⟩,⟨(R u28 (R u12 Z1427 12) 28),(R (R Z5360 u60 60) u124 124),(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R u109 Z2420 109),Z5797,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3202,Z6696,Z3202,Z3202⟩⟩,⟨⟨Z924,(R (R Z4541 u60 60) u124 124),Z924,Z924⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z5451 u60 60) u124 124),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2588 49),Z6016,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3451,(R Z7056 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3737,(R (R Z7531 u40 40) u104 104),(R u1 Z91 1)⟩,⟨Z1109,Z5210,Z1109,Z1109⟩,⟨(R u45 Z2095 45),Z5586,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2787,(R Z6356 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u72 Z332 72),Z4212,(R (R (R (R Z7747 u40 40) u64 64) u98 98) u104 104),(R u72 Z332 72)⟩,⟨Z1307,Z5303,Z1307,Z1307⟩,⟨(R u12 Z2257 12),Z5694,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z2990,(R Z6560 u98 98),Z2990,Z2990⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z4395,(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨(R u93 Z1492 93),(R (R Z5379 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2482 u104 104),(R (R Z5840 u60 60) u124 124),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3260,Z6801,Z3260,Z3260⟩⟩,⟨⟨Z959,(R (R Z4577 u60 60) u124 124),Z959,Z959⟩,⟨(R u39 Z1770 39),(R (R Z5478 u60 60) u124 124),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2647,Z6066,Z2647,Z2647⟩,⟨Z3495,(R (R Z7148 u40 40) u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3774,(R (R (R Z7589 u40 40) u98 98) u104 104),(R u65 Z128 65)⟩,⟨(R Z1147 u88 88),Z5231,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2158 u46 46),Z5607,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z2822,Z6392,Z2822,Z2822⟩⟩,⟨⟨(R u65 Z441 65),Z4252,(R (R Z7800 u40 40) u104 104),(R u65 Z441 65)⟩,⟨(R Z1356 u92 92),Z5321,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2316 109),(R (R Z5722 u60 60) u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3023 u60 60),(R Z6598 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z750 u13 13),Z4433,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z5405 u60 60) u124 124),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2514 113),Z5864,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3315 u124 124),(R Z6842 u98 98),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨Z986,Z4620,Z986,Z986⟩,⟨Z1826,Z5505,Z1826,Z1826⟩,⟨Z2677,(R Z6132 u98 98),Z2677,Z2677⟩,⟨Z3550,(R (R Z7265 u40 40) u104 104),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3644,(R Z7339 u88 88),(R u65 Z26 65)⟩,⟨(R u28 Z1007 28),(R (R Z4711 u60 60) u124 124),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1871,Z5531,Z1871,Z1871⟩,⟨Z2750,Z6206,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z227 65),Z3850,(R Z7654 u88 88),(R u65 Z227 65)⟩,⟨(R Z1197 u88 88),Z5253,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2209,Z5641,Z2209,Z2209⟩,⟨Z2871,Z6444,Z2871,Z2871⟩⟩,⟨⟨(R u12 Z515 12),Z4320,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R Z1408 u92 92),Z5345,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z5750 u60 60) u124 124),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6644,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4502 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1590 93),Z5431,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2550 113),(R Z5984 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3353,(R Z6975 u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3703,(R Z7489 u88 88),(R u1 Z44 1)⟩,⟨(R u93 Z1070 93),Z5196,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1973 u98 98) u104 104),Z5571,(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2775,(R (R Z6264 u40 40) u104 104),Z2775,Z2775⟩⟩,⟨⟨Z292,Z3881,(R (R Z7686 u64 64) u88 88),Z292⟩,⟨(R Z1224 u8 8),Z5280,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2236,(R (R Z5660 u60 60) u124 124),Z2236,Z2236⟩,⟨(R u113 Z2939 113),(R Z6488 u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z561 u76 76),Z4362,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1472 29),Z5364,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2435,(R (R Z5804 u60 60) u124 124),Z2435,Z2435⟩,⟨Z3208,Z6748,Z3208,Z3208⟩⟩,⟨⟨Z928,Z4546,Z928,Z928⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5457,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2602 113),Z6024,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3456,(R (R Z7087 u40 40) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3756,(R (R Z7542 u40 40) u104 104),(R u1 Z101 1)⟩,⟨Z1119,Z5216,Z1119,Z1119⟩,⟨(R u109 Z2116 109),Z5593,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u39 Z2797 39),Z6368,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R Z352 u103 103),Z4219,(R (R Z7769 u40 40) u104 104),(R Z352 u103 103)⟩,⟨(R u28 Z1321 28),(R (R Z5307 u60 60) u124 124),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2273,(R (R Z5699 u60 60) u124 124),Z2273,Z2273⟩,⟨(R Z2994 u124 124),(R (R Z6570 u40 40) u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4408,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1496 93),Z5385,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2494 49),Z5846,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3293,Z6812,Z3293,Z3293⟩⟩,⟨⟨Z968,Z4584,Z968,Z968⟩,⟨Z1799,(R (R Z5491 u60 60) u124 124),Z1799,Z1799⟩,⟨(R Z2652 u60 60),Z6078,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3501,(R Z7157 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z141,Z3799,(R (R Z7607 u40 40) u104 104),Z141⟩,⟨Z1152,Z5235,Z1152,Z1152⟩,⟨Z2174,Z5615,Z2174,Z2174⟩,⟨Z2835,(R Z6404 u88 88),Z2835,Z2835⟩⟩,⟨⟨Z459,Z4258,(R (R Z7804 u40 40) u104 104),Z459⟩,⟨Z1360,Z5325,Z1360,Z1360⟩,⟨(R u109 Z2320 109),Z5733,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3042,(R (R Z6606 u40 40) u104 104),Z3042,Z3042⟩⟩,⟨⟨(R u80 Z758 80),Z4447,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1531 93),Z5410,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2518 113),Z5868,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3319,(R (R Z6857 u40 40) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u28 Z991 28),(R (R Z4662 u60 60) u124 124),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1833,Z5510,Z1833,Z1833⟩,⟨Z2681,(R (R Z6140 u40 40) u104 104),Z2681,Z2681⟩,⟨Z3561,(R (R Z7269 u40 40) u104 104),Z3561,Z3561⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3614,(R (R Z7312 u40 40) u104 104),(R u1 Z11 1)⟩,⟨Z996,Z4672,Z996,Z996⟩,⟨(R Z1844 u40 40),Z5517,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2719 113),Z6164,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u72 Z179 72),Z3817,Z7615,(R u72 Z179 72)⟩,⟨Z1170,Z5241,Z1170,Z1170⟩,⟨(R Z2184 u98 98),(R (R Z5622 u60 60) u124 124),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2840,(R (R Z6418 u40 40) u104 104),Z2840,Z2840⟩⟩,⟨⟨(R u12 Z475 12),Z4288,(R (R Z7810 u40 40) u104 104),(R u12 Z475 12)⟩,⟨(R u28 Z1370 28),Z5330,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u109 Z2325 109),Z5738,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3047 u124 124),(R (R Z6616 u40 40) u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z4460 u60 60) u124 124),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u29 Z1556 29),(R (R Z5416 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2523 49),Z5899,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3327,(R (R (R Z6862 u40 40) u64 64) u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3654,(R Z7369 u64 64),(R u65 Z31 65)⟩,⟨Z1025,(R (R Z4722 u60 60) u124 124),Z1025,Z1025⟩,⟨(R Z1920 u103 103),(R (R Z5539 u60 60) u124 124),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2757,Z6224,Z2757,Z2757⟩⟩,⟨⟨Z247,Z3861,(R (R (R Z7663 u40 40) u88 88) u104 104),Z247⟩,⟨Z1203,Z5261,Z1203,Z1203⟩,⟨Z2218,Z5646,Z2218,Z2218⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6458 u88 88),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z531,Z4336,Z531,Z531⟩,⟨(R u28 Z1414 28),Z5350,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u45 Z2395 45),(R (R Z5771 u60 60) u124 124),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R (R Z3181 u46 46) u64 64),Z6658,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z906,Z4512,Z906,Z906⟩,⟨(R u93 Z1595 93),(R (R Z5440 u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2575,(R (R Z5998 u40 40) u104 104),Z2575,Z2575⟩,⟨Z3375,(R (R Z7010 u40 40) u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3715,Z7497,(R u65 Z66 65)⟩,⟨(R u93 Z1088 93),Z5203,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u39 Z1993 39),(R (R Z5578 u60 60) u124 124),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2780,Z6280,Z2780,Z2780⟩⟩,⟨⟨(R u39 Z318 39),Z4195,(R (R Z7740 u64 64) u98 98),(R u39 Z318 39)⟩,⟨(R u93 Z1281 93),Z5296,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2241,(R (R Z5677 u60 60) u124 124),Z2241,Z2241⟩,⟨Z2965,(R Z6544 u98 98),Z2965,Z2965⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z4372,(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u93 Z1485 93),Z5371,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64),(R (R Z5811 u60 60) u124 124),(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64)⟩,⟨(R Z3235 u64 64),(R Z6763 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z933,Z4552,Z933,Z933⟩,⟨Z1723,Z5463,Z1723,Z1723⟩,⟨(R u113 Z2613 113),Z6046,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3464,(R Z7111 u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3762,Z7549,(R u65 Z115 65)⟩,⟨Z1140,Z5221,Z1140,Z1140⟩,⟨Z2136,Z5599,Z2136,Z2136⟩,⟨Z2805,Z6376,Z2805,Z2805⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R (R Z4241 u60 60) u124 124),(R (R Z7774 u40 40) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1342,Z5312,Z1342,Z1342⟩,⟨(R (R Z2293 u76 76) u124 124),(R (R Z5705 u60 60) u124 124),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z2999,Z6584,Z2999,Z2999⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z4416,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R u29 Z1502 29),Z5398,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2507 113),(R (R Z5854 u60 60) u124 124),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3304,(R (R (R Z6821 u40 40) u88 88) u104 104),Z3304,Z3304⟩⟩,⟨⟨Z979,Z4599,Z979,Z979⟩,⟨(R Z1814 u103 103),Z5497,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2664,Z6094,Z2664,Z2664⟩,⟨Z3528,(R (R Z7207 u40 40) u104 104),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,Z7327,(R u65 Z19 65)⟩,⟨(R u28 Z1000 28),Z4687,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1864,Z5521,Z1864,Z1864⟩,⟨Z2734,(R Z6186 u88 88),Z2734,Z2734⟩⟩,⟨⟨(R Z191 u76 76),Z3829,(R (R Z7643 u88 88) u98 98),(R Z191 u76 76)⟩,⟨Z1187,Z5245,Z1187,Z1187⟩,⟨(R Z2188 u98 98),Z5633,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2853,Z6426,Z2853,Z2853⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4298,(R (R (R Z7816 u40 40) u64 64) u104 104),(R (R Z506 u76 76) u78 78)⟩,⟨Z1401,(R (R Z5337 u60 60) u124 124),Z1401,Z1401⟩,⟨(R u109 Z2357 109),Z5742,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3051,(R (R (R Z6626 u40 40) u64 64) u104 104),Z3051,Z3051⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4468,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1567 29),Z5422,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2527 49),Z5962,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3335,(R (R Z6893 u40 40) u104 104),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3675,(R (R Z7373 u40 40) u104 104),(R u1 Z36 1)⟩,⟨(R Z1038 u88 88),(R (R Z4727 u60 60) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1943,Z5547,Z1943,Z1943⟩,⟨Z2768,(R Z6246 u88 88),Z2768,Z2768⟩⟩,⟨⟨(R Z270 u8 8),Z3874,(R Z7667 u88 88),(R Z270 u8 8)⟩,⟨Z1210,Z5266,Z1210,Z1210⟩,⟨Z2223,(R (R Z5650 u60 60) u124 124),Z2223,Z2223⟩,⟨(R u49 Z2901 49),(R Z6466 u88 88),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z554,Z4350,Z554,Z554⟩,⟨(R u28 (R u12 Z1421 12) 28),Z5354,(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨(R u109 Z2409 109),Z5785,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3198,Z6668,Z3198,Z3198⟩⟩,⟨⟨Z921,Z4534,Z921,Z921⟩,⟨(R (R Z1630 u16 16) u64 64),Z5448,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2579 49),Z6008,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3385,(R (R Z7045 u40 40) u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z88,Z3724,(R Z7506 u88 88),Z88⟩,⟨Z1105,Z5207,Z1105,Z1105⟩,⟨(R (R u39 Z2001 39) u40 40),Z5583,(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,⟨Z2784,Z6350,Z2784,Z2784⟩⟩,⟨⟨(R u72 Z328 72),Z4202,(R (R (R Z7744 u40 40) u98 98) u104 104),(R u72 Z328 72)⟩,⟨(R u93 Z1293 93),(R (R Z5300 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u12 Z2249 12),Z5691,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2979,(R Z6554 u98 98),Z2979,Z2979⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),Z4380,(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨(R u93 Z1489 93),Z5376,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u80 Z2474 80),(R (R Z5815 u60 60) u124 124),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3245,(R Z6794 u88 88),Z3245,Z3245⟩⟩,⟨⟨Z955,Z4568,Z955,Z955⟩,⟨Z1736,(R (R Z5470 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u113 Z2617 113),(R Z6056 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3489,(R (R Z7145 u40 40) u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3767,(R Z7572 u88 88),(R u65 Z125 65)⟩,⟨(R Z1144 u88 88),Z5228,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2150,Z5604,Z2150,Z2150⟩,⟨Z2817,Z6384,Z2817,Z2817⟩⟩,⟨⟨(R u1 Z421 1),Z4247,(R (R Z7797 u40 40) u104 104),(R u1 Z421 1)⟩,⟨Z1353,Z5317,Z1353,Z1353⟩,⟨(R u109 Z2313 109),Z5718,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3016,Z6592,Z3016,Z3016⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4425,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1507 29),Z5402,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2511 113),(R (R Z5860 u60 60) u124 124),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3312 u124 124),(R Z6839 u98 98),(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨Z983,(R (R Z4612 u60 60) u124 124),Z983,Z983⟩,⟨Z1820,Z5501,Z1820,Z1820⟩,⟨Z2673,Z6118,Z2673,Z2673⟩,⟨Z3545,(R (R Z7237 u64 64) u88 88),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,(R Z7336 u88 88),(R u65 Z23 65)⟩,⟨(R u28 Z1004 28),(R (R Z4698 u60 60) u124 124),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R Z1868 u98 98),Z5528,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2745,Z6200,Z2745,Z2745⟩⟩,⟨⟨(R u1 Z201 1),Z3845,(R (R (R Z7651 u64 64) u88 88) u98 98),(R u1 Z201 1)⟩,⟨Z1194,Z5249,Z1194,Z1194⟩,⟨Z2199,Z5638,Z2199,Z2199⟩,⟨(R (R Z2866 u40 40) u64 64),Z6436,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4313,(R Z7831 u64 64),(R (R Z511 u76 76) u78 78)⟩,⟨Z1405,Z5341,Z1405,Z1405⟩,⟨(R u109 Z2363 109),(R (R Z5747 u60 60) u124 124),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6636,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4487,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1581 93),(R (R Z5428 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2531 49),Z5978,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3341,(R Z6958 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3684,Z7379,(R u1 Z41 1)⟩,⟨Z1042,Z5193,Z1042,Z1042⟩,⟨Z1960,Z5567,Z1960,Z1960⟩,⟨Z2772,Z6258,Z2772,Z2772⟩⟩,⟨⟨(R u72 Z285 72),Z3878,(R Z7671 u88 88),(R u72 Z285 72)⟩,⟨Z1219,Z5275,Z1219,Z1219⟩,⟨Z2231,Z5657,Z2231,Z2231⟩,⟨(R u113 Z2928 113),(R Z6474 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z558,(R (R Z4358 u60 60) u124 124),Z558,Z558⟩,⟨(R u28 (R u12 Z1430 12) 28),Z5361,(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R u109 Z2421 109),(R (R Z5799 u60 60) u124 124),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3205,(R Z6706 u64 64),Z3205,Z3205⟩⟩,⟨⟨Z925,(R (R Z4542 u60 60) u124 124),Z925,Z925⟩,⟨Z1659,Z5452,Z1659,Z1659⟩,⟨(R u49 Z2589 49),Z6018,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3452,(R (R Z7060 u40 40) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3738,(R (R Z7539 u40 40) u104 104),(R u1 Z92 1)⟩,⟨Z1111,Z5211,Z1111,Z1111⟩,⟨Z2107,Z5587,Z2107,Z2107⟩,⟨(R u39 Z2790 39),(R Z6362 u98 98),(R u39 Z2790 39),(R u39 Z2790 39)⟩⟩,⟨⟨(R u72 Z334 72),Z4214,(R Z7748 u98 98),(R u72 Z334 72)⟩,⟨(R u28 Z1310 28),(R (R Z5304 u60 60) u124 124),(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨(R u12 Z2260 12),(R (R Z5695 u60 60) u124 124),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2991,(R Z6564 u98 98),Z2991,Z2991⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z4396,(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨(R u93 Z1493 93),Z5380,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2490 49),Z5841,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3261,(R Z6805 u64 64),Z3261,Z3261⟩⟩,⟨⟨Z960,(R (R Z4578 u60 60) u124 124),Z960,Z960⟩,⟨(R u39 Z1783 39),Z5480,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R Z2649 u60 60),(R (R Z6070 u40 40) u104 104),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3496,(R (R (R Z7151 u40 40) u64 64) u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3793,(R (R Z7597 u40 40) u104 104),(R u65 Z129 65)⟩,⟨Z1148,(R (R Z5232 u60 60) u124 124),Z1148,Z1148⟩,⟨(R Z2159 u46 46),Z5610,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2828,Z6396,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z446 65),Z4253,(R (R Z7801 u40 40) u104 104),(R u65 Z446 65)⟩,⟨(R Z1357 u92 92),Z5322,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2317 109),Z5723,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3037,(R (R Z6602 u40 40) u104 104),Z3037,Z3037⟩⟩,⟨⟨(R u80 Z755 80),Z4436,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1527 93),Z5406,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2515 113),Z5865,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3316 u124 124),(R (R Z6848 u40 40) u104 104),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z988,Z4651,Z988,Z988⟩,⟨Z1827,(R (R Z5506 u60 60) u124 124),Z1827,Z1827⟩,⟨(R Z2678 u124 124),Z6134,(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3551,(R (R Z7266 u40 40) u104 104),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3645,(R Z7341 u88 88),(R u65 Z27 65)⟩,⟨Z1008,(R (R Z4712 u60 60) u124 124),Z1008,Z1008⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5535,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2751,Z6208,Z2751,Z2751⟩⟩,⟨⟨(R u65 Z232 65),Z3854,(R Z7658 u88 88),(R u65 Z232 65)⟩,⟨(R Z1198 u88 88),Z5254,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2211,Z5642,Z2211,Z2211⟩,⟨Z2877,(R Z6446 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u12 Z518 12),Z4326,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R Z1409 u92 92),Z5346,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2385 45),(R (R Z5751 u60 60) u124 124),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6648,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z883,(R (R Z4503 u60 60) u124 124),Z883,Z883⟩,⟨(R u93 Z1591 93),Z5432,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2552 113),(R Z5990 u98 98),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3357,(R (R Z6981 u64 64) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3704,(R (R Z7493 u40 40) u104 104),(R u1 Z45 1)⟩,⟨(R u93 Z1076 93),Z5197,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1974 u104 104),Z5573,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2776,Z6268,Z2776,Z2776⟩⟩,⟨⟨(R Z298 u78 78),Z3882,(R (R Z7687 u64 64) u88 88),(R Z298 u78 78)⟩,⟨(R Z1225 u8 8),Z5281,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2237,Z5661,Z2237,Z2237⟩,⟨Z2942,(R Z6534 u98 98),Z2942,Z2942⟩⟩,⟨⟨(R Z562 u76 76),Z4364,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1474 29),Z5367,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R (R Z2456 u40 40) u46 46) u64 64),Z5807,(R (R (R Z2456 u40 40) u46 46) u64 64),(R (R (R Z2456 u40 40) u46 46) u64 64)⟩,⟨Z3209,(R Z6752 u88 88),Z3209,Z3209⟩⟩,⟨⟨Z929,Z4547,Z929,Z929⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5458,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2603 113),(R Z6026 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3458,(R (R Z7099 u40 40) u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3758,(R (R Z7543 u40 40) u104 104),(R u1 Z102 1)⟩,⟨Z1120,Z5217,Z1120,Z1120⟩,⟨(R u109 Z2121 109),Z5594,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u39 Z2801 39),(R (R Z6370 u40 40) u104 104),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u72 Z380 72),Z4220,(R (R Z7770 u40 40) u104 104),(R u72 Z380 72)⟩,⟨(R u28 Z1322 28),Z5308,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2279,Z5700,Z2279,Z2279⟩,⟨(R Z2995 u124 124),(R (R Z6572 u40 40) u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4410 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1497 93),(R (R Z5387 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2497 49),(R (R Z5847 u60 60) u124 124),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3294,Z6813,Z3294,Z3294⟩⟩,⟨⟨Z969,Z4586,Z969,Z969⟩,⟨Z1800,Z5492,Z1800,Z1800⟩,⟨(R Z2653 u60 60),Z6082,(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3503,(R Z7169 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3800,(R (R Z7608 u40 40) u104 104),(R u12 Z161 12)⟩,⟨Z1154,Z5236,Z1154,Z1154⟩,⟨Z2175,Z5616,Z2175,Z2175⟩,⟨(R Z2836 u103 103),(R Z6410 u98 98),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4273,(R (R Z7806 u40 40) u104 104),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u28 Z1364 28),Z5326,(R u28 Z1364 28),(R u28 Z1364 28)⟩,⟨(R u109 Z2321 109),Z5734,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3043,(R (R Z6608 u40 40) u104 104),Z3043,Z3043⟩⟩,⟨⟨(R u80 Z759 80),Z4449,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1533 93),Z5411,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2519 113),(R (R Z5869 u60 60) u124 124),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3320,(R (R Z6858 u40 40) u104 104),Z3320,Z3320⟩⟩,⟨⟨Z992,(R (R Z4663 u60 60) u124 124),Z992,Z992⟩,⟨Z1834,Z5512,Z1834,Z1834⟩,⟨(R u49 Z2682 49),Z6142,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3589,(R (R Z7270 u40 40) u104 104),Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40712 ok40712)
