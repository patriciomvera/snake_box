import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s21743 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 711654511487467548) (lf 155659) (lf 155659)) (node (lf 8486322024707295297670) (lf 1933420) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 14027399313) (lf 3506491)) (node (node (lf 5033287691) (lf 7379481342685233922078) (lf 5033287691) (lf 5033287691)) (lf 3691421747) (lf 193520556818512) (lf 3383707)) (node (node (lf 1220629) (lf 7379508371979579588652) (lf 1220629) (lf 1220629)) (lf 499763) (lf 15906676909) (lf 85771571429404)) (node (node (lf 31337759301653) (lf 100064014630966) (lf 31337759301653) (lf 31337759301653)) (lf 954873085387358340) (lf 2007225) (lf 86871619387416))) (node (node (node (lf 872488965) (lf 774704904257503260) (lf 872488965) (lf 872488965)) (node (lf 59926403915789) (lf 114362363281476) (lf 59926403915789) (lf 59926403915789)) (lf 1531287650685304900) (lf 3359063)) (node (node (lf 86321394720901) (lf 7822320294045380313118) (lf 86321394720901) (lf 86321394720901)) (lf 31339638464533) (lf 7047258149) (lf 10940022812)) (node (node (lf 117110136283283) (lf 900814491930394668) (lf 117110136283283) (lf 117110136283283)) (lf 4094074925) (lf 1958065) (lf 13422952520)) (node (node (lf 156132597465100) (lf 96766150443016) (lf 156132597465100) (lf 156132597465100)) (lf 57729259987013) (lf 3326211) (lf 10201579544))) (node (node (node (lf 2617319431) (lf 819740902544556060) (lf 2617319431) (lf 2617319431)) (lf 8707709974640019669132) (lf 135804116066455) (lf 3342691)) (node (node (lf 9731956875) (lf 98967723868206) (lf 9731956875) (lf 9731956875)) (lf 9002857884217955877012) (lf 7986864231) (lf 786499)) (node (node (lf 1237015) (lf 963865983540789294) (lf 1237015) (lf 1237015)) (lf 4228309023) (lf 1108019665060905138) (lf 95667176325166)) (node (node (lf 122058542669974) (lf 7674593210272011567118) (lf 122058542669974) (lf 122058542669974)) (lf 1925323) (lf 3408153) (lf 6715425574329711493144))) (node (node (node (lf 7305658333200028598407) (lf 10603724830) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 96218744414351) (lf 1728715) (lf 3211639)) (node (node (lf 97316511015053) (lf 786496) (lf 97316511015053) (lf 97316511015053)) (lf 9076653869361651925142) (lf 197919140266056) (lf 810731505474502680)) (node (node (lf 118208171548823) (lf 98964502741044) (lf 118208171548823) (lf 118208171548823)) (lf 581699) (lf 69826975162455) (lf 954873081829687368)) (node (node (lf 1026919682631049378) (lf 107763951239216) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 16040730767) (lf 3326247) (lf 83571339952152)))) (node (node (node (node (lf 1138821) (lf 100066027552796) (lf 1138821) (lf 1138821)) (node (lf 11745468587) (lf 6789149506826970382372) (lf 11745468587) (lf 11745468587)) (lf 5839167571) (lf 3408193)) (node (node (lf 11476787339) (lf 810734798640676894) (lf 11476787339) (lf 11476787339)) (lf 12282405043) (lf 1990885) (lf 3539327)) (node (node (lf 29139004497941) (lf 7379517379178834346028) (lf 29139004497941) (lf 29139004497941)) (lf 1564861) (lf 69826438291503) (lf 783713206245113886)) (node (node (lf 1261038683667202056) (lf 963886874261880896) (lf 1261038683667202056) (lf 1261038683667202056)) (lf 56630687883271) (lf 25502318652) (lf 711652308303462424))) (node (node (node (lf 4630683653) (lf 783712101364776988) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292645) (lf 127557308317776) (lf 97318390292645) (lf 97318390292645)) (lf 117112149942421) (lf 3391835)) (node (node (lf 6346382602072256233604) (lf 954849990877544478) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 93089501971846011145191444) (lf 15638241445) (lf 89620801650718)) (node (node (lf 99516071190661) (lf 963864886713696300) (lf 99516071190661) (lf 99516071190661)) (lf 499757) (lf 1941681) (lf 1179774)) (node (node (lf 121506572181645) (lf 114358336749576) (lf 121506572181645) (lf 121506572181645)) (lf 57729796874309) (lf 3547567) (lf 774702703086764056))) (node (node (node (lf 4765048839) (lf 85768349941788) (lf 4765048839) (lf 4765048839)) (lf 26941189349391) (lf 1108003719927611542) (lf 3342697)) (node (node (lf 96217938927759) (lf 117659421818926) (lf 96217938927759) (lf 96217938927759)) (lf 65424767508531) (lf 6912794663) (lf 819750800632234030)) (node (node (lf 47830836387863) (lf 900815591442022446) (lf 47830836387863) (lf 47830836387863)) (lf 8523341855) (lf 7852564533) (lf 954862086713409588)) (node (node (lf 319523) (lf 101165002326036) (lf 319523) (lf 319523)) (lf 7315480589) (lf 3440925) (lf 7896017195049270280216))) (node (node (node (lf 110510650499207) (lf 10603986974) (lf 110510650499207) (lf 110510650499207)) (lf 8781505959783715651726) (lf 1826911) (lf 3342711)) (node (node (lf 936828446616682632) (lf 14362083414) (lf 936828446616682632) (lf 936828446616682632)) (lf 1515577) (lf 1908937) (lf 954846693550620696)) (node (node (lf 100615985488019) (lf 963869284760207412) (lf 100615985488019) (lf 100615985488019)) (lf 1630403) (lf 16577880279) (lf 9664708704)) (node (node (lf 1368103) (lf 127555160834096) (lf 1368103) (lf 1368103)) (lf 14966907023) (lf 3211569) (lf 7896161310237346398232)))) (node (node (node (node (lf 1204359) (lf 117658213859356) (lf 1204359) (lf 1204359)) (node (lf 15772016811) (lf 114360350015526) (lf 15772016811) (lf 15772016811)) (lf 14295916691) (lf 3522881)) (node (node (lf 1946263563) (lf 810734802801426462) (lf 1946263563) (lf 1946263563)) (lf 16308953267) (lf 1892547) (lf 9664200739)) (node (node (lf 46731190509573) (lf 819749698637578284) (lf 46731190509573) (lf 46731190509573)) (lf 1564843) (lf 1958119) (lf 900806796556959774)) (node (node (lf 828746454143238280) (lf 117656200593472) (lf 828746454143238280) (lf 828746454143238280)) (lf 15503794375) (lf 1720444884563509310) (lf 711652312464211992))) (node (node (node (lf 13221568645) (lf 783712103512260636) (lf 13221568645) (lf 13221568645)) (lf 97318390243469) (lf 1098999269653364932) (lf 3440993)) (node (node (lf 774704907278172292) (lf 95669054717996) (lf 774704907278172292) (lf 774704907278172292)) (lf 103916265447589) (lf 16443547845) (lf 11678277678)) (node (node (lf 117108525670533) (lf 810743598894448686) (lf 117108525670533) (lf 117108525670533)) (lf 12684992669) (lf 1712305) (lf 94567664189484)) (node (node (lf 120958896808076) (lf 107761535320076) (lf 120958896808076) (lf 120958896808076)) (lf 1044949476249747652) (lf 3326217) (lf 774702707247513624))) (node (node (node (lf 11208302727) (lf 954848889352650780) (lf 11208302727) (lf 11208302727)) (lf 61026184060943) (lf 778315) (lf 3285391)) (node (node (lf 10671480971) (lf 12080382004) (lf 10671480971) (lf 10671480971)) (lf 65424633258007) (lf 16040911015) (lf 98964502642723)) (node (node (lf 47830836371463) (lf 95665968119854) (lf 47830836371463) (lf 47830836371463)) (lf 105015575691422) (lf 16443662517) (lf 900819990696493110)) (node (node (lf 1368227) (lf 96768029491236) (lf 1368227) (lf 1368227)) (lf 7315431437) (lf 3359007) (lf 7379517368183718068248))) (node (node (node (lf 110511187435657) (lf 6715389548831227346974) (lf 110511187435657) (lf 110511187435657)) (lf 35737416622125) (lf 8523604055) (lf 3375485)) (node (node (lf 936845489248239752) (lf 6715398563727063498796) (lf 936845489248239752) (lf 936845489248239752)) (lf 35737953542169) (lf 1071986469458493610) (lf 10470162460)) (node (node (lf 118208171532423) (lf 100062001102902) (lf 118208171532423) (lf 118208171532423)) (lf 6778691653) (lf 16577650871) (lf 6420169582758764707864)) (node (node (lf 10847144907794593103878) (lf 114361557975096) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 999913480043151502) (lf 3309875) (lf 83571340214296)))) (node (node (node (node (lf 1335435) (lf 6715389547731715719196) (lf 1335435) (lf 1335435)) (node (lf 59926672416811) (lf 127555160834096) (lf 59926672416811) (lf 59926672416811)) (lf 8929188018558074372242) (lf 3342663)) (node (node (lf 3020136461) (lf 954849988058808350) (lf 3020136461) (lf 3020136461)) (lf 31339638579221) (lf 8929278100447367282850) (lf 963859940656201752)) (node (node (lf 99516071190675) (lf 94564442964012) (lf 99516071190675) (lf 99516071190675)) (lf 4362575925) (lf 16040911023) (lf 11678122030)) (node (node (lf 101165338640520) (lf 963886876946251860) (lf 101165338640520) (lf 101165338640520)) (lf 14430036103) (lf 3227907) (lf 100065759117336))) (node (node (node (lf 11074183301) (lf 810733701276532764) (lf 11074183301) (lf 11074183301)) (lf 6936768500368374268044) (lf 1098999269653250196) (lf 3162467)) (node (node (lf 25840603750407) (lf 116559775957036) (lf 25840603750407) (lf 25840603750407)) (lf 6936804533563976614036) (lf 7449944167) (lf 1597504)) (node (node (lf 7822122132367603810436) (lf 7896026214343152943150) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4362592303) (lf 7986896947) (lf 819750799357165614)) (node (node (lf 1288081174635470862) (lf 96766553096206) (lf 1288081174635470862) (lf 1288081174635470862)) (lf 1044949476249731208) (lf 3277077) (lf 7379481339386699038744))) (node (node (node (lf 13355835527) (lf 94568603549726) (lf 13355835527) (lf 13355835527)) (lf 91277957943850287122169894) (lf 1810643) (lf 3195253)) (node (node (lf 11745222791) (lf 12214599734) (lf 11745222791) (lf 11745222791)) (lf 100617327796375) (lf 9076870068535266164902) (lf 711652313672171544)) (node (node (lf 100615582834835) (lf 819754096684089396) (lf 100615582834835) (lf 100615582834835)) (lf 1441187619047702584) (lf 16443416757) (lf 109960827043904)) (node (node (lf 10773348927598900822020) (lf 96768163708966) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 14027415695) (lf 3522847) (lf 900803493190172696))) (node (node (node (lf 900803498022609030) (lf 7895981169550786134046) (lf 900803498022609030) (lf 900803498022609030)) (lf 11879702673) (lf 14967038111) (lf 3473789)) (node (node (lf 10134659219) (lf 7895990184446622285868) (lf 10134659219) (lf 10134659219)) (lf 12416639129) (lf 893029) (lf 819740903752515612)) (node (node (lf 7895918115861830975622) (lf 954863183003811894) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 117111478853765) (lf 16577896633) (lf 7379400274593406222360)) (node (node (lf 819750800901554310) (lf 1622086) (lf 819750800901554310) (lf 819750800901554310)) (lf 1071978770662473870) (lf 3424567) (lf 6715326497336932417564))))) (node (node (node (node (node (lf 286739) (lf 94568469331996) (lf 286739) (lf 286739)) (node (lf 3154485291) (lf 1949806) (lf 3154485291) (lf 3154485291)) (lf 1712273) (lf 3522875)) (node (node (lf 9597722763) (lf 7822203200455068467230) (lf 9597722763) (lf 9597722763)) (lf 3557187603) (lf 23623114832) (lf 3408255)) (node (node (lf 15944596496403) (lf 7822230229749414133804) (lf 15944596496403) (lf 15944596496403)) (lf 516147) (lf 130307833233580) (lf 85771571675164)) (node (node (lf 31337759285257) (lf 954873077803057216) (lf 31337759285257) (lf 31337759285257)) (lf 1026930679425286276) (lf 1908921) (lf 6346391613663047041048))) (node (node (node (lf 2483101701) (lf 774704906270769180) (lf 2483101701) (lf 2483101701)) (node (lf 90673421238059478307651620) (lf 127556503011396) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1531270608053633044) (lf 3424599)) (node (node (lf 95117487743109) (lf 7896107270340352737310) (lf 95117487743109) (lf 95117487743109)) (lf 64325255864357) (lf 7852630117) (lf 10603487262)) (node (node (lf 86321931657349) (lf 7896161321232462676012) (lf 86321931657349) (lf 86321931657349)) (lf 4094074909) (lf 1941737) (lf 14228258900)) (node (node (lf 156134677913620) (lf 101164197019656) (lf 156134677913620) (lf 156134677913620)) (lf 40136939708425) (lf 3416479) (lf 6420241640352802766872))) (node (node (node (lf 4764803079) (lf 900805692213428252) (lf 4764803079) (lf 4764803079)) (lf 8707709976289488437388) (lf 1108007568553951430) (lf 3178857)) (node (node (lf 87420906365063) (lf 100067235512366) (lf 87420906365063) (lf 87420906365063)) (lf 9002857885867424645268) (lf 7449927751) (lf 1335422)) (node (node (lf 17044108140563) (lf 95663954591790) (lf 17044108140563) (lf 17044108140563)) (lf 8523341879) (lf 2007157) (lf 819754097892048948)) (node (node (lf 122058542669966) (lf 96766553096206) (lf 122058542669966) (lf 122058542669966)) (lf 1663115) (lf 3424537) (lf 810731500105793560))) (node (node (node (lf 1122313) (lf 109961766567966) (lf 1122313) (lf 1122313)) (lf 7010555477762724118670) (lf 122060556353738) (lf 3228023)) (node (node (lf 97316511015049) (lf 1032256) (lf 97316511015049) (lf 97316511015049)) (lf 9076626847213796245654) (lf 197919140249672) (lf 819738704729260056)) (node (node (lf 100615582834823) (lf 900818889976905780) (lf 100615582834823) (lf 100615582834823)) (lf 614467) (lf 69826975031351) (lf 109960827486280)) (node (node (lf 1026915284114751620) (lf 108863462883376) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 16040681671) (lf 3457325) (lf 7822320290746845429784)))) (node (node (node (node (lf 1204357) (lf 10469507100) (lf 1204357) (lf 1204357)) (node (lf 11611234443) (lf 8781397866791225835556) (lf 11611234443) (lf 11611234443)) (lf 7718232147) (lf 3440961)) (node (node (lf 13624270987) (lf 7379508364282998194206) (lf 13624270987) (lf 13624270987)) (lf 12148170899) (lf 1876163) (lf 1335440)) (node (node (lf 46731190542357) (lf 7822239236948668891180) (lf 46731190542357) (lf 46731190542357)) (lf 1548467) (lf 1648378493627318318) (lf 810734804009386014)) (node (node (lf 84122774184073) (lf 116554675683392) (lf 84122774184073) (lf 84122774184073)) (lf 12027736550504451858498) (lf 25502253116) (lf 7379409281792660979736))) (node (node (node (lf 9463472261) (lf 7379481341585722294300) (lf 9463472261) (lf 9463472261)) (node (lf 95119232770189) (lf 129756331606096) (lf 95119232770189) (lf 95119232770189)) (lf 134705007206597) (lf 3318163)) (node (node (lf 702640716170477700) (lf 963857188119035934) (lf 702640716170477700) (lf 702640716170477700)) (lf 93091568025198314593337364) (lf 16443613413) (lf 89620801896478)) (node (node (lf 117108257235077) (lf 94566456492076) (lf 117108257235077) (lf 117108257235077)) (lf 499741) (lf 15906513073) (lf 783720902826508332)) (node (node (lf 103364630315148) (lf 127552476479496) (lf 103364630315148) (lf 103364630315148)) (lf 44535120437257) (lf 3358983) (lf 7379472332187444281368))) (node (node (node (lf 79187223900077411688054791) (lf 85770363207708) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 61026184060971) (lf 1108007568553853078) (lf 3211631)) (node (node (lf 10671497359) (lf 11677728814) (lf 10671497359) (lf 10671497359)) (lf 65424767508519) (lf 15638257863) (lf 95661806960675)) (node (node (lf 47832447000599) (lf 7896161322331974303790) (lf 47832447000599) (lf 47832447000599)) (lf 12819292335) (lf 7852433461) (lf 98965710962740)) (node (node (lf 352291) (lf 1212436) (lf 352291) (lf 352291)) (lf 7315529797) (lf 3473693) (lf 810731502253277208))) (node (node (node (lf 110511187370119) (lf 10604232734) (lf 110511187370119) (lf 110511187370119)) (lf 8781505959783715618958) (lf 6510338135) (lf 3449251)) (node (node (lf 7674638247921714299016) (lf 14362329174) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737953558581) (lf 7449976939) (lf 83572548173848)) (node (node (lf 118208171532435) (lf 98964503003188) (lf 118208171532435) (lf 118208171532435)) (lf 1663171) (lf 16577880247) (lf 5829873772398985314328)) (node (node (lf 30239724199943) (lf 130853695766576) (lf 30239724199943) (lf 30239724199943)) (lf 16040648847) (lf 3162419) (lf 954846690329395224)))) (node (node (node (node (lf 1335431) (lf 10469769244) (lf 1335431) (lf 1335431)) (node (lf 8633859947400709554314) (lf 130853024677926) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 16309215443) (lf 3547567)) (node (node (lf 24740957888517) (lf 819741997895434270) (lf 24740957888517) (lf 24740957888517)) (lf 16308920467) (lf 1990891) (lf 116557896908835)) (node (node (lf 46732801187861) (lf 900814488306450476) (lf 46732801187861) (lf 46732801187861)) (lf 1466539) (lf 16040911023) (lf 954849992085504030)) (node (node (lf 84122707067016) (lf 8456503360) (lf 84122707067016) (lf 84122707067016)) (lf 13490512007) (lf 1720444884026638398) (lf 94568200896536))) (node (node (node (lf 10000375941) (lf 783712105525526556) (lf 10000375941) (lf 10000375941)) (lf 130304812884133) (lf 990909030104334484) (lf 3490145)) (node (node (lf 774704907479523460) (lf 98967589650476) (lf 774704907479523460) (lf 774704907479523460)) (lf 101716973625493) (lf 16443547813) (lf 12080930868)) (node (node (lf 117110136348821) (lf 819750793988456494) (lf 117110136348821) (lf 117110136348821)) (lf 103915929829532) (lf 1071986469257216176) (lf 900814493138354220)) (node (node (lf 990895282651824268) (lf 114358605185036) (lf 990895282651824268) (lf 990895282651824268)) (lf 936859236700815496) (lf 3162383) (lf 6641611576436974796824))) (node (node (node (lf 13355786375) (lf 954848891365916700) (lf 13355786375) (lf 13355786375)) (lf 61026049810471) (lf 680011) (lf 3342703)) (node (node (lf 11745222795) (lf 12080627764) (lf 11745222795) (lf 11745222795)) (lf 93694038668630720082395158) (lf 16577781959) (lf 117653516058659)) (node (node (lf 47832447049751) (lf 819754092523339828) (lf 47832447049751) (lf 47832447049751)) (lf 35738356228145) (lf 134706483601589) (lf 954863186225037366)) (node (node (lf 1400995) (lf 101166076067876) (lf 1400995) (lf 1400995)) (lf 1495254455284219972) (lf 3408159) (lf 7896026202248525037592))) (node (node (node (lf 684626317392527492) (lf 774706001621647390) (lf 684626317392527492) (lf 684626317392527492)) (lf 167129056133164) (lf 6376054815) (lf 3391869)) (node (node (lf 1543675923) (lf 783720897457799212) (lf 1543675923) (lf 1543675923)) (lf 1405154423445291032) (lf 1941613) (lf 774704907478728732)) (node (node (lf 118209782210711) (lf 100064014368822) (lf 118209782210711) (lf 118209782210711)) (lf 5704818693) (lf 135805995245751) (lf 6641530511643681980440)) (node (node (lf 10847144912192639614982) (lf 1507384) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 1071971074081079438) (lf 3326259) (lf 86871887822876)))) (node (node (node (node (lf 1597579) (lf 774704902110019612) (lf 1597579) (lf 1597579)) (node (lf 24741897609229) (lf 130853695766576) (lf 24741897609229) (lf 24741897609229)) (lf 1744981) (lf 3457357)) (node (node (lf 86321394720907) (lf 963857187447767070) (lf 86321394720907) (lf 86321394720907)) (lf 64325255864371) (lf 1876069) (lf 83571339714584)) (node (node (lf 117108257235091) (lf 94566456229932) (lf 117108257235091) (lf 117108257235091)) (lf 4362575917) (lf 1958125) (lf 12080775220)) (node (node (lf 101165338624136) (lf 96766150443016) (lf 101165338624136) (lf 101165338624136)) (lf 8486466154191170060422) (lf 3260675) (lf 10201071640))) (node (node (node (lf 13221666949) (lf 810733703289798684) (lf 13221666949) (lf 13221666949)) (lf 8707709976289488486564) (lf 1761367) (lf 3195235)) (node (node (lf 1215997189164187654) (lf 117659287601196) (lf 1215997189164187654) (lf 1215997189164187654)) (lf 9002857885867424759972) (lf 7986815079) (lf 13423370312)) (node (node (lf 7822230220957885309074) (lf 819750798149206062) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 4362592287) (lf 16577896691) (lf 95667175817262)) (node (node (lf 105014031999119) (lf 114358739402766) (lf 105014031999119) (lf 105014031999119)) (lf 1663051) (lf 3162391) (lf 7822203197156533583896))) (node (node (node (lf 11208417415) (lf 95668115193886) (lf 11208417415) (lf 11208417415)) (lf 97318524510351) (lf 1810635) (lf 3277173)) (node (node (lf 11745353871) (lf 12214845494) (lf 11745353871) (lf 11745353871)) (lf 135801968320663) (lf 1621353597059760200) (lf 10201727000)) (node (node (lf 118207768879251) (lf 900818886352961588) (lf 118207768879251) (lf 118207768879251)) (lf 1441187619047702576) (lf 1103514964915290292) (lf 116557896908864)) (node (node (lf 99517413499013) (lf 114360350015526) (lf 99517413499013) (lf 99517413499013)) (lf 14966988999) (lf 3195173) (lf 954846689523925016))) (node (node (node (lf 900803498022609028) (lf 774706005782396958) (lf 900803498022609028) (lf 900803498022609028)) (lf 11879686289) (lf 1826975) (lf 3506557)) (node (node (lf 14161191059) (lf 783720899605282860) (lf 14161191059) (lf 14161191059)) (lf 12416622745) (lf 7315693613) (lf 85771571167260)) (node (node (lf 7896026202252887867526) (lf 954863185017077814) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 125907571875973) (lf 2023657) (lf 7895909108658213191704)) (node (node (lf 1035927981531652258) (lf 1704016) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 1712209) (lf 3211577) (lf 711654507326717980))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 95667980976156) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3020251147) (lf 1998964) (lf 3020251147) (lf 3020251147)) (lf 14027399313) (lf 3350935)) (node (node (lf 11476770955) (lf 7895990176750040891422) (lf 11476770955) (lf 11476770955)) (lf 7717953587) (lf 843877) (lf 3441023)) (node (node (lf 29139004465171) (lf 810742497369554988) (lf 29139004465171) (lf 29139004465171)) (lf 516139) (lf 1957999) (lf 10604380190)) (node (node (lf 10330428896601853558792) (lf 963880277192015936) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1026937276495052932) (lf 135256306679992) (lf 6420178589958019465240))) (node (node (node (lf 4630585349) (lf 6641611578635998052380) (lf 4630585349) (lf 4630585349)) (node (lf 90673421238059478307651596) (lf 129755526299716) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 1531287650685304852) (lf 3490135)) (node (node (lf 95118293082253) (lf 900806795349000222) (lf 95118293082253) (lf 95118293082253)) (lf 64325255864341) (lf 7852564549) (lf 10940039198)) (node (node (lf 99516339658901) (lf 954857687458938924) (lf 99516339658901) (lf 99516339658901)) (lf 499765) (lf 15906709713) (lf 14362476630)) (node (node (lf 156134677913612) (lf 107761266884616) (lf 156134677913612) (lf 156134677913612)) (lf 44535120453641) (lf 3449251) (lf 6641602569237720039448))) (node (node (node (lf 1543626759) (lf 954848888547180572) (lf 1543626759) (lf 1543626759)) (lf 1433647) (lf 999917328870719638) (lf 3211625)) (node (node (lf 96216999387271) (lf 11677466670) (lf 96216999387271) (lf 96216999387271)) (lf 1499191) (lf 7449927719) (lf 1032259)) (node (node (lf 17044108140551) (lf 95665967857710) (lf 17044108140551) (lf 17044108140551)) (lf 4228243487) (lf 7852679253) (lf 98965710700596)) (node (node (lf 999903581552427150) (lf 101164599672846) (lf 999903581552427150) (lf 999903581552427150)) (lf 5436432453) (lf 3375389) (lf 7379508360984463310872))) (node (node (node (lf 1188989884648439812) (lf 116558836432926) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 8781505959783715651750) (lf 14832803997) (lf 3252619)) (node (node (lf 97316510998665) (lf 14227865684) (lf 97316510998665) (lf 97316510998665)) (lf 9076653869361651826838) (lf 1908967) (lf 83572547911704)) (node (node (lf 118207768879239) (lf 954862083492184116) (lf 118207768879239) (lf 118207768879239)) (lf 680003) (lf 13798732086116386390070) (lf 116557897007188)) (node (node (lf 1026919682161262724) (lf 114361021104176) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 13624729743) (lf 3359023) (lf 7896107267041817853976)))) (node (node (node (node (lf 1335429) (lf 109961632350236) (lf 1335429) (lf 1335429)) (node (lf 15772000427) (lf 96768163708966) (lf 15772000427) (lf 15772000427)) (lf 14430150867) (lf 3473729)) (node (node (lf 909820592747806859) (lf 7896017198347805163550) (lf 909820592747806859) (lf 909820592747806859)) (lf 16308936883) (lf 1876131) (lf 1597584)) (node (node (lf 46732801155093) (lf 7896026213243641315372) (lf 46732801155093) (lf 46732801155093)) (lf 1548459) (lf 1958123) (lf 819742003264143390)) (node (node (lf 101715094462613) (lf 116556688949312) (lf 101715094462613) (lf 101715094462613)) (lf 12027736542807803314182) (lf 208914994790460) (lf 7895918115857467949080))) (node (node (node (lf 10000343173) (lf 7822203199355556839452) (lf 10000343173) (lf 10000343173)) (node (lf 130303739125925) (lf 130855843250256) (lf 130303739125925) (lf 130303739125925)) (lf 121510330671253) (lf 3375457)) (node (node (lf 774698310208405636) (lf 963857190132301854) (lf 774698310208405636) (lf 774698310208405636)) (lf 101716973740197) (lf 15906676933) (lf 11543085091)) (node (node (lf 117110136316053) (lf 6715425586424339398702) (lf 117110136316053) (lf 117110136316053)) (lf 12685058221) (lf 1908945) (lf 810742500590780460)) (node (node (lf 120956816359564) (lf 96766418878476) (lf 120956816359564) (lf 120956816359564)) (lf 57729259970569) (lf 3178761) (lf 7822194189957278826520))) (node (node (node (lf 9597689991) (lf 900805695837372444) (lf 9597689991) (lf 9597689991)) (lf 26941189316623) (lf 9076798001593970114710) (lf 3244399)) (node (node (lf 11745239183) (lf 11677974574) (lf 11745239183) (lf 11745239183)) (lf 65424767508503) (lf 15638257831) (lf 95668451147822)) (node (node (lf 30238650327059) (lf 954858786970566702) (lf 30238650327059) (lf 30238650327059)) (lf 12819292319) (lf 13724904574675183108148) (lf 98965711208500)) (node (node (lf 417827) (lf 1228822) (lf 417827) (lf 417827)) (lf 5436383245) (lf 3490077) (lf 810731504266543128))) (node (node (node (lf 84122371432581) (lf 6420241643651337650206) (lf 84122371432581) (lf 84122371432581)) (lf 8781505959233624260750) (lf 8523620447) (lf 3187075)) (node (node (lf 936845489248256140) (lf 1032288) (lf 936845489248256140) (lf 936845489248256140)) (lf 31339772813337) (lf 7449960523) (lf 83572548419608)) (node (node (lf 118209782145171) (lf 954863182198341686) (lf 118209782145171) (lf 118209782145171)) (lf 1728707) (lf 16577781975) (lf 85772107743256)) (node (node (lf 56628540203047) (lf 134152230699056) (lf 56628540203047) (lf 56628540203047)) (lf 16040845455) (lf 3195187) (lf 954846692342661144)))) (node (node (node (node (lf 1597575) (lf 10470015004) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 107763951239216) (lf 1417261) (lf 1417261)) (lf 14430134419) (lf 3293509)) (node (node (lf 1946263557) (lf 819742002056183838) (lf 1946263557) (lf 1946263557)) (lf 1482805) (lf 1925315) (lf 734173610880778264)) (node (node (lf 83418980840614172431630340) (lf 954857684640202796) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 104466222563498) (lf 1958063) (lf 86871083302942)) (node (node (lf 101165338640532) (lf 954873080621727816) (lf 101165338640532) (lf 101165338640532)) (lf 118210990497927) (lf 3162371) (lf 95667712540696))) (node (node (node (lf 11074117765) (lf 810733699129049116) (lf 11074117765) (lf 11074117765)) (lf 130303739076749) (lf 1098999269653364884) (lf 3514795)) (node (node (lf 1171471) (lf 100067101294636) (lf 1171471) (lf 1171471)) (lf 134702591025317) (lf 15369543845) (lf 12215148598)) (node (node (lf 117110136283269) (lf 7379517380278345973806) (lf 117110136283269) (lf 117110136283269)) (lf 1564735) (lf 7986913395) (lf 954857688666898476)) (node (node (lf 1288081172555022350) (lf 129751768203276) (lf 1288081172555022350) (lf 1288081172555022350)) (lf 1044945627757707400) (lf 3244303) (lf 6715398552731947221016))) (node (node (node (lf 10134610055) (lf 963856090620674076) (lf 10134610055) (lf 10134610055)) (lf 61026049810447) (lf 190221820510282) (lf 3482023)) (node (node (lf 96217938911367) (lf 12214337590) (lf 96217938911367) (lf 96217938911367)) (lf 93696104730989123407855638) (lf 16577781927) (lf 117658683949142)) (node (node (lf 84023517546404981246148614) (lf 7379517383576880857140) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 11806208975238779568176) (lf 16443547861) (lf 100065222590518)) (node (node (lf 1466531) (lf 114360215797796) (lf 1466531) (lf 1466531)) (lf 1495254455284219916) (lf 3440927) (lf 819738701508034584))) (node (node (node (lf 900799099506311300) (lf 7379472335485979164702) (lf 900799099506311300) (lf 900799099506311300)) (lf 97318524526737) (lf 8523603999) (lf 3416479)) (node (node (lf 3422724115) (lf 7379481350381815316524) (lf 3422724115) (lf 3422724115)) (lf 101717107974297) (lf 893035) (lf 783712106733486108)) (node (node (lf 118209782145159) (lf 900819989488533558) (lf 118209782145159) (lf 118209782145159)) (lf 97926681115941660810297348) (lf 1112522164304265398) (lf 6715317487938654404632)) (node (node (lf 100617059360903) (lf 1605700) (lf 100617059360903) (lf 100617059360903)) (lf 1071978771065159822) (lf 3424565) (lf 6346391615862070296604)))) (node (node (node (node (lf 1335443) (lf 7379472334386467536924) (lf 1335443) (lf 1335443)) (node (lf 59926403964941) (lf 130854232637496) (lf 59926403964941) (lf 59926403964941)) (lf 64327135158293) (lf 3391829)) (node (node (lf 95117487743115) (lf 86867861569566) (lf 95117487743115) (lf 95117487743115)) (lf 64324987412517) (lf 7315726437) (lf 89620399243288)) (node (node (lf 99516339626131) (lf 7822320301741961707564) (lf 99516339626131) (lf 99516339626131)) (lf 4362575901) (lf 1958121) (lf 12214992950)) (node (node (lf 1286173) (lf 114358336749576) (lf 1286173) (lf 1286173)) (lf 1646665) (lf 3293443) (lf 117657945423896))) (node (node (node (lf 13221798021) (lf 819740898383806492) (lf 13221798021) (lf 13221798021)) (lf 8707655931444491223180) (lf 12617996332616565440534) (lf 3260771)) (node (node (lf 87420906365067) (lf 11543511084) (lf 87420906365067) (lf 87420906365067)) (lf 9002857885867424759956) (lf 7047274567) (lf 14228414548)) (node (node (lf 7822230218758660702340) (lf 900815587818078254) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 8523358271) (lf 16443662547) (lf 900815592649981998)) (node (node (lf 104464276177038) (lf 1163278) (lf 104464276177038) (lf 104464276177038)) (lf 876619) (lf 3211543) (lf 7895990173451506008088))) (node (node (node (lf 13355901063) (lf 98966650126366) (lf 13355901063) (lf 13355901063)) (lf 97318524477583) (lf 1827027) (lf 3309941)) (node (node (lf 6420178585566483398790) (lf 13422362688) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 7010591510958326464662) (lf 1621353597059760200) (lf 774702708455473176)) (node (node (lf 87421443301511) (lf 963869282075672628) (lf 87421443301511) (lf 87421443301511)) (lf 1441187619047669808) (lf 2023543) (lf 9664462912)) (node (node (lf 125906229502117) (lf 1359910) (lf 125906229502117) (lf 125906229502117)) (lf 14027382927) (lf 3162407) (lf 963853888912883736))) (node (node (node (lf 1138699) (lf 6715398556030482104350) (lf 1138699) (lf 1138699)) (lf 97318457409680) (lf 193520556818512) (lf 3539325)) (node (node (lf 14161207443) (lf 783720901618548780) (lf 14161207443) (lf 14161207443)) (lf 101717040857240) (lf 892973) (lf 900805697045331996)) (node (node (lf 7896026205551422750854) (lf 963870382258569270) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 125908377182341) (lf 2023609) (lf 702645111196188696)) (node (node (lf 1035923583015338118) (lf 127557308317776) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 6510223433) (lf 3359035) (lf 7379409283991684235292))))) (node (node (node (node (node (lf 1106053) (lf 98966515908636) (lf 1106053) (lf 1106053)) (node (lf 7181017131) (lf 2015350) (lf 7181017131) (lf 7181017131)) (lf 1728595) (lf 3375425)) (node (node (lf 13624254603) (lf 783713205037154334) (lf 13624254603) (lf 13624254603)) (lf 92487031301390908245950482) (lf 106994141370981130044981282) (lf 3506559)) (node (node (lf 15944596496389) (lf 819749694476828716) (lf 15944596496389) (lf 15944596496389)) (lf 1414164371881738282) (lf 69826438324271) (lf 774706006990356510)) (node (node (lf 1261038683667218452) (lf 109959619084352) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 1630279) (lf 208914994790460) (lf 6715326495137909162008))) (node (node (node (lf 1409392645) (lf 6715398554930970476572) (lf 1409392645) (lf 1409392645)) (node (lf 90673421238057828838834188) (lf 127556637229126) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 134704470319301) (lf 3359067)) (node (node (lf 95118293049477) (lf 7896161313535881281566) (lf 95118293049477) (lf 95118293049477)) (lf 64324987297813) (lf 15638241477) (lf 783713199668355102)) (node (node (lf 117108525703317) (lf 963864884700430380) (lf 117108525703317) (lf 117108525703317)) (lf 4094009373) (lf 1941713) (lf 1179744)) (node (node (lf 103914386137229) (lf 108860778528776) (lf 103914386137229) (lf 103914386137229)) (lf 57729259986953) (lf 3514795) (lf 6715389545532692463640))) (node (node (node (lf 2617368583) (lf 963856087936139292) (lf 2617368583) (lf 2617368583)) (lf 26941189349415) (lf 1108007568553951382) (lf 3309929)) (node (node (lf 9731956871) (lf 109962840309806) (lf 9731956871) (lf 9731956871)) (lf 31339772796951) (lf 7986798631) (lf 1597566)) (node (node (lf 30238650343447) (lf 7822320302841473335342) (lf 30238650343447) (lf 30238650343447)) (lf 8523341871) (lf 7852679221) (lf 900818891184865332)) (node (node (lf 303139) (lf 114358739402766) (lf 303139) (lf 303139)) (lf 5033730061) (lf 3391773) (lf 7822230218754297856024))) (node (node (node (lf 84122371432583) (lf 117658348077086) (lf 84122371432583) (lf 84122371432583)) (lf 8781442908838841073806) (lf 14832795804) (lf 3277175)) (node (node (lf 792713258540826760) (lf 14228111444) (lf 792713258540826760) (lf 792713258540826760)) (lf 9076653868811560468630) (lf 1908965) (lf 900803498022076440)) (node (node (lf 118209782161559) (lf 963869282746941492) (lf 118209782161559) (lf 118209782161559)) (lf 1614019) (lf 13798700558169410289718) (lf 116557897252948)) (node (node (lf 8412526040113556504708) (lf 1441840) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 16040681615) (lf 3178801) (lf 900803496814116888)))) (node (node (node (node (lf 1138823) (lf 116558702215196) (lf 1138823) (lf 1138823)) (node (lf 11745452171) (lf 101166210285606) (lf 11745452171) (lf 11745452171)) (lf 16309199059) (lf 3506497)) (node (node (lf 1155085) (lf 810734800788160542) (lf 1155085) (lf 1155085)) (lf 12282388627) (lf 1990887) (lf 95667175669795)) (node (node (lf 29139004465157) (lf 819749696624312364) (lf 29139004465157) (lf 29139004465157)) (lf 1564851) (lf 16040943791) (lf 86871082795038)) (node (node (lf 101715094462601) (lf 117654187327552) (lf 101715094462601) (lf 101715094462601)) (lf 14430052551) (lf 1720444884563640382) (lf 711652310450946072))) (node (node (node (lf 11074084997) (lf 7895990175650529263644) (lf 11074084997) (lf 11074084997)) (lf 130303739125901) (lf 134704470204565) (lf 3408225)) (node (node (lf 774704907479523466) (lf 86869875097630) (lf 774704907479523466) (lf 774704907479523466)) (lf 101716973740181) (lf 15906676901) (lf 11544059948)) (node (node (lf 99516339626117) (lf 810743594733699118) (lf 99516339626117) (lf 99516339626117)) (lf 12685058205) (lf 1908913) (lf 819749699845537836)) (node (node (lf 120958896808084) (lf 1146892) (lf 120958896808084) (lf 120958896808084)) (lf 57729796874249) (lf 3293449) (lf 7895981166252251250712))) (node (node (node (lf 10134560903) (lf 7896161312436369653788) (lf 10134560903) (lf 10134560903)) (lf 61026184060967) (lf 778323) (lf 3260783)) (node (node (lf 96217938911371) (lf 117659824472116) (lf 96217938911371) (lf 96217938911371)) (lf 65424633258023) (lf 16577847527) (lf 954862082686615587)) (node (node (lf 47830836371475) (lf 963865986225324078) (lf 47830836371475) (lf 47830836371475)) (lf 12819226783) (lf 16443662549) (lf 100065222328374)) (node (node (lf 1351843) (lf 91270471270436) (lf 1351843) (lf 1351843)) (lf 7315529741) (lf 3522845) (lf 819738699360550936))) (node (node (node (lf 110511187370117) (lf 6641602572536254922782) (lf 110511187370117) (lf 110511187370117)) (lf 1450033) (lf 6510338079) (lf 3219847)) (node (node (lf 936845489248256136) (lf 6641611587432091074604) (lf 936845489248256136) (lf 936845489248256136)) (lf 35737953558553) (lf 16040943787) (lf 711654512695427100)) (node (node (lf 100615985488007) (lf 963870381587300406) (lf 100615985488007) (lf 100615985488007)) (lf 5704851525) (lf 16577781943) (lf 6346382606463792283672)) (node (node (lf 56628003266567) (lf 135251742343216) (lf 56628003266567) (lf 56628003266567)) (lf 1071978771065159878) (lf 3277107) (lf 963853891597418520)))) (node (node (node (node (lf 1204363) (lf 6420241642551826022428) (lf 1204363) (lf 1204363)) (node (lf 26941055131661) (lf 114361021104176) (lf 26941055131661) (lf 26941055131661)) (lf 16309182611) (lf 3162439)) (node (node (lf 3020005381) (lf 900806791725056030) (lf 3020005381) (lf 3020005381)) (lf 31339638579237) (lf 1925283) (lf 783709901133471768)) (node (node (lf 86321931657363) (lf 963864884029161516) (lf 86321931657363) (lf 86321931657363)) (lf 1548349) (lf 16040943791) (lf 11543904300)) (node (node (lf 828746454143238280) (lf 963880279876485192) (lf 828746454143238280) (lf 828746454143238280)) (lf 15503909063) (lf 3187075) (lf 98966247473176))) (node (node (node (lf 13221601413) (lf 7896017197248293535772) (lf 13221601413) (lf 13221601413)) (lf 130304812884109) (lf 1098995421161226388) (lf 3539297)) (node (node (lf 25840603750411) (lf 11543248940) (lf 25840603750411) (lf 25840603750411)) (lf 134702322458773) (lf 9003074085041038983332) (lf 1335360)) (node (node (lf 6641530511650192507012) (lf 7822239238048180518958) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4362592311) (lf 7852679219) (lf 94567664697388)) (node (node (lf 1288081174635470870) (lf 91268994875406) (lf 1288081174635470870) (lf 1288081174635470870)) (lf 1044949476249747592) (lf 3326223) (lf 783709902341521432))) (node (node (node (lf 11208351879) (lf 85770363469852) (lf 11208351879) (lf 11208351879)) (lf 61026049777679) (lf 1827037) (lf 3178869)) (node (node (lf 10671480967) (lf 117659958689846) (lf 10671480967) (lf 10671480967)) (lf 101717107859607) (lf 15503777959) (lf 702645114417414168)) (node (node (lf 87421443301523) (lf 819754094670823476) (lf 87421443301523) (lf 87421443301523)) (lf 11806208975238779568176) (lf 16443547829) (lf 100065222836278)) (node (node (lf 1351717) (lf 1343524) (lf 1351717) (lf 1351717)) (lf 14027415751) (lf 3490079) (lf 819738703521300504))) (node (node (node (lf 900803497552822404) (lf 7822194193255813709854) (lf 900803497552822404) (lf 900803497552822404)) (lf 11879702701) (lf 1827031) (lf 3441021)) (node (node (lf 3422740499) (lf 7822203208151649861676) (lf 3422740499) (lf 3422740499)) (lf 12416639157) (lf 7315742765) (lf 810733704497758236)) (node (node (lf 6715326495144419672198) (lf 7896161326730020814902) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 125908377215173) (lf 2023669) (lf 702645109048705048)) (node (node (lf 127005875364007) (lf 114362497499206) (lf 127005875364007) (lf 127005875364007)) (lf 1071978771065127054) (lf 3359031) (lf 6420178592157042720796)))) (node (node (node (node (lf 7158066364012550996100) (lf 7895981168451274506268) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926672416781) (lf 108864805060676) (lf 59926672416781) (lf 59926672416781)) (lf 64327135043605) (lf 3424597)) (node (node (lf 95118293049483) (lf 86869874835486) (lf 95118293049483) (lf 95118293049483)) (lf 64324987412501) (lf 7852597349) (lf 10469269532)) (node (node (lf 117108525670547) (lf 7896107278036934131756) (lf 117108525670547) (lf 117108525670547)) (lf 532541) (lf 1958097) (lf 1179712)) (node (node (lf 1279055281468375052) (lf 1114120) (lf 1279055281468375052) (lf 1279055281468375052)) (lf 44535120453701) (lf 3318163) (lf 10201333784))) (node (node (node (lf 1006706695) (lf 7822239228152575868956) (lf 1006706695) (lf 1006706695)) (lf 8707709976289488486540) (lf 12618104422856248672278) (lf 3309923)) (node (node (lf 96216999387275) (lf 11543756844) (lf 96216999387275) (lf 96216999387275)) (lf 9002839869819446395028) (lf 7047274535) (lf 14362632278)) (node (node (lf 7822230220957885309060) (lf 954858784151830574) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 4228309039) (lf 16577880243) (lf 954858788178526254)) (node (node (lf 122056462221454) (lf 130851414065166) (lf 122056462221454) (lf 122056462221454)) (lf 614411) (lf 3326231) (lf 783709906502271000))) (node (node (node (lf 13356032135) (lf 100066161770526) (lf 13356032135) (lf 13356032135)) (lf 105015240155279) (lf 1827019) (lf 3162487)) (node (node (lf 79724190736521) (lf 14362001472) (lf 79724190736521) (lf 79724190736521)) (lf 9076653869361651925158) (lf 1621353597059760200) (lf 783709907710230552)) (node (node (lf 100615985504407) (lf 98962489475124) (lf 100615985504407) (lf 100615985504407)) (lf 565315) (lf 69826975260759) (lf 9664708672)) (node (node (lf 810742502000967812) (lf 101166881374256) (lf 810742502000967812) (lf 810742502000967812)) (lf 14966988943) (lf 3227943) (lf 83569326686232))) (node (node (node (lf 1006739467) (lf 783713200876404766) (lf 1006739467) (lf 1006739467)) (lf 1466419) (lf 23623114846) (lf 3359103)) (node (node (lf 945853788350218387) (lf 810742495222071340) (lf 945853788350218387) (lf 945853788350218387)) (lf 516157) (lf 15906726061) (lf 954848892573876252)) (node (node (lf 1253401) (lf 963870384271835190) (lf 1253401) (lf 1253401)) (lf 1026937276696404162) (lf 2007273) (lf 702645113209454616)) (node (node (lf 1035927981061849222) (lf 1900648) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1712329) (lf 3391803) (lf 711654509474201628))))))
set_option maxRecDepth 524288 in
private def p21743 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18142db459d8c56167230dc6550c3517d633585f48be319d42f845ef8cea17ba22ac68108a9012e340804a8bef1a042fb459b8ca2166a300c6510ccd17b633785ec8bd719b42f545958cda1652243c641090d17fe31f84868be718f424344558c4e11522f8c62908a90c1e30083068bdf17fc18342878be20a1a2f6c5ed050d17ae2f582868b5717cc143459b8bde0a1a025c5ab009500162cd80048b33166400245958b2a00122cec59d000916862d08004840307441004abf83a22afa553c04915812a7e1b38aa68cbb0d9c32e462586ce1892215c367153d106602d842a8427074c10941fb83a207ea0f2c1cf03c907860e781e083c7073c0f1438186ce0e021cdc36907350db61b6841883bf073c0ef4a77865616221c1c36707050dfe1b3837e85b7016c16d464b89a6192a2edc05f14ed12461b385da87170c4c18882de83fb007c24881fc86c30d8430b838a9553055c00f4243831e2aa211ec23d061a090a584c45b07e92c1e28a8532960b00c41d84ac588ae116c1f84a578696295a55ec03100ed17362e683070c6a18022f0c6050bc12a1e06e827d15be022429482408c3b07241278abc8b7f159c56285be85b7074416d8a86889b1184226442d8cea1872214ca5d06a903f629e846301fa10621bac42d08510d7e1af837495b3016c0e882db15b11926069801e8897072422545b1810e118a26ec5b10c921372581c3e908c5192e1b4805d08820e6a31dc4eb0a16121c325866f0c75000600080ba960300ec1c14a8f80822a3a327c6670ca2193a552c33d0cd311b455243f78ae2197a001c4c109d6159c33086690cde181431d85bf090e000c0aa43f387e6117c1fb4665894a107c2a645b38cda16ca326c6650c9917762ee82728bfb1a042fe830695ff0494058465f83a2197a547c4c7151e14d42b38ac50bc12bf62b882e28873062c03b4437886e116421c4afb8ae2112257cc46503592bde230845f08852ae618982628bbb2ae42ee45bb8cda16ea57ac46108852bce1b3803707052a3e0e48a8e95e300cc0554ac58c0a19a230ac66f0c76121a0ffc1d103fd167e2cf8614951f131c562418d831a2a3a577c0cd01dd2aee2e385d28c87084418a44df893a137a30bc4df0c2e190a225c24f03e11126224845d089516be20684468a7714ec258849885cb18ac2d742e385c60c3c17241f383920b2c0f98abb09c1177e2ef85b58cca16d2576c00b000e05da161c00702f10afe161830b057d2bae23683490b222ba651e81b694eb11dc1c784428cbf017c53a456582c211e422344db824e119421a44bb8976127c29a84db0c8619b432f856495cf073c01a81de95cb0cec237813e939b272c4f9818113992b8e33c85e38caa178a570c3f707de022c06e44298852118a054c08301510e16068801e84030d341a7820083cf0d9c25a81e702660e1256ac0f902f102ce0598ad48c9318143244adf8106037256ec47708c52b6e04180ac959b047c5664ad989aa080256bc45708b60fba56ac47b0381180e18386130c052b4e16a8ad18d0a17e633585f8959f0d9c258838508ca10bc0d74acd88ca06ba565c23b0486082c0554a79869e29e2564c0830155103e20785408cb319bc32c4ac783a6082c00f4ac5859607ca561c01309312b06264838d86c20e3232dc6510cb5292601d81388b5b29242d64abf89a201440fe4abd89ba07c455dca490c852ae633685e6956f108433b861f8cd6187a339c33906ad168e33985a3156b18bc23f4ab3863a0d6230bc66d0c2d14f629e84629563082404480dc816703e409c40af815e00240594a4b869a292a09fc13f08fd2abe1a08147036d2a4619c8a90955b0ca427e858a9557120409fc35b027718cc31a860e80f704ec005813e80f301ec00380789553013c03c4aa780760e02552c4811547164c550c67f0c59170e33585c2953f129c1bf4a9d83a207f2215c1d108552a6e0e884d703f910ae16b81fe884f109c21584629533074426681fc952f0a4418a4a958ab21612549c28905bd2a4618f835a951f03e40bd41f983a207e2546c36707092a2e1b381cf007a007a32ec4ad06fd189625683848b3f167c32e45db896a00f41c145d98cde176a2e8c6250ba116a62ec84810b5218da53fca7f0ba12a262828268950f13540ff4a8583a20802541c0f902ed2a0606d826894ff1a043164a7d8262047c00f4a7b823604ac00f4a3588ca28d24fbc3e107d627da4f1c9e513720f744f14a7988f6036c0e14a7783a2135c10045b98ca216e253ac4d703fd1886340862094e7171c3174a71948618ba312c6810ce1188e31a86248b4b16943114a6f8bea19ac33b4a6d84120992535c5a70cf529a604784f314c1299e33f867094cb0c4c1364a6383a6075418a4a61841208fa52fca5306b1297630485c78cea171a52dc36b06da118a21fc409087d296608085430869295e1448a5584120cb418a4a5394861822528c32f024a06ba527c1b1035a0cbc09e4a4d825a066a525c15f0381292633685dc8c731a241ab86118b5218422cbc5970c72121a2f2c6810bc9291e07c801e948b103421a4a438cea19ca520c607147f1a042e84a3d8d0e175e31a85d68cff1a0433f4a3b811e08fa51cc32d047528de33f86810c0d169e2d385cc946b049c0d74a33863a068a518c46f067606da1aec2ef066e0d72517c3c107dd) (q (ReplayFast.packedGroup 6 0x15645e04c0789620dfa5f6c46517d90e36235843e8087010c1c64b8f882a2e3a5c2c40d17092cbe23a8b2e96830cbc5a04a6f864629ba2f5c1cd0bd50a1e0e682868b5707342d5459b839a166a2f6c1cd0bd92fe61938bb4964b11d45fc435f86862c92014c02906bd1636194858c963f0cc458f4b2788ca2c9a5f8c47b17e1084e25882128bb300f42ec462780be189a602c349147e19fc23a8bf9036e15740a08446885310a45da4c0386b229745da4c01835e06c40418a7c97ff08d425781e517fb04c40d94bc1851204cc5e04bfb88ea19c433e8a3f0cfe18440dc8b7b04a22a425fcc3490b212ce619585c71486068c59c8a7697ef042c5fac32b03452c962388b2497e711d451f867f036e0b342c84bf1869e036c0e24bef88da11fa5f6c1330ab210d25f5c0a516e52fa6316847e97cf051c5184be588d611fa32ac1730ca90b3e33f858f059e17f208ac07f004e04525f1c473029206da5f0c0cb01d12f7e23d80cb03852f7623f8aa1954216425edc13b09012f660af834d05b92cce132826901062cca5ebc32d16560aea5eac32b03492f4e2a8849897a30474563420184020702109c03b04252b0e02780f9031605ea00ac015158529c653886e102161bda538c113021a1b5a332ca710b1508d601a8234800300040aa459f8b3e199211ac4af046a078a1c6c3a30719177e12b84c50bbd2f3e23a81b8979b0cac2c54bcb94820d625e4c05f15351836304835489430ebc25084b88bbb178c30645b9849a1c62225c24f0bba112a08ac5b902292f1e1b483ee97870be40b38bc2892f125c2814bc589d218725e1c57105c12f0617b82bc977f100407843b586ce0da41da44dd808612741d384bd09b92ef62a882bc977711bc5cf41fd83a207f25dcc36907f12ede19d8358976b02640d24bb394be162a5d8c4790ae205cc223408b88ca022c2314baf82d605c400f45f188da17c2107c20f04d12eb61a6847902e607025d5c46b08da26425d4c34d02be06f25d3c47902c206fa5d2c47902c207025d1c34d02de06f25d0c46108be111a5cfc1b9173b29fc23f4b9b8cfe28fc1a48b7b0372141405a83f8889b11dc22683f89733103423b838f14ea11145cbc55d172b05045754b9388da11bc44f4b91818e0e641f94b87811e02d4076442588121092229c45708b62da21e2c31b04e22e1a135c453078a108a133c26b0622099a5c7c47702b6111a5c6c12715f12dce1978b729717033428a827904d12e265988aac970f080c1124b85824e10ca5c1c38b04c907ee26a81fa9703105407f4b7f80ae07e25bec65f07e52d9e325862705bd19de5b3867696f70d2423a859296f30a5c2fe4b77823204a400f4b75878602325b9c12503552ce60808b3896e30c9c0cf854b0b9e19f42c64a89816a2a22180c30105a5163627e858c96df100c0774b6d8c122dae5218aac96d3100c28a80cd07e92d9e30f842496b70f0c5ad4b658b3a17fa5b1c50109fe12625b0c54314ed2d7e19e8590968f0c942a5858881c70cc405281ab022e048c58f845b00ce007c5638b4701c602325aec0a3013a007a5adc0c101192d6614482bc96af294c2c44b558aba05041714b5386ae2b46529858a85ab0b54568859085570c94155858896a312c41c14b4f89a207ea5a6c67f0b252d2e28a82649693104407f4b47814a06ac11f823902462d1625781e496870cac279858a9683049415e4b3f881a111259ec40301e12cee1cb84989673150c15e4b37814a06aa59ac12d05792cce02b801e966319ec571c60508f9088e5718222965f0d242c88a3d947a06e2537c10903450aae53782aa965b0b04595c31304752ca6188823a964f04cc0d74b258ac61642591c29d044d067e19080990226067a2e0c0c904d106162e08184964300bc03b46238c461a1a58fc0a5036117062e385c08c7f00ec31f4b1d8072077a58dc141148f157417044a7894e184a20fc055148d0d7e20f835e963300d40f145878bfa19c42c341e18966078258bc4b5007a2a3258ac60906b10196010803f00c912e601084b909bb13740324b0387ca2c0a225c4c508952c4e33e858c8b5b0a2417041f1898a010412b80650b5a07c2266c05b0999191625981e4838f071c3224b1185120d2c1704b0f88ae111a586c32d14c12c2e0ad80fe95bb103456e4b01831601ca560c02f0479133626684a903fe2a740f28a5703c52a9e25a81e48bc30c4411f45d9896a078a0e3c5d9038d1326174819480931324024824f0bc12a3e1a682e08a7f105c29f80fe8d0311fc2f8862e8ceb1a0c2c9466f84221262326c45d08c20fd2277c64d085f09442854213885e2a32042c4ef010a084a336c5c7146519ae18681b0894b048407f435f894a0d7a333c30905cd138627080ba8cab0d340de45b5810e02aa2ccc28b01fd138e253838289c316d42cc448589c61214270465188f606fa320c3c307e917862f08aa68c7f12b41c1463d81f205e231ac45d08c20fc2319c34b05bd18ae1e1801e8c33026c00f45df8176177c0f845e18c3217840f8462989a22a722dcc5b9000905e60bc817b069a11ec0e1462789ae0e6a30ec4cb073503f652d80fc8c270d9c58041f3897e07ca0f3c1cf03cd14ee25f861c85970b2c54741d986ce14ea0e3c1c703b107c60e481f08b9f184c2e746058c6a18ca2d5c6050b55168630285a08b6f) (ReplayFast.packedGroup 6 0xe14676801e884b04342124d6584060c842f7435585d60d524e9cad30ba50a9e4e98019854e068a009c019002603726b1c4f3047934661a48d189ac30a4416f4b0988ae2c22647c33d191d105e20b85409abf35542c94d5d85260c526adca3f0cfe2a22155c54b021a0aaa69bc1a314ee040469b4851821a21426accd3314d62d1a6aac32b1aa9355e1788cef14dd355634186891aa72b4c6124d51805602aa6a7c14b0b41353619b833d130134de2a18a44830f061c2e44ad3865634da2d0c3430ac62b4c1af410f861a2a02082c105021e16826a5c2391a9312bc69e4d4785b2098a6a2c23b006a350e25481e49a830a4469fc54f081d34f601781e49a7728fc33f8b1b06262a220c2c109030931ee2b8816718f52d9e0b78b669a73059c23b85ae9a6f171c52181a31a6b0a9453b42a7854e29da699c3230226068a698c6091a5f0cdc1ac4a698656171c5218a6895130d245444c1b8682306a534cbd514d2162a553c5c7034517d601e8aa6855317242fa82a880e7002c00880729a5b155424c4b1386562c4c5ea4d2b847e08ec01a86449a53006400680aa9a4f00d401982b89a4b0e5c26c4d23857a00e415d4d21801e001c0564d1f88ea0d240db4bf386922fca5e7c349179d3476687802f0571346e0928b1916e534661ac8a41195d328e65188e09a2f0e3c654c4771951345628280b504cd2df65be8266991f323c2c94d1383a607441324d1187822b7251ecb7b069211d451e4d0f857212cc0f14c158512155c2a88c149a1b34240544d0b82de05a400f41ff83fe016c13142d1868611d459282d1036d34260198035057d07fe0ff8268986f116c1e18c36878b0f146834c9b882a118a52dc47b14b6326a683c31b06b5061e2e181869a0b073c0ea82ba96770fd41f983c1167532ce1a68cb29a070db45814b1989662c6415c4b1b88ea0d2451f867f163512ce15c84b3057934061e183f8993b11ec64e4c21865e04bc15f8035035505ee02e817a96cb0a2461041ed867a0d6a0f5c1ed03d62d9267fc121057933f65298a7699f7155c2a88c0e99f32f241f94cf788f6292a589c5cf162533d61ff8c928a5714ac5174cf3858e17f2678c141030d33be52e835895bf2b7c0038ac899db05743284ceb863a33a608581a299cf0134028826283ff14640ff826299cb2a3458b8037047132d619681db196932ee19681db1975338e22f8ce1813e023266fc39107e5337620985690aa2167a66dcb6319b313c424c4ae9869211d45748b7a98ff0cac63f42dd85120b7266bca3f195d33560e080550385334e196812f014e06aa668c6710cfe0d7a4dcc9d91372333e12b89ea999b2ac456f823e99970e3c23b83ee9993171c5ea4c7d862608e22eec4770bb9135626a8c7c998f1a0c1af4cc586da118a239c47306920d7c0a98ae8830b0cac0c281a29983057c6608bd8998704040cb462b88f60e140e283f502ba18aa648c47b038232440e14cc185c2135454e8057037932fe19681db025e0ae265ec04f02f532ee015823889a309a413184d100a207fa65cc277196f08245404a55869e29525ffc50117fd2a061a78a80996b029c11c4cb38ae205cc1704c2988ca30a2658cb4f194d32be23a8aae995b0f3c2c54cab881a2fb2654c635088907ee0fd85db03f2016c2244ca78bb62dfc1f94ca5866e0bbc1ac4ca38f3e0bbc46c4ca186260b0264fc31f0b112a0628a8a80993b0c3c1458c9b870a070a64cc1410a25325e23b8626992b156409682be899f133c2ba4bd398d22f4c15f4c9389d20eda648c157070930fe10884f08bbb30fc22243c58bba0f12647cc250d1132361c783f2991705941ca844896372c9458d81b6991304b41458c64990f18241ad4c8583aa3102641c1f714d931c619e8c7095132dec5448bce97e305845f84c8194d62f5263fca430b8e2f542c5808f09e62c3263ec05715392d5e5ab835a98f70b8c5e48afa98f3083418a4c77865a07742ab82ba98eb14141fa4c738a0a14ca638c6710cfa31be5f98c2498db13a42c24aa982ba2aa2635cc51034531a60ee8c678aae0afa632c15716910e1606b838498c7103426d4c619486162a324c0d90c91317e1458a5498b30cac62c81a2988f03546234c5d83b604a415f4c5b83ae0ae262cca6b14ed315e120852904713156233846298a70474097801e98a329741ad4c4f8bb210da626c05b1539312e189830d0cdd3126189830d0575311e067801e988b046400f4bb986d62ee22cfc28d0a8100a62cf802898870aec15e803903c513c61e084f098830a2c00f4c3f88c20fba61ec265187209a261dc037077130de0d78c37036119be531866f062930e602b81fe986f00cc0564c35851a0c52619c36706d20ec2609cc1305812f1e1b58bc698632f2c557435594820d52617c037151930b600b817a98570ab418a4c29826606ca600c4651801309e19b8a5e984b18441ac4c238202150c21b4c21869a0c5260fc5e3078930760a08194964f0cbc5934c1b82a611cc0db4c19825a10da60bc05d003d305624c8c1103ee0b7a609c313048130462b5856f0931303e286851109312a3e1448a8e981b0cbc0d74c0b88ee0fd25ffc32d04ee0774104823a8a270e3c224450f8a1e144c24c40e397d6038a25cc3af0971177e2328bfe89bf011c2ef44bf897e137a604c31f1765079e01d81e69783))) (q (ReplayFast.packedGroup 6 0x27b60e9823a93b3008402180370155269e1d089a6874f0e9c1d68a1e9337310c382461d824a066a0f6c31f03d9071e4fd899f13fe0ebc0e342b1852a27ec4cf89ff075e0ac40e342cb8af615fc30e8c41179210ec4f789ed13be266c16589d8988711bc6c984810c5a18bc5cd8a4318272ab448d4bdd87fa1d8a388c3fd0e2227143ac4bb584fa310425889e4961702d454585311b16036c567cc4113cd2a2e0548a62950f02bc25c4a63896227ea509cad7036526be27284e70afe148c62181d50626336229dc0b308da11fc316862f147e171c29d46bf882a2c2a2d4cbf90b9e19f4556453b8b522eec5e782ff0e6e2ed438144b187fa1c8224fcaad0e0d0dfe248837f153e12c415f43a588da2f6a1b6c36d070101064fd89e7133e280c4ee8a0513fe01041d7849f0a7501264fd899f13f20e94024449d83da28dc5af402393fe267c50089d7090a127401144bf867a2d5a100c0af135d071e4ff899f140227744eb849d097e008e01181c680af0fa41b4805701b60e1410081690bb5189639b874104e21d7a054c0a919e90abe236825b867a0c7c09f403d807a304a0ddc8cd1b1e21aa059c715138a1d7a054c2af015209dc5e4862504b614bc1c8805907d20f941b483ff07721afc0598b171b3d02ce19680d1190a31dc50982bb0572154405981bb033102ce05981390622007466d4a138a5e14a411884b88d7f09dc19682fb05ee15f42c086bf0026367c558835103ba366a35fc32d01a2321411482c1027203ec62a4229839e07741148a8b082e336a054c625055e09f412d852904ba02a429783ff0971189612d82af0a5e0e3c1f483e507fe18941968cc507711896157827d0a52097429783ff077200dc25c425f88da2f7212dc2af0a5e0e3c02c836907fe189412d83b9065e284c06d80d304be09dc12e8c851b5a343c2bb8c5305be1b0c35f86a508e61ad2509c32f159e298a12dc3ff0a5e0da402c86250b020ee453180d304be096c5094a63865e2c5c5468a87091a03446298c9d058118961dc836d865e04bc01b81aa83772aa40dd8a62855f18941f483e507fe13a429982af071e0ffc00584e9077212b42338cc5065a0db42314cc58016119c662803d007636c42c082c09b63002c01d803d08ce0ae4662c28d198936b61978c85057a0aec0e78c528c4b36b41ff84e9055f18942994089865e01641b481ab055e0c54531808918a536be5588d9a9b5b04bc19783ff09d214cc1dc8493035536ae38c871f0e520d1c6044da9863e2eda56ccad9088516a63838bf90ddd06d623785a90369369e138873c9b33349c058461790e62fe43fd44a5851612921e2c3c50606185c4e28d8d868a231230bca1d10b221846c6885a878b2eec30b885910c20f1442d4497891a125a585c28b16152b2e4fd8a01079627d24f5c23d04762b2c1898d26935b12444d642b585660ad24f1c4830c5a28fc05a89e30e0927a61d3872093c711bc0dc833b068a1cea4f0c5d9135b10cc15b84308aa72f1c1dc839106ea336c2a982bc81bb002400380dc8943310405789e3133627a44ec89eb135a010425083cd13a217644f043ab93ce267c4fa89dd13f6280c6cc83ab049e22026d2c15b0329368e18783091a3931164838bf9107930be0198c44965b0cb45964af595ea0fba25ec9ff097a27e2249c4ad185d0db6281849306d936860168c4500ed01264f38a0313ba01244fc4a1d941e218230bcbbb1439130e196823d0476082456f404393f2267c5008a0313fe27d426183a70086127430b4a7f80a600bc03a41f394fe06da023c9bd13ba011c0f94c2b88de2e740db42b1856230aa6cfca87065a09f2014c9cb140a00a44fa4d9d825204641c24c13865a00dc01d8c12897326bc4ff89fb14062774500899f093a010425c4d959b2a1c3a00dc4991a26006a6c5cd8b0e3d3286565823d047600cc6504d8787fa2e22620cd870e3d0ad624882b5086d07ce4fd89f513ba27cc4ff8a07075207ca509c32f14c6310418a424d84a209345094055863e0d62026c055009a065a5abc31f16ad366e61a8cda9b332eec4e28345068224ca50eca1d10c1365e27e82ef1811365638382710e11189631283b89b2711bc19d84dd890229fc0dc402193f2267c4d78a0113fe008426e4d8d86720c6c1018d8d1a0d36465e581b89b1f0d145dd4d8d8bfa181a6c5c9c50e092e7e20180a501e128764e28a0f90b609c442c49c588de0cec5cf49a388c20fe2225c9c5143a268c507803f807e112a6c4c2ef0e39361e6c387189a0311046808bae985b003c6164d8784e21c5a544c67f147e082413a834b151136162328b1e9b07032c5d34d8181962ea2696c54f1a5935fe5fc8a5d1a0d35f61a68bde915f0cf419d88ae9af729ec0cd451983ee14641334d638656171c5218bd50b16023c6b14d65850235926bcc16303ea0b8a6bbc12703652e162328b849aeb11940d8401b8026006c24c4d7391b2234417588e09ae3029c69dc1230355006e00a801b01b90f861f583e107612ff622c8a748c7318e41af4b35863e0bac5a38a5394a619ca428c5591669163e2328331014e2ff22c3c10910a10a5e1a58d3a84370c8410d82a3052e161a263c4771809131626284c70b1d01861cc80609adf0c7c2c54d6d8ad2104c2214d6b8ad215b45b14d6988ca2b72169c24705a5359e12585fc99db) (q (ReplayFast.packedGroup 6 0x2c2419781b1181a00cc1f98cdf09d20ee41c781e7151a084c244858505760a242ba4135961206c41f98c371a4204ce605839a8243006c17482f705f61c7c394871d0e0a1b6c18f8d1880530a540e389fb13fe267c5028a07056617641d78535005103f616d844280770cb402b8bd7057a0774346401b8076148413e851b0a3e1474009801b01fa15640908a9517ae04d45628635135904862ac85210a360fa415a818c81fb09f401d801b0a3a03f4090837f0745048601d851d0a4203f4009827d00360cb428d805708f60da467d89c281fb004c13e803b00361484196851b00ae1434288851f0a3a11ec2c0857d01fa18d41f889a90b3e0dac26c849881fb0da4009803b05f615f417b858104fa006c290832d0a36015c28e847b13521364607828d19ba105c0bd81be80371484196851b00ae147c28e847b19ea0ee41c983b507c633ec07e8bd703ba303c14682bd06ea006a07ec521065a146c02b8cfb0afa006c1bb840f181d006e01e832d162e006c11d8bd11659036e12887188077004c13e803b01b614a4297853104ee0fcc090855302660dfc07e413387e6154c0908581135203f625884c281b7004c13e803b08f62ee4196817913c603f40908559152a149c5eb805701b6076c096813303861944188834d1a0208fc616822881fb05e413e801308f6278c01d837f0746004c13e803b02f232dc2a9847b17720cb44f1837f1446149c02b84d913d626ac1eb83fb042a1354394844b08da11f4316867f133615742c289e90c3a192c23382b701fa065a4f5ccdd072e0ab226cc55709b127a62a989ab0e21278e5dc832d0a5a1394273857b0afe148c1fa805708c21b1e2cf82ac82f3004c13e803b0b0205e409082b50a4e006c0c6c133165905e62be82f70b0209f465b8013007611ec0bc83fb0a4e26a436383f908c2110c0c649a9807a0e02363c01304fa32dc19681790a4e015c1fd858305ee160423d8bb9031a33741cb82ad09b3077425b42ad8932083466d418d890618b433f872908da266c26c871c82f3160c13e8013007614cc32e8a22807711ec5dc832d07fe337c2748cf507ea0ee41c7839308c20f041e18179162e00ec29486c70b020bdc01e8c85058206340df403b8a6626a401d41798ab205e44ec403b8a020cb42498b17151a0ab401d8bd29353140419685810afa167c5b181cf03aa074c15682c119ca04cc694464b865a27aa1d1c7210746192a261ca2d1452271c4d48a11098628824d5c289069a2d9c16e49a788da2aaa4d2c31d1555192e4d289a7135504d623d864a824311ec5dc855907ea0fcc230845b0786276421881350242184c328848d182d2766230845b086905e6096812102f219424e1c5850c97192c0df46c7962e1b1c2a885570932003454646c788f61b1a4d0cae30d0d2676550848093372d7c2c888d5067e2312463c3c307e11c4636d8d890e3d1b1e0e186b9861e0c2415d468d851a303a2a9c5db0caa189a29dc35b1a0e0c74401427d94f209f453c8ace89b3158c39244d584ce286c4d08a151432270c50684c3875a095c46344a1955a1cda207c28d081d0fa615a801a8027004c28e83eb0a3e0edc25889f713fa27a44ce40a98d722a943634057839e27b200dc32d1941004e00d80130a5a0fec0548057016a2a54382855d165e364c47140db97ae124421b401b8152004c2ac8b2700363424564401b8152004c06d84a100ae2c9c261852304ee13fc5ff8209065a02d41568711065a0edc00d83e507d20c3c2a944c384ee27ba250c0a90026128429185290ab22a5426a8040894302a40098057094214bc06e8b2715922a5426a84b88943015c05a853309d21c4206dc0a909b2015e00980a90ab2015c346832d01b60aec15f81d5026a327206dc32d01ae03440e781db070a321467f40578152004c02b85270a5a0f742ac8b271a1a008202bc0db176a02a459380db09d20edc1dc839106f209f402b43df867a35fa02bc38701b602d4299849700ae12821ecc32f18510ab60e781d318ad08a605581db1656349a00dc3b7076a01641c88ab1186a006a009c0a904522c9c05a801307f60ffc29883df0a4e0f741ec82b50986266a009c22905ee0ab405485830a5214ec13b835116fe004c196857d13b233d41dc83b503f20ddc02c8dae8a7709f412e8b27150d0ab62c180a904522c9c05a85330a761c4419685830afa156467a83b9076a0de402c839115922ac462b81cf055a103c5b1453b815208a426ccb27016a14ea252c411094908a60548b2701a2036c2ac822907fe14c429382b5159e08f45788b2c84530bdc06d8b7f01522c9c2c1857d0ab2035c068847b178e1364294827d0452276614a82b5038d08a619683b903f20de46428ac90452315c1608121158d1366174853309e636aa0fcc39109b106a61938c02815302a42988a8a815306a4545852d01520dfc1ee8527008506a658580a9016a160c0d4871107f6149c1ee81f913de278a0fcc36d008506a62c185810afa0bdc58580db01a2035c0fc8a270a4e0f744ec832d19a62c34159811d047a08ec0d4831103a6296a586c4d9065a30340d58b2d08b208ac0e781dd055a1504278868d0931289e0fc8040944712c44d48a2114520eb43904a1f98a606ba388c71113f527be19680d304122c3411d803501550e9e18e81a487470e9c51183a3144d) (ReplayFast.packedGroup 6 0xc8c0d1402982660fca010c34704bd004e14a8029002600841978403007e14a429782790a420bdc653808501c22c240d782b3038d021619780e90362032c56b8351011100fe0098403005200842c182f7007e145428d8b4f057e02940428b6f01960d44158403f8042160c2c08013080600a429982bf014a028404d8235092e03bc063803e849b046c63241f1865e2f020f1c293082d063628b8c3e8273344c599411986860b3a020c327085100fe1c1832f18a63214160402980420bdc0148013080609ec078808f00420ba408c80cd0082141401f40418026100c010802904f6046406685810b06329c0204119805204e4009403f807e238c0c688148053008417b8013080604642908279194e00842be85810a5e14a401441bb868624ca0c6c3af02f30c7413e41198026100c07780cd0042160417b857d0b062dfc020851b0051011e06580ee8043004c010827b173e0084009840304f603c404780ef016a032c0668119037611fc023862f1776171c0c6413984f62dba03ec33917f500fe236803b08fe0cf41a3862f199220a2010c0210a421454009840301de02d406583e707d60fb401f4047867a0d1c462403b88da2a8c23f40218272004c01080e104f214bc294840300760edc5e484b88077004c01080cb016a04e413c826f0232078c12d81ba804b11dc57a40218026100c1f9802507260e3c09c827917921934584852f04de00ec010801308062c9c0bc402181d200846be8bdf0ca20c3c1848c2d1b31008602383b9006e008403e80b0808f08a42ac89e1152a10d435c855d020218f416e824d11be238c46a847310c10096009813904f2100c1f98bc90a5e011c593836d137a27fc50189fb133e27d44ee83a9004a07c2023c013080603a409c82790a5e09bc023424d875e14ec30386090cfe171c4cd83aa808f0fcc1b482b5078a011c23b8cdd18162cec1e185570499011e5e4839b09a62a541bf8046878b1a8435786b707be1b0a1d7c33d06720cdc49d43ab946620520f1c8e3116e23742368d868273004c20180ef0182031c07881e306d20eac19780a11b5a32142bf853302722c621d5c013080603bc06080cd019602d407883ab09e6023c1e243ab8a6615fc126cd090161078e009840301e20fcc06680cb049a078a1c1c48b092a140a126c4f3011e0fcc05a83c483c733d4009840301e20fcc06380cd019602d429984e70af615fc54c8d0903c61ae45498d0907060eaa09cc49718a63662054c24d199e283203ec0170271012619381a480770bec02485210a3a146c2828013080601f406380c107d60edc1d780a9065a015c5bb803a876b059c57d43af8026012403e83eb07da0f9c06580b50a2a00fe08c81bb08fe18b431b8b9b0c2200fa15fcb3d002500fe50e803e83fb04b42ac8c4f056d0466236846f10d502a635d83fd015101f60248521057d0126009840305f60124294852f04f201f406380c101c2066c094811903fa12e203ec013009209ec13c840300f90eb66388aac80fb2c2452883f317920bec0cd80e9025202c403e89bd13ba137c50143a3863e2b921b5c89306be227a172c66508fd0afe5b780128093004c15f82fb0806012429184e90afe2f5c2488aca8093004c15f8beb065a0bec201853301de02d406580cd018e03040788a4d033608d424980a308ce04641dc81fd07560a2463d82bb0aa2340c02442db8252076c15c42cb863e318215fc2fb0026100c07880ef0106066c0948afe856f0bec64a42b5801e001c058427d99de0692118c1190d7d08a6236846f08d622b2109c46d08de1c52100c33b17c507ce2e38bd5011e0cb411f8313167106365ea87f282432ce45ea83131475036e19d8ab280872ab4398403f90b62a44430401b926625142398940802b189c1f94013802a006c13b8521002614c41f98bc90a5e14a414a84b90462071a00dc01b0a3a145428f8013133e27ec4ff81f3075e2f2467a87208037048400a80130402006c1ff8527042629341bf8215007e036c32f80428037048400a80130402006c2998501031a084c0cd8129151a0ee45314213802600540908212831b14cc28084ff07e60da43268b09065a156454a843508623414608863f031a2df41a8421393e6036c3884201865a14b429181e70c9a015c1b484cb09ce15ec2bf86c683e726f44f385b913b900fe4cf89bd1406279c01f89dc81b726f450189e714ae036a0f3c52d0a3a0fca0eec477088906361f98369065a337c1dc8b63051a30d411682b90426312201dc32d00ae33ec01d413588ba268a032c1f30901008e4838473122d008658b8c671519005600980150a36147428f85150a4200845938064804300844cf89fb13fe279c1d787331b4e1d62010c3b9073a0a5458b8022802b048409a8559002a07741ff8527164e02bc0c6802109220f6c1eb8375057d077609a8015164e004c0324015826a156409080130a5a13a429784e509ce15ec29183f3161219344f0859f18921ae42788269002a0b2a09ac121026a0ffc293852d06fe06364cf89ff140227d41d684fd0e6504d60098135031a01964cf89fb13fe0ebc032418d80260fcc1b4864d024214bc0c689e706120c341348c4080cb267c4de89ff090a191c1728065040104d609080130c9a0fcc1b4832f031a05e41bf813509ae134c023418d8af615fc2cf89ae82f3)))) (q (q (ReplayFast.packedGroup 6 0xb2e0e781d30ca61a82132c26f04ca0b2a1a9c31d150d0b2e0e781d31a5208e41848aa284cb0c7c137833100ae13cc1328aa306961b0c35a8c711add099627982650d860cf45d9426584de13cc1a986c30d32099416586828d331b0c23686a903a62a02132c1d103a6164c2828265069e1a9234acd630c11194e19886528aa707440e9826504c614142a94633979e09445bd4355815226e44df824f136d0a9e19d8355183509b619e89a681070e3c041425383a2074c136418785f231ea006c6a10d66061c00686ab0b7900360c386b30d7a1a8418e81d1039e094c355800d14f61a7415386090da90036355840d063a003400e82e905f20d6455d81370d2a1a743038543148a115c60242538d861acc35081870d563554114831d03a2074c0ea81cf07ce164c2ae86d50c0e182451f85c714862b4c5198bd50032327c5e6829f011e1a642fe82f9043a0b7c171863314120c240a08c5704a628c443646d59aaa0f9c2ae831d03a20d641748ad305c6174c0a08a310d49061e35986a1063a2bd41a68a7d0d32061c2ae86d50d3a0cf46aa83e68dab18d453786d51603171c50a418783a2075416f82e705d20504332869d0212061a34cc6090c1e171c521860514de2f5434c846b15ff32b424046bd8d421af43594af583a2075417c8bd88d7b356435e4af184f603b2568c31d0ba628fc6b18607159f09bc1ad4acb8d661abc214c32d03aa073c15d842905712b261758a6b863e309c2c4430389e635ba155ca6b06060aaa563c28105552aee67e835895670c746778cea95632f3c68a8b7a955711bc1ac81790c0e183c0478a3f0c0a06e424080b507f603aa545c1d103a60d3c5454aa988da164a551c1d103a62d2a550c67f0bfa092c2c94a9d8ce22ab22e6c5cd033d2a2e0648262854f171c5218ad3054d2a1e1758a868c6707440ea8632950f358c69846ab86760cf43554a7d83a207541a681730ae20b9a535ca6b168d29ee0b38afc8c1b17bc30642d5888611142ae814105a929ae33e86110d1909b61a5826c94cf09a468989bc830f061c5fa44d5979606da15bc4d509220ada531c28905ea0af252fc33904e235fa52ec1491855296628286688ca3032c3284a41869e03240de4a3d8a0a0fca51dc271145b0cec515c4fd144528a665483f302821414574467384e219ca513cb6b0c5d289623d81c319aa26ca50ac46b1569005e20a816b088d004600b80111429288e18f8ad106b5168e23685a3168d28861c781dc943f0bec0ca4a1b8176142a261c31d0986199231ac33d0b7b0c646ab455b8b8e290c5fa8a590b1108ce19e825e845b08b4119831480d701bc035801e810718d453a4033810600cc1b3453d838610f618481b0884f14f4213855a81ef03dc16385ed0b7a055208acbf5022a2f5220fc40908d610f2032c46f00c90d9e1b3841e94330d9c50f4a1586ce36b2156c367055928461b38c84941b0d9c6ce4a0586ce35ea501c367185d28061b38da093fb0d9c62949f786ce34b24f7c3671a1527b61b38cec93d70d9c55449e986ce35aa4f3c367182918ae1b3862a93c70d9c59d49e186ce303a4eec3671921270e1b38c9c8c930d9c324438586ce0e124dec367188d19be1b3866e936b0d9c62549b386ce300209cc367027126c61b38b628a1f0d9c28749af86ce30424d6c367175d26ae1b38a7a93470d9c53e49a186ce2d72071c36701c5267e1b38ac689330d9c24c401f86ce007a4cec27904cd266e17b8a92932f11b417249958812021246ec2eb1a5d22861778d188e4321344b18d5913291c463fe888b0c33356445041a182160682226c39708990f46189830d05710f361b380a10c310b0e00582c287970f341e889b3079626c21e8c3cf07a228821e6ca2b136a0f3451243b988020ee2363c3fb15c51afe2f685fc8d7708242e0466d8cda18ba346c3190d191ae65ed83588d1b0bc41ac45c1869e170233bc9c515ca094401d4665863a1182329c0a50471192e1a48be28c8f0334133463d94ce2ab22ecc409021a02122dcc13d036516de1a186688aeb12545374553816a28f21b4c0c906d114ee04780ec8093171c024451f80e203ba10fc327043e069228bc20114822eda281c31d075513c618f83aa827704ec1ac4235868a08d226fc34d02be16b226ac5591831134e05280ec899701c40cd44c394ba068a24bc31f194912565398482891718bc5218b4687cf11b45af40bb8ca616dc05d43a188ae06ba1cfc46f068201921b4c34f03850d9e1b389f507ce0e7c2458369074227fa1b4c36913f1122e29689fa873f0f9c1b4836713ea0e7c4fc443988722fd2242c1cb039a17ba1f3c6bb07fe0f9a230c33d06b11176195844b8b8e290c6568bd4887329ac5e644298a86040462c441799022f32207c02b18750fb61958a5f17990fa60278b0087cf13a461943df8ada110a1edc3131a8d0f165f7813b1a5d0eae19d846f15550ea6307839b8c0a11fa1c1c437081a0db42188457167d0db6027802d08710b7620180ec859f0c7c63542c192ea15c44cb42bf88da26845af42b5820210da159c46108b610c2158c46d133909f60288a9c84b7051c1a08c2a846b29bc55d8be2838f0a046a7413388da0c7c19e84810c5a18bc31b867f148618445af858906b215742a182e90b09038623d8a4b0df1022618c86f6810b2d1c2a58676807f) (q (ReplayFast.packedGroup 6 0x32042cb47010a19ec227839a8a4b0cc405286c88a470f34335808c8a1f045c1e6430588da11bc454421d860a087410c8c510349125624a8bf68973007c09b813d013e35d20d8c331036112de1878a64896b158c119417787f609b2006c00d02ed03ee00680fa895700345124033801a00ca035c00d00d50f3600683cc86cf00341b34317801a0c5a156c00d055912960068a0c89330034502448d801a280a222c00d1401110600689fc883300344fb43f7801a27ba1f4c00d13d90f9600689ea87bb00344f443db801a19721c2c00d0c550e0e00685ce86fb00344f04375801a2772199c00d14b50b66006864885af00341c242a7801a26f2133c00d1365098600689b084bb00342874253801a26ba121c00d1359088e00689aa844300344d141d3801a2682071c00d01c507460068498803f003400f41cf89e631ca02bc4570381012618c826c801b1a2c35b805703a2074c0e78a8b0d620ce400686a10ca61abc1118a2a801b1adc02b81d115161ac419c86b700ae07440e7800d0d5e088c68389d114461824110804880af1a9435b833b001a1abc516831f03a209c435886c30aa60d2c1d686b4801b0c7c0e881cf042a0034511835b09e6182402b8d6306621a82111c6af0d6e0744138868b15161ac20f0c319054d0746345827b0d5e2db434586b704f61abc18d82790d620ce456741b586522ab427e8222831b14145a640758cfe28fc23a8075036d034e5988b46815728fc33f8d1f00eb2d54592401d815614bc2068477031a110c1cc80ab01a616bc28a807514f207640da846515ba0f0c1e0801d02ef27dc428401d803a094c0bb858118c506d613b827913510636055827704f2034c4d485790ae2103465584db05f9034e28a80ab00ea09dc13c8a7901a6103423b85310aee0fd41f98b09148a10c41e1838f0732184c24688511351034e13785850a62153c2aa80d30b9d036620685af07ee111203ac0ab04ee09bc53c807501a71a943578a2d0d6d01d605581d900ea034c4fb4075815601d4069c529031902be01c843680eb02ac13c80d301b206d41f283dd071e097413b851503b211dc05785af0ad2126403a84b5086e00e436a8b1c80eb16bc428827704f201d427383750a5212da03ac43706fa01d40c9857d139a1db42d48792815f214422080af03a214bc2c241d1848614bc29484b8836b036406980ab016a09e453c851503b2103423b8d6d08862cfc2b8814103a209844fb849913b2139c1f783fb0e4e06d40f042618a2a14ac0c641d193562a0a055c51503b211dc0e88261019a02aa130c40d04ce098432f80fd167d09861338571069616bc134841907b609820ecc40d08ee0e5c1ef40ab81b2034c0e880ab135607642be89a7033601bc4d589a7032a066c22080310aee0e0a0ecc0d901a6074405589ab0a2a103423b844314ea2e3c69c801f03b20adc16b8581086e17d44d4871f0e3a1bc41a9871a85af0b5c1848311033629fc01589b485af30f41898261861a084469f866f13ee139c2c240ab87d2098423b80ab0ae216bc16c82d7081a110c1ee83970696036406981d103b212941998314894b34fc27384990a460632199cb070b0a2a54255854f055a0cca1f4c0ab03a20d2c06c80d30a2a29b40ec89a8815711dc05a81d114f2103405583fb07ba35b41ef8b3f02820fa429284e7031a12621f4c1e1036a23b43cf88d910d20e7e18f88a0836b06d4099886a83c32384430839f11a902ae28a83e903c2074406980d903b202aa0f0c0d914f2103423b8491094a16bc0f08444894b2bb454184370ab219120f0c39703a215a422081e1086e00e432484a51a862d1458341e18aaa156415681e083b3103423b846510a2268c56e8b0308660f0422183df03b102ae53c847701562bb42d7855d0e4e1c7c1198728815711dc4dc89b7061202aa4dcc40d0cbe0f7c61c49b78a2a29b44d440ab81a603640e889b301560c444dac23913531c5c2d486f083a314540e88267019a1a2a1f4c40d08ee0e3c53a84e9076e2cfc56b83e90aee29124d3c9ab1b4a007a428c4651346291236ac4a50c9103f632f80fc89c3011403f84e087430e840e0436d851e2e0207dc02d06da007c07d84468d9b15ac14882e08d9309dc530443d837e06f422b843c8d7b2c0453746b3867a11b46af46ab863a04fa354c5711a71197617b865c87b70c3c1ed41c785da071a34ec2f914f50fa601683e8802f11e400b40118016004234cc311136912a62548d3c8437088410d4695865634da0f5c1c903d5006619180188cbb0d2c4f345cf88ee278a214c65d13510c5e1978a18855b278415642a385f621420eac1d513850a86148854084cb1034510413b827611fa125c33b1b19091e1848bde801b099435781d3039e09bc0068057047a28e418b83310d6e1acc047826f0d42092c19c8179011e07440e78bd50b8a173c33e8a7705360a8c2fe8247139d092e35081cf0541003613286af0d6e09bc27981d3039e1a2c32986a104961b3420b808f04720cb400686b28497074c13781cf0ca6092a150c6cd001b0d4c00686c884970ce4350831d09e607440e78bcd07da19c433d82e90b4e10a45fa86b305320a842fe82470496146c50542cb85d23092132c6b70d5e07440e7826f04ca2a2c16586ab0d2a0ba43528acb0d862b446aa8ab08d2b0c740e7869506b1) (ReplayFast.packedGroup 6 0x1a245218611046204941988c9f1ade07b42a184f304de317411f809f140601ac0cb408b811600f209ec38f0769022e387808b0aba02ce6458bfd1431022e2368b2f164a02d434386c70aed021e4f3803d866200f4232858f1956022c3af86ed0e9a0c7c178808704261c5456681af067612e426a83950282051c57d8756811700f4655858f08ca0cc40598acd035e12e41ca844308da32ac206857108ee2284387870d0e160cf4175808a8167021c01e408d99320cf4236831f1a3e13542e982e91486327c2a18c6c810b0d646c486da807b0e7401e821308fe18b4317863709d228fc521861113fe021405a808d0ebe1c54376825b193e1d5c25d8571140d0236274808d027a029a046ccd3016615c4046817502da26f2059ca810aba02340a08d1f0db21c3c24b870c811b112453f839513ee06c2042c21308fe18dc308862d147e02cc5e7813d0e1d00f60428655038a1d7c37689fd0eae33740468497066e0bbc2b6860f14d63024302854309e6120c1fd84d91a2e00f44f541c5810a19542368a8108fe157431b8611011a29f209ec33d03da0c7c099826f07f6073a053c75b168e1d12046c08d014e0cc45368bfd0365023600b8479066207142248ba114fe0c441ca89e3036602342204085975a1ad40428a810aba04f453a4a8393c606c2540c25f04660d0c3a7410d821a2e1250cc331024a08c450c4a7f88b22c3a086cb5118c5021637687670e9a04343b380850e9927f64fe86ec94fb1ca438d871f0db629ee19e868c8853301c21441bb867a0d1c0dd4a6d825e27aa053c09f014d299652287d705d61f324f5c17102d627aa52dcb0303b916e622c84150b71294e1cb856d0891291617782f112b128e60868084814f029c1214a2988b60232512c4130a81015619e8054944704d40ee48dd863223721ccc40d07320772501c165140528660d989e3813e278a226ccdd09b215b4288844c89b3098415684e709b1228620688a0827b0cc422c8415036206bc053813c941b1204263862c937b267c4de801e941719fc5928a3f1462327c6b78da90a6a128c5f980028a1713046b78c9f092e13d42a2850a94130c7c1364a0580a61122501c15b003d28066698a008bbb2b840b285dc940304941188b73013e007c0b28a1e93fb1d9c3ab82ed0e99069e19884650362069c0d742ed85da2b1a4fbc09f062d27be33f89ed87fe0b524f5c24313d3267c4de46b58b321ad238ec2eb0e39279e4538ba5061e2e9c0b080d107d218ac5c043e187fe0f820bbc26f02ed278e053801e906f0c7418c883693c329e4456464f85ee2c42324c31f15a62eda1d0c62f0c6e2b4c32442a7869e082419888a7074219ac15383e519c6070a1d0c157022e0e82095c12b0329142e327850a93870cf44e148a7866235c2446c88d0a96229a4eec09f08b20fa41f280fe8be715442f949cf94f2226a090c5c7024114be196828902be0d345d48c79094a14ba32dc33d066e25fa320c54d0c2b196c2cb45ff867a0cec45644e18ace18042cb436386c6138208ac363022904161b1810483d70d8c0f5400586c600122cac3630b29000e1b180028be70d8c2ff459d86c61852243c363090d165e1b185f28aaf0d8c2cb455186c61672208c5510aae0df2207c64d08220b62056c40f015a2b6c32044ab866212aa4e6c2f1119d270e19c894e937f09dc1048331069e2ffc61a8cb504ba317c53349bd878633824dcc3471ac926de1778c308d9b0a2459c45f9869e057c17c86cd03ee0b842eac2610069015e6698a5116e6049422c809f07ca015c18780ff07d10b4e2e985d50bde17e416949b585f631a20e7c997039e00ea4d9c27115210b461a48a3f0cfe0b442fe49b18bea10da31dc5c50ce2087c5e6454986c611d41a4831906b6181c33f85930b2213045ab8a230a8e152431d49af86122c6a362c3cd1a750d8e1b186c4935b1714316867115fe06924d5ccad074d26a61528c9e8ad315b42b481d0898f1034263438586fa0e122a9c471191d099e19880a50365069e0d381310b6200cc13380590aa5269e23c82430389268e05a83fb13432e8460548d5946a0c245d248a188860e645cb81dc848f091c51a485185e21e4e27e8c088dab152c56446c1824a08c45b983cd02ca019c0c946138c5a109e1fe848085ab16442c9855d0a0a184a045c28105a9021e23c8b27081a11940458a45035e10cc0d6855506120de421381c1010e090a045c479081a047c09885b10116090c00f83950aa516c623c840d08ca06fc29e85b104850d8e1b186c08d870cc459b464f8c9e159a35bc55d08851ad666982d68d63100c06586af84f6134a352c161024a287a350caad04e2294a2ccc41502d604742cc436388da0d8a345c15902c60f3221ec43d0cdf030c05e801e8cd70d3c15381bc8cbb0d941a68465037a070c0b4845f079a148c32e436581862e8a1b1c36506c61a0232ec22115f1192630886648c8b152c55b463382821942315c11707d114761448cb287c30e3c0ee85dd1952104c20a851d07c20df41bd82d68c270e3c57b8cca8c1b01c40c945cf8ba62f3a2bcc071032d15de1c78a288aa711e459f452f85120bdc25982530b5914ae19e82030636183201ac20906160a3c11d86c9006a007a294ca3f0cfe18ca1ccc1d908ca0e62221c1d908ee1194206844307330e6456e83c10786))) (q (ReplayFast.packedGroup 6 0x12544c646b588521362127caa504da1414127825107e6176c4e044b9840612e2350cbf914de23fa347c46d171119ce18d8ca48cc709c451546138d1a125c49645dd865a04822eac7a30b521dc22e6c2e90b7309bc09045b5892e209a2d8c7a317f21dc22ccc7b114be1dfa2c2cb890e6115de1958bf919d224522bac0cb17be1944184831102d605c41e68b750356090c016840301d115ce18d86728acb0c7c35043d58182031c22041e783ce25ca1ddc7e108da032c1dd85310a7a1f0c06987da87771edc5d687cf0fc219440b8816b019611b419f84770eee100c2a087a9155a026427e86710cf219fc30d859307aa14141dd83f48a83074c578453d88ca11e42d880a10a7914c623c85990a62028404d866f048606fa298c4790b3204bc21e82430cde147225cc327050217320f3c98d05da2582097c32f025e06aa01ec38f0806032c25c81e70079148636e84970e5d14760e18311145214f2280c5db150a14441f944ef930628e44ad44e3863e04ea006c1d900190fe610483f8895f11dc2ed84af03b90486521812087a300bc01683d1197513760c381fa81b311dc0ec80d8806300c454641219686048206ccc4d01b112be2ed8ad8815302a44e34413940628821fcc1f5062a0a440fb85d487bf2ce440a43c5809e014c59f439b88260e6a1b6c16d06d90e6e2b982a086ff351411f437b847e12bc11c42d983ea05d457e41478a220df426c837b085103762e18cf0810f0e6c343405f88fe29cc5fb403d876200c41db401d80be021c01e801c80f30c7c059401d97fe337412e8277041211dc00e8013055a119c65d856d072e2bdc1fc8c9b05b101ce0b08ba7094a287a037c33706721ce202fc08700e600f403c84e909de017c27484ef00dd01e6043807305f60adc1bf8cdd065a11dc26c8a530a220e5c1ef816102ca2b8409a85270a623332039c08701ba15b40398cdd00260f1426c837700f101ce06e857d0ada021c66e803d00260ab426c8073149231a206ec08701ba103453a84dc81bb138c043803d09ba13a423b838f07fe2bdc04183b107de0374290814689c7138c04384e909df0e3c00983ff160a12e2271c08709bb01e400943e187fa1d421e2c1d90559023619e8337112902262a18c9e810f00f4046808701122e4c387875f1732131c30987588113022402f8213078a13741f08705098e17143038671146626a433243e18e8e0f8438544dd8dde1bf41f0c3fd14190f1610987150e061d343b183fd0902069e31786370c22192202fc01d08ee0e3c1ff84e900be35b41d8837706f9022600e84770426022419e81a707fe2e6416a86ef1aaa1c2a0d3c089067a084c1e285710b5e05040d3831907c216f436c8a3113a613521f0cc2b0ddd069e615870a81131c5419d81a6810f0234084840d1762007401e83e10aca157438f83af010e1ca42368b5f0d1218441ac866501110f862068bb1078a1d143ac86e50df60ff42ba43c5875e069c23683e109ba0c741e285bd0dc60bac1fe86b8878b1b843a182ef0789137637b86d70df20bc418c83c487c31b9c37e86350e8d069e37687030b7a1d320b9c7e112c215d44254109871e0ffc27484b906f20ec2046c03d07c2042423b806f02e607140d3857f0af6139c27282ad0826150460282910ce20234053406f88ee0e3c1ff84e919ea0ec4037814704ee148402f43e1821213740b083e1007a069e0e281a70e8a168c3ad41a7834e0ff409941c5838a1d9a26ec16114a615ec273856508260ab225dc889113228e43c44147962e2a342808b07047a2b7c0a344b987fe0e3c23b83e1048603444634109807a04221cac6fb1a661d120e2c7031ab21d320d3c6fd0ec235643a3410980f604220b9c6ef0e16356438941098212272a0a3c5b507e1042653886ff0dd204243a4413d8662007c4f181230365021e38e871a810b08fc11e8039133d019623784dc80bf0ffc1c785dc80b305d40b6801e807b1ca4032803d010a016402f858f08ca103418f833d08da2fbc119813b0c5e15741748a43193e150c21884e30b09017e21d8087011a15c40b383b50d3a29fc02f8b8f15050236046839481670cf43168c6f0c6d023618f833d08da2fbc09d80b30119021e19e846d17de08cc01d862d0c5e18dc2608a430c2207b418f8087132e327c0a3826f0a5204ec16284eb094614d41748567052e1984347859c80b3069c23c808500ca0cc418f813d0ae219545258bb102e62bec00b845900b20abc4cb89e304de13cc2dc823d007206ca09ec065010a279c043c31f067a11b45f7813b011a18dc3088086811b1d4c2d18742810f125c17586e0810b11b4032803d0eb20ff4240862f1486029c04288a10e1d0216032846d007a1d641fe84810c5e290c0d380a680cb1ca421d808700ca0214162808c81672fcc316408d97de18bc521833d007608cc2608c9f055e35bc29a84eb0ace1c1433184ef17750196043803d195610a4387875906920ff40328bbb0117050405a844c810f021c042c08b14022fbc31b8611067a0c7c042408b807a32ac214875b0eb20dbc4fa408785ee147201ec331007a28d4394803d010e022c09e80b3038a02341cac7130e1a1b5438541c58aba15c454041b185d61d4a0a3c713168e1c2a059c46d0e1e029c1a489ef0ce1022e01e808b016604944da82fb0aba15a41f3820d0d06) (q (ReplayFast.packedGroup 6 0x131c22e87fc858300e416e8031007a0e5c045846d07fa0eec1fd843b058222044a3830308fe290c01d82330c6e184428542c197de18dc308862f148600ec2838509046610ec1b083a481170eec1fe8477087622944a4846f063e093c4db89210582022c2d78147828230aa045c8a5028e2714615842901150e5e1fe83bb0f721e2c3f38361863e19da0a3c8a512c611bc1b040258a2215b41cb8024807b00c401c83fd05ba0e741e28147067a00f20a3c01d0e7a093c399403d878a0ff41fd80cb0caa00f40a384310a7a093c2d4882a88630ff448484970c0e182433f845d07ce1adc40e4147819609ec0a38505007500f6065865508da00f421889351b2e23d2218c31f027604fc1778271121100f6065865508da00f41d4868d092e25521e2c3fd07f62f744a4824f0196248432a827b12ea125c304845d09a621321cec3fd07f60e743dc87e701960ce4127846d0f5609ec1e28d85028e1de4282845d0ce90f1606586550fa21f8c01e86d50f890eee19c833d0676221a1d8c339067a1d021cec01d0dba093c36f4381863a04ea0e7c31f055e09bc0e7436185e20c6409d42dd85ba00e401883fb07fa225c49e87d9068a261c1818a4308ba2ab44218913114213bc2148bbb011630aa181c6830ba62c945bd8d1f179e15742828141016a268216ec03900620ff43ec83fd0eb2032c16e88430a6214f427742dd87fa261c236845d156900c61c7839d00720fec21d84e919ea02e41d88031093627e425e836113fd05ce195844b0c5d02e62068477071e0ffc2748a751ada0ec41bb856906fa28ba04acbf9123500e601c843b017202540b9885b119a0afc55284c1067611bc240862d147e06dc0a186370c221a34557862f148610ec18f8d6f193e13d427c85350ace19842f6859d039617f20b9c7bf0f0a0cf42368aa51b261204316862f0c6e28fc5218611036e01145054095817200e421d894517261b2c3db887f069219a41588481098218b43178a3f0b8e290c55781b7126605140a18095105205cc49783250b16162427a830282e72e244798349090218b451f81b70282019405a8cab05ee0a2463b8cbf151a113204aca770a6a2f545e68095012213d427c85f2817305cc19c80b900720b742368aa50902141c284862d0c6e18444d983810a5228221c0c46d090218dc308868d10ba11b424086370c2218bc52182bf08760e0465583a590ca1a8c6b78c9f092e151427c84e0870311b424086370c2218bc42c801d04f61fcc196866506e70ba409042dd82e60ce405c803910d611bc6c98481016a18b43178637147e171c30881b713660dc440a88bf003a09ec05282dc86e30c745198181176d0c0e27c854709c105ce01c8b9306e20c0c0b984810c5a28fc68f8141068e19a403280b505621574282840313410dc601c8b93171221cc00e840313f505ce01c8b93090218bc521862d147e02e444f834500ca2abc0db80b512e605042b88b8912360dc44b08173168e110c4c643718ae2144c17b844d065a0a2459c84290886212a181c01d0b090bf61b983710be502e601c82fd087602e43c042fd80722e4c3f0878908ee0d1c334848100ca141431680b50dca03de201864d180902e619d846f090218b451f81b70c6e18443178a431b2602e4278831f0b1236a412486030a6e0a6c07b42578c6e184424b885e849f0ce43314241955a241a0f3c401191907663fd8a6f111104260b58171079900e601c801d02121cac347874082132eb401c801d03ce0424304860f148618146b7848108da13f439b41099366148201cc1e70196195408483af03b200e412085a909fa2e2412b8c0908da14c4532424191fa093c478403983ce032c32a810903b20ebc01c824104af16d41d288328483079c06586550212076413d8403092a090449d8937154a141464681468483032c32a83af05de14ec0bc40398196195423c8331014a14c428e81ab0c262f7c328824300721824188824114860c0a127c46d17b6125a0ecc0cb0caa0ebc3df87b508da2a94504848117121414137862d0c6e1e8c33f8611080627b446e8147007a1eca084c0cb0caa079c08481d9063e100c12782570a62299417e89f084af032c32a831f0806093c12b8a5f117d095e411884105de15920ecc109019619540f3831f0806093c2ba85988213079c19c80cb0caa11e418f840304f6093c1dd81d90212051c286851b083202bc12b83808777032c32a803d070329941ac860f0c0a120a12bc013078a01da057c0a3015e08f20a3c1d9081a302c58483c1083210c44ec84a70c7e14ca01ec4030196337401e83f3191a0e5c35a403d99ba14440a384d9007a0e02057c491015d079e0f387b70e76032c32a8933128a11b42db84811712141431788f30b8e290c12b88291b0a14c449f8a39125d095e24a893f0d2a100c58441e783ce1d7c2368b8903ce007439841e7819619541dd84af080615dc2988bdf0ca214f44dd833502e2079c280866904ae276a2bbc5770d7211b41a38669090214143178b090b8e290c34a86c68d73246c2d4884a8aef1ae423684810c5e171c2bb86c79712206a257c0cb080609ec269827b0806032c32a86c7081a12bc36c83470cd21b9e28280a88db3076423c810902e6337400984d9078a2af2363c27b08060eec06586550d720d1c334850507e6176c05446b99096) (ReplayFast.packedGroup 6 0x95e196881105ee048201ac4f30069035604a8bef0c6e184453d871b012a2fbc31b861114f618bc52183a5012a00c406a8bef0c6e184453d862f14860cf401d8505046615842af827b04ae029418f89970b120c5427984f509f20fec17f8533083613a421583ca862b029413d8bef0c5e290c18f89970b1213cc27a84f9047a0bfc20d8b17079614b409942ff8a9a195c2ab8d850d9d095e5f786370c2229ec3178a43067a181411985610abe11b418f89970b1213d427c82570aae195c2a6805f100d095e0e581cd060d035618f80d483131194052833104f6062206ac33d08da273409d409591c6035401880951756090623f862f1486010a0e3c73117f21bea06ac031012a2eac12080310e4a0acc38780d50e8a26fc39d834708f6071c2c88685164e16943ad8257087d071e2ae85630e9e0bdc144834d0b5a32fc0b7816907ee0b5c4f440d585661c3c0e385d90e9e096c3ad403584ee08241a683310d92027c1fc831504c6035401a425b869a12aa12bc141029607041a6874e848300c404a8725175611fc317862d0cfe0d7c2e386fb0e9e29bc3a28225865a07fe17b86cc838718b4317867f14860d7c26c41a1885a171c204810b034217c41e38422835b00c4392417b819202f20a2c27514d104c60df8ac301cd02f61a681c3037a115c0a24097819207fc52040958062025404b8279175602f423f862d0c5e19fc521813101920da45208457163e0514120835f182505161b2865d02d20f3452780e7005a06b2098c13118260acc1af84d5112504c61bd852509e6162c17f8a5d06d502f64c889cf017a112c48b40bd86f6096c4b74097812a00c45d58097026211fc316862f0cfe290c05e8c1306be35f412040bd8662029458f81ab08ae116c05e88e3037600ec28280cb08060fd205ec27b069a0d940e181c1017a0d9c0b4802d010a149c0784131812e04c448b814397560762098c99112820d1c19880a51b0a2c7c0d5898908ae116c01d8a390a0a257408e84031afa19440bd83ee812f2eac2778097056611fc3178a4302622ab44394131880609ec05283311b0a03b40d583d50975025e44d89410da60d24098891704062ab427e83290ce219e416885fd147e19fc29485e31a3e2f3c2c88593044a050c0a280b7098214e404b85670c0200120ecca2708fd04c612d813112dd06262c781b3023e0624110899f16b50626063806901d504c6052833104f6100c1a4894108fe00ec6c7862d0c62141405a85c307e62c2407580530366018c080818905d22a6c03a40a9818e04c204ac031015202545d5839908fe18bc5218cb9021f2ab440d409583b20f0412b8be50c5a18bc33f85c70d4202541af8c4505ee0a2413c810f16710f0665c81d983b2095c5f2862d0c5e28fc2e386170c96025212bc5a9122d076613c83c117ca18b4317825703b22a2426943c19756264444d84a7147e2a24657896e815300c405483991096211c41480210ac635f441e43999096211c3fd82b386922972054c8e300620e646be80a917ca18b4317867f0b8e290c1af8a6f037609044a9803b04f60cac4cb832d0a0a13cc09084030b0614ca054c46d00620e646be81bb1282017c2d484a71312245c33f827b0b22164c23d80cb0806157428283f516120fcc32683c10bb602a41fe898509d2337c299826108320acc21a81e30b3e0de409b44ef913e25142038990873308a4286851109de0e64203889e89df08a44bf84ef115914464c88be50c5e076420389448a1b14445f2862d0c5e28fc33f864b06be224c0ecc5c717f221cc28681d88a23144444d896f19ae129a288c47f0c5e171c5378bf9122e2574286c27b05ee1772285c40319f113c64bf825b115913be5578a3f094d13862d48928880f0d1452e421d867a0e5c18f8c7105a208745e643978c0e18ec6834371863a11bc19d847f02760e5c615425786e2095a0c6c5c508da06320f3c40708a900c60188a7903cd084e4858ceb103104c603480ee818b04c406281f483cf084c0f386ed003a112c36e421383ce1384109847e89c313840f3801d0c5e290c5568858893f290c24f44e188de11fc0f3801d006218b43178637148618442378a3f155e12841a48043063e11841ad82e904de0a5c26ccaad0e5d12f628a8279019a12f21bdc27906960cc410480a514c20dec54b826104ba320a26ac279155a21cc19882090a4a295c32985df0975031608f80bf018a007a0fac34b04f2267410781f50441095e31782570b8e1fec63f81d886e311bc316862f0c6e28fc2e38611155e13545188371101113561048973107a356c1848a6889a7171c4258a6f14d20cb44b041e783ce00c204ac0951095079e13c80cd0a2a100c07780ed03ce2e440158076889b0d2c22641e7819a079a25ec40316f912be066851516f9129e19589ac893729bc4ac44958a2a100c10780b181da03bc01580b0889b08245c54099865213f45fc80990b8a172c58985fd0bc62c8a225c329088713f44cb4431955a21ea214caad11f90f162008d16874b2ab4459439d904e2fe447843999276096c443400d88ca0e646b48d1102e20f0c0064397830219b21b0c00b0d890b76091862a85570bc4155408d86760232160c01d0e49022e18e8aba807b0cec26a4039869e299a018c03905ba00c401e839701160b041fe823317de1574316862f0886))))) (q (q (q (ReplayFast.packedGroup 6 0x1874610809b0603019c00f41b5840606d217fc2b705f601c45264061818e0182054c40101510aee0a08cc284eb174460d426384162d6a12bc1cb039a17f2002c59b000907ce27e81f31559084e6688aac83e7307c33c41b5836a2de433841ef8bf60bca0f6c7b50ac61ef20f4c44d095d079e23a81e718090686195855a83070cf42e285c70a52321a0bdc31b075905a613c8494810b14c4042414b979202d451e412f8a52181a08ac27105d60a04295410381e6045206ec2e91b510356254823c812f0d1c01086030abe1584115405d8196100c3288b0907e630b4606805d088102562a58424810b0cc4052827b00be04bc0d58b1f023a115c337813080972ab440b40398206233201ac04b007202540188035012e0214235847f0c5a18dc51f86110402035453c887b0ce6225206ac46b08fe18dc30883af01ba02f648889b3127502164bf892905de0c6c042865b12fe0d643038a3f17ce278204bc0bd012e0354392875701bb11ac17784e281ab0cc405280d508d6297423f86370c2203746698b1f0356115c08e866f026209bc1ae88da81bb125c44a40d5814a0cc44bf84f105de334c0d584970202047430580dd087902f604b8a450179025e19a8337075e02343ab820904ea025a05ec0bd08d6138a05ec72512d236141558998806b012c01c8095006200d405e80d511d611ac23f862d0c5e28fc5218201094210c4064836906ca290422b845f02d2148c18b40d5806a0354235814588fe18bc31b8a430c2210a4081c9b3117d03560428928817b00c404a8039009600d406a846b08fe18b43178637147e290c30882010e52040c21880c904f202f2081cd7d10f626cc44340d5806a1c94494896910a235f42ff4085849e253a01ac8eb08d611fc3168a3f040200d4394886b00bf02941988cd303560d9408e899f16c900d6475846b08fe18b451f82010c5e290c02f837b0e2a1d3418c80350b15017e475846b08fe18b451f82010c6e184402f874d07621a3202fc05f0d1a0ce46c282ab1299017e6be8890809700c404a80390096017c235847f0c5e290c0428aad1045021601c80950062012c02f846b08fe18bc2e3803917f222fa02fc4e110a9012e025805f11d611ac23f862d0c6e28fc2fb8611040203540428703100220cc4208209069e032413a82ef066e052c1318d2f03d20c02042c31d08fe18bc1968085066e0ebc0a28756810b11fc31b86110109035623580d5063a205206ac47f0c6e184419c80858c5e0d6409f82ef04de021202fca4500be11ac23f862f0b8e035419b849b1081035623f86370c221a3409d831d1075017e32d805e8097012c475846b08fe18b451f820101aa0a24081880114aa20ca081c46b08fe089431740d585120ce440a847f0c5e0cb418e813b05d20f7a025c2c500960354235847f0c5e171c081817b04ea18b451f82010306145435d4183900229bc448417b8e9a29bc3814103926229bc41940d580be253c65c85fe80970ce402f846b08fe18b431786370c0a171c52186110d1a20ec368831d14660694674835906b6040c08381830302024464f858b09ea13e41e486810816153432b85570bd61654183838903de0924025405f92d216f442a40398072017c5f7862f14862ab438b405f812a07cc5f7862f148600e402f8aad0466158c45a405f97de18bc5218aad01aa025401c81f300be0acc0d0827902f621620d0cbef0c6e18440f68d7d141d017e5f7862f148608cc2b185610abe0acc0d08aad17de18dc308862f0b8e0cf401d8505042620644388559063a1994519835b05d20404137805f073a1704189830d0579017e40c831d052a017a0d0cbef0c5e290c556825705122fbc31b8611067a00ec282862f05660a5418f846106b60ba413782730bd219640d08859100617041868b3883430c7c5f7862f148608cc2af8817193e162c0d084f90a99095e11985610abe0a5418f805f867a00ec283846d04ae017c401425797de18bc5218c9f0b1613e42a686ad0c2908ae2cd859683e700e40188bef0c5e290c55688ba80ab093c40f403981aa025419e846d0062015401c81f3063e362409d41f384f607cc5f7862f14860cf423680a507b209ec18f8c9f0b1604ec2a184f305d22f5c58b8403079507ce5f7862f0466158c19e846d010b290c18f858b027613cc17481f3101100e602a82330ac2157c159825705fe0c541448bef0c6e18443178a43067a00ec28282330aba0acc196846d063e07b464f813b04de150c17480850022348c15d822b0e3200e4382431597de18dc308862f148608cc2ae833d08da0a24196831f1522327c09d826f0a860ba404282bb04562d9438242ff97de18dc308862f067a11b418a8bef0c6e1844317833d08da0c7c0f6813b04de0bfa18aca43063e2a442c5813b04de13cc17481f30de1095e02a8bef0c5e290c19e82330aba0acc236827b04ae0294042c32d063e327c2c5813b0a8613cc1748b59002208fc04283110716016c2d642ff85d2290c1968215063e07b42c5812104e613d427c85e90d3e167212bc27b05122fbc3178a4304661574196833d08da0c7c64f858b0276150c27982e91a460aec0f987f308060d3454781cf099a2a4a02ac72504ae0154307860517dd015602a82ef11ad095e17f827b062a095c3178bee862b0dec46442ff867a0c7c6be867710cd) (q (ReplayFast.packedGroup 6 0x20a400d893303fe18bc5f281871281006e4a2873b17d620a40438b7b0a0a2c942ae832d05f60b1400d827b0242174c3178d1f179e12040a089a2828b150c17e8420827f0b0419d8c2b02a6230a05dc31f065a04fc23f400387b207f40a683d9118a0cec23782fb02ba051400188f7129a252c2398937051202ec416839716360c240ff8ab481770a24197812516e61a2c0c8400386760c7c237800311f223f420489c515ca30ac4cb823300761a0402284eb0ac2020405d842e80070f640bf816f0006253a0b7c33b063e11bc5f28ae509c630ac316862f02a6053c52182f3193e35bc2fd854504321afa0a2c6c1030e0c7c237814511fa23c4059847e828b0514402821d11850516237814482bb0534462831f18822b92001c33b063e11bc23f89c51856265c119803b0c5e02cc02284fb1486000c2a28c9e829b015c43f886d110e0eec384846d063e015c35383d902fe053444289970466138c27d84f70abe15842b1859d03dd0536236831f0d82061c3fb887d010e0ea41cb83e70cca341c16485fd0432085c20b4111867611bc316862f147e171c51881b9022228ca096c4e9078d044608883a682070ff444040c3865a0c7c19d846f08fe2b941c085cd0c5d01ce0228103034501762378a3f17e628c40dc817909860534013836280af01cc06181c10186015c02e896111fe015c02e80731b0625745ef834d0426254a039c71b00af030c02b82fb17be100c3288177061e0c2407f8b190316004a02bc05d0ebe0174061805708f60bec039801d065a14bc392812d0eb61d3c2b1835f0d061a1452185a514ee0e342a1814118ba06fc0ea84a5057904b619682fb025a32242ac82a318d2317415b830f051a0ffc1c2407380ba01cc392847b008619c4525867f06be1d3a02bc6fb05f604945b9805703aa00ac0cd4057865e0bec02b8d1a8187017404bc0350f3501be1a38203064e2f9401d8021132e18b431786370a0e158c27d85fd0b8e121404b80f5034501760b7805d126201740b780c300de05740ab882482bb0cf4236805d02de030c03785a90d5623bc137831682af032c23d8bdf0ca20c240ab815d079a0d8428e83e882df030c02e806f02de1944201815702ba03fc1e6880682df01bc061805d01961944201815702ba150407f808f074e171c30489b3116503fe5ef83110ca22f845ad83ae8187017401a8796810b171c521821e80bb017403780ff010a030c0b782ff03da20bc413882d1066158c1af86850b4a18cc1c641ed91920bec50a81ed065a09ec09041ed942a171c5198101063a069404782fb17be100c6d18be0810b03fc0f680350ee21ef43df80850f462ab4338867f1afa09b20f6c0ff006a1efc3de819d17ca08cc31781ed0b8e08942d8426d86be1ed207fc0ff0061076e0388c92831b2fe43d7416f869a0a2417a8cc080bf297c3d8405d80ba01bc0b7805e82ef0cb45ef8365061e0b6a0b7c32d17be0d94187812903b60bec15c405f80be04c601a87a080bf0174037816f031a017c29886c3014a334c58f811d087a115c3378cbd02620c7c0bb80e8831b00d43b6416f80ba01bc0658d7d063a0ce413d840301da023c65881a5031a0d5202ec06f00ba05bc061ca5116e6028404d80c282df01bc0b7805c81ff03fc09480ff02c201b40c9416f81962f7c6c18d810ca20c3c184815d049e05bc411892905f611ac59c8ab482df0c7c401846d0672100c280816f0a0a2aa4647868305d22ce20b7c33906aa09bc1ad826d08ba182202ec06f02de0f7c28285311afa01721efc0350672093c01d87b082df01bc0b78035037b093c3b7416f8196100c52f8339006200d43d787b108d6129c33f8aa906be14143d383f3069a06f40b78bc5039d087e10f8d6e87ab158c1af8623071901be1ea83df11820fe429782fb00ae0cb416086f500de1ce43a083ef06be09bc090868287f31cac17d874107f21c9431e83e706be157426f873887f31cac35285a90de90f7e1ef871a87ef15ac6a043df87be0fdc394413f8c5e16e409f43f787aa0bec02b832d05820ce41f7826f17ca18bc01081210aba158c26f86f887eb0d7c33f84a687df0c7c1f782c087bf0f7c127872c87bf0f541ef81250d4a3034392845714960c7c19c83ef0c4a070c5f243ef88d604fa1f2c76706be1d4a1efcc41063e0ce41ad86090b8e290c12786f30e6e0e9c6568a0887b300d43ca43d5806a1b6a1e3c405076d0f0617c8196836b09ec13c81b5078235f46b941b584f209ec13788bd11a221a4465824b07820c940da8aac80170c2c33340078016001c0be43c1917a23842b288ca83f7098c00f412f867604bc34640618462018403381d280c302741188a0303f601840e943b180e22efa0e0c27b062d03fe5d382310cdd030e1f2845908ae07040df830f018619bc24680fe875f01b41f243ad953e27d20b4c34b02d1064668e8190841f09e428a8646817f02fc1074169819a05a2147c28f02362d221d2c271119506f606581bc873b26e4341439985f209fc523411181e604441b1431786ca01b418b438980e20662023c403008d0da618f82eb16a504d6063801e81fb197c09a847701fa288a1b3c4010a3d0d965ef86510622055c0ae83e503a62d6a1aec33d0c710d3e17c868b03310c5e32880cb02ae0574073c1d301cd0c565c681270d160652183cb730022) (ReplayFast.packedGroup 6 0x1e2358409021e001c0898d7d0ca205041ea8907033e17142e485c708aa187c317826b08f9043e001891b16e22582059c0070ca2050405983d5101102ce23588231082212c41982eb0ae6181c30786210c0a107c23e8427070e0fec0ed884c815b33dc3b38753073a0f92049cbad0e49021e4dc8cc680df24544dc896c80c30a2c03540398c5a18bc33f8a4306be0bd2003ca7900ad00160a983d480070a540038003008611ac0ec4003800a0a54003804300ae000c4398be50c6e18440df4005852a01e40028125065e001c001834505f600e41018b73011e018201cc29500f20014092832f000e000c1a282fb008611ac615847f028218b401c8b730322026c050819b05160c0201cc73703821cc2002c039052a001c001804300f205fc03782c508d611fc3178637148618444d9810f08d611fc3178a430b8e18b41a28c2b029e2eec05b820306562f54043809314ee1514002406f852a001c021800300720d142358c2b08fe054c31b8611136625cc037883c807302b414a800700060d1403c82fb008611ac23f86370c2202cc18f8677007102ce317862d0512206c48d89af03fd02b614a8007008610ec0018023063e0d140bd86771221021e1958073947e06e412b8072800f01e40fe8a7900f2021c197812505f602cc05686c104f2001c0ca40ad94f202b438240fd81fa25ca056c079010e02b42298a50815b068c03c8087016602b439281b70385068e0438079016602b40d18724838711bc23f81c30ead06de19d817a83471d3c07ec34102f502b604381a300f2049419780fd015a02d42588d92815b13a428a847707fe0e3c0568a1281fb145405982fb065e03f425b8d1a834711bc120417b82a630aa059c125065e0a241a582c914c5008e011891a80bb0cec02e81cb05a1021e53c81b7010e21dc43d846d0fea0cac23f89970c5e171c52181a3034a05ec20e83c90be1021e0db8079010e1bcc411827910360c7c17d8bef0c5a02cc14b8818810f06dc122829500f205fc088846f00f21cc413c891b0692021c5ce8b251562347c2ae814105f62c444838c1b122e11245d0814d192e2da2088c33b065611bc23f89c5185618bc2e38485022201ca0dbca79036e16a43f941b788de0762002c46f08fe18bc3168c2b177612142fe8045000905f62748071071e0f1a0a6c07118da05345b0417b94ee16343fa405b8b521c5a026c1530079001e0038d0f061e0a2c003817d1a1e013402d8ab880f301e414a809714ae07c401a8079052a025c11380310452087429284f302f6087c18f82e482f700c40db817b0f11087603c8227006208a401a821d043e09d401a80790062089c10e821f05b608a405d877484eb0abc3ce421d806208a40db87910f0e0fd43b541f180f20a5404b8a57044e01e4160803517ca18b451f821d02f6306c3cc417b8f2212d43c34079844e00d417f817b03e209d414a841b00f20bf213ac7830b521daa0bdc035044e05ec17983070f621f5c13a8aac860f00d414a809708e612f437142f385e61e44668878682f700c40db87ef02f61f7217fc0350062089c14a807905fe1e420bdc7af02f61f4a03cc295012e00c41138229006a11fc316862f0cfe290c179834918562c940a0855d0c9e087c03c82f485ff1fb43f087ef02de1ec217ec7e10d361dfc19d81ec8457290c1958bcd14ee12142fe84a309d608aa10fc21f0fb90bd655687a685e72ab43c142db86760d043e7418d806206343bd42cd954e18ba165c03517121ec2164c64307b509b61af86e283f707ec3bd4227852a29e404bc097006a030c1368226855f0cb418f84731836054c376877f0ba600f413d837284db0c7c19c86770f41089e01a822580ae1e0210fc7cf08e61f8210ec78918361f3a10bc7770b521ea20fdc5a90f5d0186556832909fa01820eaca43060505760368300806700cc0cc40438186015c021872511be219c0ae846f0672204425386ab0a5223aa0aec15d05f62fac51d892900fa327c2a1830682bb00d43ce40618ce219e42fe85e304fe316c11340438186015c02181fb00c2075419c8031063e061c33b831f08de0ce412788231222129c35583a9173a36a4518815d0371075619c80310d82075418f86770e6e189451641fb83f60186030801c83f700c40fd821708da0ea40df4219849e1fd210bc87b0b5220020fdc6c1003a3654548849f0c11010e5c98861008607bc0fd80618062061c118806083f707bc5c9840303cf11dc35c83030b8e290c087832b034a2f3425383c903cd010e1a280310d820074021875f0ce219ec33f860513da109c3ac4061802601b4033806103f507be00e86fb0b521cc20f6c32b08de2eec615847f14e601ca0eacbeb05810486196831f0c5e18dc165812081770e0417480ba838314a415741bf943a2a420dbc0350f1905de60e8a3082bb0924679414d8ce219ec51f85a7036e0aec5fa413f806a1f72060c40d08ee0e3c200807107660de420983c301820fc2061c0031181006e14482a28007015c1ec800300360eec0a6813f17d6057406182fb1066209c0c3882f17ca271401d862d016a1414285807482bb04fc5f5880508de0c7c19682fb010e0ea46d4835b04de04842e98a31059a1644466413f85f60b0409f8be50512030c3178a43193e150c5a08804829b015c42d401b90fe2e4c196873b17d6))) (q (ReplayFast.packedGroup 6 0x18dc491861102de2374486408d8052002403a814d063e0cec237808d024e0642046c31f08de0cec04683fd02760ba418f846f002e026c240862d075609bc059892500ba0a5c47b409b8166242a046c0b3123901d600480070e0e00a4003800900ea21e40be8007000621bc014887500560ff443b848b090501d6003800310de02cc43b816f10e202f443d400980ea0234004846f155a2e2452183fb06061ca203ac075011b00a404d833b08de2ab427e8a2d011a2e243388c0904de0fec51f82e9146206e40a080b5033203b4033850e81430dbc1d6819081370024003800310ba0284556824f0cfa184446e885b10be033417c82d9078a026c43140a18006001c004885d02ce2ab433e861111ba217a04dc0090052001c0bb808f0142026c28783cd1406064c5c0836d01be0394187831309a207cc42d41778052001c5c6886506de289c213844f0c8a2ab2015c127081a00ac57c410d87fa0dbc213845107a5012e236804a806f049c5c28af9006e026c0868a030c19023619d81768013002418d84430e5101d600387048013002403a8007005205bc046812702ef2ab427e8671181228fc1748176832330ac09d8141099101d60148007032100260038229063605fc0018197067601d4475824f155a19c451f8a310372002446740758636110c03a41a386760c6c33b419f86762f94204862d08aa19dc4e2803b046630ac1de83bf008a130450d407582fe01d44734197800e08a40018a2709020fec5f288ad111a109c12784bf11462214137807115dd06460938af9011e28d4186830902de07cc55686710cfe06445c5888483232e2c443835f10f905be17c831482ab260c4ad81d5168d04562748b0680eb02cc0b740658a2a103a025c33d027500a601480b5009601d40328007022a071c2e28a3f179e1d7a032c029016a012c03a80cd02aa1ae46c68bcf00ca11742e94155809605520b1c98d1ab2258207fc46f00ca12041a2862f0b8e02160618d33127d01d60b1804b80ea1c5c025802901fe11bc05a833b0372174c51f8607010a19240a6c0031165021619d831d010a0d6a07fc04b0052033403a800710f6001c436846d0672283c35540758b52012a02dc159051d012e3788029016a016c237833b0372174c51f8a430c0e033440189b30095016e0038029019a03fa014c02900b61bc4014c029000e05540b186b908062e4c2d481e70692100c0038b9300460be4253867f00ea2c945bd855d0a0a053400a41639096206c001883502c30c842214155800e1fec08ac5a910e500a6014811502aa0c7400383bb02c2297c33b88be82c316a44584155900a093c4014115800e03fc08a8a5f10b104562d4886c81ff08643fb405d9b260eac1288aa4805309e41b382790806083c28a80b107e6003c1e184d7005100f60a0803c809b0be40b1819680030c7419d846f1a66044c2e285c703060b3c51f805d0c5e28c40dc8be504e6011400085e6802f0bac02640098cfe01142c985910982005c2fe800905a20a142df4017840a081c50d400985a217f41418154800316cc2dd8000800f001c00480170e4a235423c81610b5e2fc402b82650aba045407f857108da06ec1f085910d061a242e3861111ba071a07fc0070012005c39288d508f205842d7855d022a0afc0f7409985020bac2d0402b824e119426d84330aaa2bca004c099000e005c5c68d21146a0c2c1268309024e11941998009006e00ac24c8581086d026607f85a90131045600b872881ff005c38b4099802e1c0c55686710cfe0262070cad308c102661af80e080df19ac08d8194802f005c0378d810b5222d2037ca79002e001c1238d81104e206441e840301fe07ca00bc0071b06045453c8057048e01bc0c8834308da0c94140801711f2245c25386b31ace1aaa00bc34300ae005c04c8203128106464948191129d01be40f882f00de211a08ac19f06be1a0c5218115155a22da0cfca7900ae045400382471096246c0c88944822b11ac003824714f2015c05e82eb066e045446e817907da183c1e78ae2822b208c2b2883281ff023c07f40178686005a056c60911b901be1758564800f29e402b806f000e1cd439f875b0aca33dc0d8406f80de29e42d1805680df01bc003875e80df001c53c805719ee1d043128b350ead001e0ab806f14f2015c19180ad033e001c39f87350ece1d6c1a389b30406045430485ef0ea609fc1a68bc2815b29e402b819f000e1cfc39280ad0e69067e0378a791ab2015a037c06f000e1bea059c48b17c901be23d8a4b14f2015c00380b30e0611b403740b386720cf4419406f863204ec17586f880ab212c1af883c800f35f40598a79000e360c02b8055133225dc491894b022a262202ac05500de263202ac055017a242c52f8936817b0d7c51b88dc816729e402b800710a635f441f80b31b06213a059c35f0d12184446e884480ab24944bd8337002f0bac0d4400794f2015c02a8d33064617142e3867f0c1218bc0038be500ae005c0598a4b08d211fa00bcba5066a05845d38bad00ae23741ac80bd05d211b45af855d002e0664036866e8167237449c89b31219015653c8d831afa02cc4238055105d0646101833f013101be53c8d7d127e25b40378cc6821f09c4175835c800f000c003810f14f22f7c6c18d7d066a245c4a084b912dd043e02b8bf112b9) (q (ReplayFast.packedGroup 6 0x32c3288bdf1afa100c02380ed066a013c047850100ea0d54282807f0fc21dfc532817880ff00c401a8aa90d06171c0d2877b0eee02f43ba40758f7a1edc3df80bd0f6901ce31b86110c5e0c943db877101c21efa014c001006a08940188403019619446be86af028200a403983210f321e543d0810f0f3501ce3d887af0f5202643d34029806200d43de87dd0f5e270c3e984fd04e20da2011c1950332019c1114001800e050c000802900e2008c23780a9000e09ec081402b947e19fc0558bcf02962dea000c02900560304003809d00e20004011846f015201d4096899106f20e4c253801f147e016c60d8972805700a40118007013a01c403a812d06f20ddc1c88393055a088c00f854f03c615745ca853e80530004054802900e600ac21d804302c500ae00080a900fe008c0008073005601cc01480070152008c000846f090218bc17c827b0bba058a039c029000202a401180730876010c04283fb07fa0552042c477069211bc24080ff0cd218b405a850501ed01ce00080a900e601fe1fe845d142a2612039c023069200a4000846f0152001c24080ff0cd218bc05a85c7010a00de282827b08060054373402980520004011846f0152001c13d898707fa120431785c71486358c0cb8bf4805302a4011840308de11fc1a4862d0c5e28fc33f81b916f602d42828b090c9a0682000c0010286001a013c33b17ca069c0f640018046009c1fd833b01520c74003827b015a00040388028800300dc0038027015200041fe833b08de067405d8720800302a40bf80d3004e00dc03f80c300020ff44a34037804e0fec003827b015a027419d80a900e601c403a812d006e0ddc1c88393055a088c2a7857918da004c0a0855d14622bac2e98ad311a501ce003827b004e02a4039807f056e0cec18e846f07fa258c0d486ab094e174c30481b901b609240d885fc80ff02a418e817c80e711bc0bf80af08fd009e19d80a9063a11bc0bf8d930a061204316862f0c6e28fc2e38a430c2228c41d38a3301b60114079802700fe02bc124813b14ee01cc12b85fd0a8a15441638286815f0cec0bb8110815b0cec054831d08de0ba46c88b8702f1008e003827b000e050c0038317004621fc0548403113e2e4c1a380ad113202bc44482fb0bba2ad2057c113168e2654338867b113619fc30282d5084e225a056c007062e008c43f889f068e2e4c05484a70cfe16442ae80af056e02b444440af80e201d409680b906ee0e4444d82ad1a820daa056c007062e2e4c44f84030152225c1fe8481052a0d1c195862d0c5e19fc521859314ee2f34282854309e602bc2998d4313aa285c14e8146804702b40548007062e008c235846d060a010c6ac88908047001c18b80a9004601c4081c075162e358c55a40238776067401180c30206059c1fe871082071204090885c8047067401183fd032102b620d8007062e02a4081846b08da08a4021816f0d5222440d480ad1129040e0548007062e0eec099809d0902040c0388075025a0ddc1bc839107260ab400f854f0526016c0f1855d0376217419682a283770a546aa81e516be0d4c44a410387760c740d482b70c120d641ad8103037606dc1fe888a836f0c740d88147036d06ee1fe88a4836f17143388d35146506c614c829b18b104ce003862f02ee04840d4889109d2117409941a9800e171c5218d631466065e53b8491184506461dd831d09022694316862f0c6e171c3088a331a660d6444188a90532051a0c4c05d02fb060c03e89aa82ef0c8c3178d530c6d00a601482bb185505be45680c11151059e19c80ba8153001c13d80a9029b038c5cf4147868e2a82054c00704f60c5c2018143028e01c403a8367076202a427483b707220fac2998237045e124c1308d5d00b60d420a3c80b000e09ec18b8143102a20341fe88050fe60c7c02e4143880609ec0f4413f822e04d604e813482770cec23783191b260eac24082490c5e18dc2f78a430c22327c14d8bb681530ec405481d2821b00c409f40fd86962e0a072c4010311034e10a8006812f0a5404b4043852a010a04ec09d04c500d60bf8034814309dc2fc409b867a073a046c3390ced00f619f82d2806f0c7455540338066066a014c46f059a11fa011c6190ff900260898994800f002401e87310012001c01e887308de000c47f8029004600dc48a8b470cf6290c302848107f60c0c48d4023801200f40038873000623fc0148917016624540b78022807b0024003808d155a19c433f803d01420ff4387875908de026a050cb8908de1c3a01ecaad0cf6181401e847e81371d7c1a489ec811b00240148007011a00dc04d889908de2e241fe817d1305026e014808d006e00240038003155a13f433c867b0c361814086817d112e100c0aa8986811b00240a1407589d20ee201ec46b08de226a015c0fd132100260048717007a05f4046803d005201d4004802b013624742a58ac91212059c2b8869d076a2e8464b8b6909b9026e23783fd01a622e2046c03d063e05f403a833b08de00240148003005624040508902807b0c7c0148075067611bc004814d011a01c401e809b124610142a58ac916ae2434137834f01e100f603881270996064c174803c81370c7c03a846f0012053400b808d00e20cec04d82f9028e0662046c029001201d40a6846f011a247c1fe848101a6) (ReplayFast.packedGroup 6 0x3c19e80210662049c10482450086121452185490b16162413784f30a8626c411d4027800e0cc4024809f024e119400282090696016c09e804d04ee339a010c0270011005e0078005000e0a9c004809b00421c3a007c00908d6001400382a704120cc438a832501661d9c232812700921d7c04f801704ee1d5c1a5805b027a339c0264009800e00041604005806a00f40028029001e002402b873b0dea1d0419e817717c900f6014803c801f00d4002800f0052002436f403d801201fc36f4009806a0022013c0b30e45002601e8027000a015c0048325068e11b401486d70dca129c35581b7028e130c14f808a801300040138347000a015c0048bef02ee1bc2004c009004e0d1c0008007058211b400286fb094e19fc2c8835f0aba1d3c1a68ba902be0be402d80d701a20b8416b822306160c4c1e08d51005e315a004c001000e0b04002805701660c94013834708da002437f80bd094e1aac6aa8753028e16441a6815f07310026000800705821bec004875a807b0014014800f0dca02a4002800f0052009c02b80b30dd202f4371825b049e1b72013c0290e51006e01481c4800b00a400287048027001c160871506622f94059862f04be1c2c5218563024a0bec3868b5901121c3a002c01b0026001401380c30dea1d0436f803d14de1c9426385c4804f004c00d8005015e02a420d82b3004e1b5a00dc0070582004c00d80c30dea1d0423980430e72011656982f913e5010e2378ab4803700140098729000e0b040bf841b00360c94013808d0df5006e00382c108e605fc20d801b004f0cac1a2846f094e095c013401b8dee0cb400d402786560d1423784a7147e19fc68f8bcf0b2616445f2899703da054405b85090a0e157c31784f9015a121a009c0050026009c01a86de807b1d0415986de804f001c1988465024e06cc160846f0e8211cc39c82f900b6278c026805101562fa2009c0a90026001c0018073000e00d405781610db9004e00280350db6004c02f802188e60cc402481270e9e0be402d89e3009a01445f280ab0c59004e1988049013e1d7c010874d0546004c03082b680430cc4024809f024e04ec01e8bdd0eae016c4f1806b00990016022800501861cfc6ac86f4800b011400280970dfe1a4c0bf80070582009c3ad4005808a010c0028007012d00161a482c117ca0014316862f0c6e2eec6158021007614a4308814f0ac2157c12a80b3152208ac37d404388de07143818003065a010c5ce8be5183618bc0ff8756808b00c439280b90102011404bc0310e4a00d404b86e901661b82040c0c301661cfa022c04500be1d6a022c007066200c43928473069211bc5f284090c5a18bc3408bbb1856008401d8529085a290c04084ed008a053c2b0855f014e04941d1874f0d22051453140a78746029a05cc0310e4a02bc3b38741000e02cc5f2834506621d343178c2b024a290c0a9875714c602243af40af806a1bb200dc01b0df102b62e38323007e1214082407380e61b82054c0310e49003e0078006813702cc3ad4031806200740034085872a1d6a03fc2c1000d01ce203870a80bb07c4370400f80e6045c16e805d001e278a039c8a706ea0c3c19881ab13ba06ba02ec47b0246045c16e82d70a3901262328d76808f0c8c14a81d70bea0ad4154803e802b145410780cd002900f660d8153063207841758281007900e607180a50662229c074813f035500de13c8403041e033428a83f306ce189a014c029000204c2014c001006a01e401c87c3064a01740008035007200a408684730f9e00dc2378a8906f6129c3bb4039800200d401b8079005200c413c80390f9211cc18f87c1008e01d454e87a48073000401a80310f3a000401a8037005211bc023804900e600e423f4073805211bc18c8001006a067c13c8073153a01d614b82e9009501ce1a58b8b0422145406684030c9a09e428c8b090f5a10640fa84348093011c0148473006e00d4000816900fd011e0a18037800201e40148031006a011c01b87ef0f7e1f843e6824f016604ec3d887ed07fa03943f34037800200d40238029049601e4024810d0f861edc05983250fb600dc02ec4430f5100de2328001006a00c42c780e504ce1f6408f83fd026a00dc3344049808e00a4125800100f200c401a807300921f24127807d02761ebc5a383fd0fd203943f240498052092c0238073000200d403c846f034601243d2831f00ba067c1fe87c701ca1f12024c0290496011c0248073800200d4014803101861a5c3de8319016615243dd826f00e6110c3d140738806119400080a504ce163c08f809d01ca04d407582210f72014c1fe8a5907e5011e00080350f4200a4000846f006a011c3db8777042e09ec25384030a5211fc0b989e4808f0004014804700f200c401a87bd0ef620dc0c4405f863e0232023c00100f200a401a804700be1dcc18e808c80bf000401a8029008e0126192808c808f030c0398be4805300040248a790052011c0008049806a1e02023c001006a011c137827b04f208943cd8001006200d418c81fb0baa11ac02f80490595011e03a804680ff1e9c2d4877480eb32e40648001006200d410b820f0a2a100c1f986270eda16a401a87b109d2026a023c001006a011c112405f806200d40fd846b037a017c19c86ab08ba06dc58a4047864a000403c8031006a)))) (q (q (ReplayFast.packedGroup 6 0x14c425e804d018203cc6bf4029800a14c400480cb0caa034c14a80670082010c036806f048a0c7c01486070c1219fc2fe85c71486131401981c917ea2f545e68a7701ea041c251853700be01d42d584f7090d017e08c8507012207aa021c20300350106069805f00fe02dc02182ef04e20102036c06700de001400480670a62032c32a824500da0c7c01486091486327c2c584a3006614dc01486090b8e181c2f281cd01a60a545fb80a30a12141c32040a384b209c400d406d863e034c2fe860700de00a64d9802880cf360c0024065861234aa029c09d019609ec5ef8651062205ac0b882431976039a01bccd3065a02940d5811d026a03a4196809d163e06ac220805315890076035801d003500ce032804d049e0182014c073092e01d2011c40304f6008c01480ef006603c2011c09d02ba01b41b280e300ce01c4011802904f6100c01b8019065a111450882b909660af407e8411055a13942998195045a05641a840238052027423b80a30712031c0ae823101ca008a063c0290332028e014809d140601b405180e50252066a051c09d140601b40518b3c805300a406382fb029a0062014c02902ca063c0ad81d3018e2cf2014c029018f0bec072402981f6100c07780c7005203c40528193082a046c2338a5a81f702740ae841508ee15f42234023813a01b45018195013a05740368a0301c6008c2338105082a019c07d81dd07ba118c1f1857b0a65041604e815d082a01b450181dd07ae326a081c30b18f903fe1dd831f16a503f614682fb177903de1888d4b00750006000858681e700041d240e5800206d2070c0011ae5035e00088ae81a700046a640d18002328a067c00112f90326000878e818700043aa40c1800223ea05ec0010eb902ee0008956817300044b840b780022602059c0010ec902be00087ea815b00044bc40ab8002262a054c0011155029e000898e814300043ff409f8002223a04dc0011139026600087de812f0004482409380021f2a046c00112c902260008966810f00044af4085800225aa040c0010fa901fe00087f080f300043be40758002243a039c001123101be000879e80d70004474406580022082030c0011091017e000885680bb000441c405b80021c0202bc00111c9015600086ea809b0004418404b8002250a024c0011325011e0008768808b00044a84043800224aa01fc25d0d3209a201ec0011ac620e201dc3090bc1006600c8008806b000400c898f14f200040da8943062e00046be897112be2464043899280330064000801700623564472402b8056181a00cc001006200646c08d4d063a06d4328831714f205046b98017006a24ac2b28950806b000401a84fd074a2d4a01ac001124e02644874019800221a400b8003003200dc00340318002204a00cc31d00fa060c53b801917ea150c14f82a5006100a613d81d301e1009e198899f13c608e2010c56b0541007600088d9042623b200dc0011179005e00088d0802700043a54011800221a2007c00111b1002600088e0800f0004465400580021c9a001c8ed0003001453c800700f200240018005065a004413b8013002e0004534868306be217a000c017000e01e400780010ddd005e003800300f20014007827700260044004832d08e6010c53488088027001c0018a5700090046003800500060cb4013827714d2174c52b886b000e01e4004800118361d5a003c0290026005c004846b094e004400d80170e8a0cf4195800908d600140038277041219fc1af8b5f15521d0c2ae850506960be403a80fd04d235e4022870a803700443a640178022003c4034013802200d402e40118052005c00d8021003a11b4008847f0c5a18bc33f85c714de09b40094011803a11b423f862f0b8e004c00b801b003a11b423f862d0cfe0084007835f0eea0acc00887f8803b005c00d8021003a008400780350efd0086010800917ca18bc2e3803f14862b4c00c8a770a860a7c018c04713ad0086010800908d6003c23f862d0cfe0d7c4044021801211ac007884108fe18b431b867f0c22237402a401d803a06b200dc02108da00c400d847f074211b423f862f0b8e29bc372401b8062008400d8031001e00d43bb4031806200140038209004211b4007834b05f200f419e827708fe08cc01d862d0aba141414b80fd1af209a43f98045819e028201ec01700420be4002800708da003c23f862d04ee0a5c3fd815f025601ba010c027007a1bb43af80210d7a024a01ec027006300245f280450c5d009e007881480431bb41b88714803b1af4376401b8632003c02582f10ed9005e018872508d611fc00b801b067a05dc00780b3101d006e018872508d611fc31785c7001e021200bc00f0035004e01a800f00120b040c6400f806a003a008ca790009003e01486db000a001c0048209054e003c010803d067a00443858a570e1a158c158827700260fec65a80170e2500460108005000e0024007820906620074239804d0092163c013874304ee0bec2ac82b705460044636830f051a133c09c404d801200842398005000e0a9c007803d08d6015c52b804d0ea5015e2358749009b0c7c0cf403d8e8a1c3c52b84730e9d00860028007001e0024153874d0e2a1d7c52b833b02f61d5a00bc06517d9003e0078005000e0a9c0048017017a0084013870d000a001c00b8319052a) (q (ReplayFast.packedGroup 5 0x14066805503ee0fdc130800500ea0d2c28d80bf0b02100c01f84ad086e03140584055841e0012026c56b1ac1010e5bd86870bae01bc100806a807b003404d804901320154053403581320214053401d801a00440978016801f0074037800d0022003c004839f0005007600280350046007201ac005004612f4002800900da00f436080e0801b003403f82fb00690036001800500f601fc026803114f200a4174832b0122010c1ac86090b8e2fd4080808b0a86100c04680811566032c23d800d015a033c4ec8c750aa502361af808c808701ec05c804906be010a048c07f009a00c41958a7900520ba4344861106b2002203fc07f011b0034035407f800a01ec0268031065600d453c8075001e0024001835f0ac61a0c03f85dd00bd00d601a806f009a00c453c8029002e16f40044035809a001400680348113035c03d80d2810f0834129838a810b02ac2ec808680ff11c424e4073810e02ac04d80490132192c2e9842d0129013602681570009013600280750d6201fc026807313bd013617480050d62002400d804d000501fe53c805e80fb0c24594405f80be0022027c04f00f735f4002404f809e00142268006809f0044018800500ea0c74027802300de000c0c1807d17ea0e9c2c58181011e100c2798d1f15d203c411e807b0a0a12a4299404f800a00c418e80d706b218241f6817900ea358c279808f079e100c4f883cb05ee17d2025c0db0c12171c28b8a6f011100b604c804b010e08d40534027805a03e4027818b004e04da03dc5d3147e177430380dc80f311c4054402b805626ca03ac07500f2093c004407984f2001a03ac27b003501ce6be80d080db006c2b28006802b100c00a406784f6194a030c09f019216f4050405780de015c155801680bf03cc00d405d8716266c16f830b06fd016e2018b068083013c0204013802601ba02ac14915d1014e03d800100de2724009c00905e2005a000c00100f2024c08980ae80030004009805c809b0cf43c94047863e0ca40394045808a021c18e805c808b0c64191806080870034053402f83be2b9c01780f080830b0c03b403d803616a40184033813e2ba404240298052012c1a3804880530cf419c80448027042c046400d801a002418f80cb0caa00a4072806700de100c06980130066017405d82ef194a1e4c0bc83ed0c12025c04784f3007a0274075803b005e269a019c06700de003400480cb0caa00a406985bd05e20394201801314f21944076804d02d605c40e985650035004e0658651021203b2006cbad018602f403380550052004c02382ed0c6a02cc006805a805300140298029000a032c32a800901a6) (ReplayFast.packedGroup 4 0x3c1fb800905f2006a004c01f002e3524002800f0002123c13e8489002a021c033804f0011007e00f8001091e09f4007856b002e0054002840300ea14cc2c1805d095201f200fc00500ea003c000848f04fa005400b85050046146c00f839b004200f422c8b1f009d007e2448581009a021c032401b802e003400d8073014d006e02b8017801e0054002807505ee0f4400b801b00e201a4015801505ee0a2463b8005013a007c017837d082215ac0f1402f89d2005417b828918ee0cb40028403001a01d429984ff04a60b8c0fc8ad5177a0742015c005003601a40008015065a100c006827d0c52337c05a80370062013c0ff809b0b9e012200dc017002a001403a82f707a20a2463b8023002a0034020807700a20b8c2b7856b0559005e66e801505ee0a2463b8005080600941564015802a000400782f7000a100c00680090022001c00d802b0005005600080090112006c00b800700be00142018075005e01b44e8821b03e5000600a800508060004007804709ce1454066864d007e00841c14047800a01d4000805a802b0014000840300ea045400a403f800a100c03a857f0a65000600284bd000213cc00480031ade00343388011000a01d414b400185ee0be4174800509e600fc023837b0062000421c4047808e00240448bb2807f))) (q (q (ReplayFast.packedGroup 3 0x40c385710012141428d8abf0016006c0ba8a048037003c2b88015000a01d400d83130622082c173816d00b2074c560401b801e15c40008187000a01d42018015047e08ec06f80831641002e00a801700de004c0078063001a002c1988141006206140194009802e00040078571000a01d42018015003600240288a990a66352400f8331014a03dc08182e1004e06aa00fc0170002003c0c380d900a50026007857100120054002840300ea0b8c0ba816d03a6007c13085330076017200fc00f0ae21394692401b802a001403a84030012160c299802504c1002600782910ad6006c51285810011006601c80188037) (ReplayFast.packedGroup 2 0x4006802d0135001e00b8009001e002c00a8005014a006427980071b0a00d2003c0170012003c0378013000200340018007003a03fa00cc017002a0014201807501aa14ca007c015000a100c00c400b8a0a00240008029002e0034009806f007a000c003831f003a0d5c303867f008601e42c94009801e)) (q (ReplayFast.packedGroup 1 0x23c00380b500222f542e28a3f179e000a003c001000a100c03a80ee800300040148017001a0024007801300de001c01880450016012c030400b801e) (ReplayFast.packedGroup 0 0x2a001403a8403000203c400680a50062))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21743 : (runProg 6 (evenMask 217) (s21743,get4 s21743 0) p21743).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h8 h16 h20 h38 h44 h46 h56 h62 h64 h80 h84 h102 h103 h108 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R (R (R (R Z6321 u16 16) u44 44) u80 80) u108 108)
  have u77 := (R (R (R (R Z6322 u16 16) u44 44) u80 80) u108 108)
  have u125 := (R (R (R (R Z6324 u16 16) u44 44) u80 80) u108 108)
  have u128 := (R (R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80) u108 108)
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have u96 := (R u128 (R u124 (R u120 Z3308 120) 124) 128)
  have good : Claims4 f s21743 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5072 u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z988,(R (R (R (R Z7469 u16 16) u44 44) u80 80) u108 108),Z988,Z988⟩,(R u103 Z2063 103),Z3595⟩,⟨⟨(R u1 Z207 1),Z5225,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u29 Z1255 29),(R (R (R Z2459 u16 16) u46 46) u64 64),Z3881⟩,⟨⟨Z459,Z5433,Z459,Z459⟩,(R u29 Z1469 29),(R u120 Z2773 120),(R (R Z4763 u8 8) u112 112)⟩,⟨⟨Z568,(R (R Z5701 u112 112) u127 127),Z568,Z568⟩,(R Z1760 u102 102),(R u128 (R u124 Z3091 124) 128),(R (R Z4921 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5097 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1114,(R (R Z7741 u44 44) u108 108),Z1114,Z1114⟩,(R (R Z2157 u44 44) u46 46),Z3716⟩,⟨⟨Z284,Z5270,Z284,Z284⟩,Z1321,(R u49 Z2526 49),(R (R Z4126 u20 20) u84 84)⟩,⟨⟨Z495,(R Z5472 u127 127),Z495,Z495⟩,(R u29 Z1505 29),(R u128 (R u120 Z2875 120) 128),(R (R (R Z4789 u8 8) u20 20) u84 84)⟩,⟨⟨(R (R (R Z693 u13 13) u16 16) u46 46),(R (R Z6822 u44 44) u108 108),(R (R (R Z693 u13 13) u16 16) u46 46),(R (R (R Z693 u13 13) u16 16) u46 46)⟩,Z1821,Z3327,(R (R (R Z4951 u20 20) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5137 u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1146,Z2235,Z3774⟩,⟨⟨(R u103 Z330 103),(R (R Z5327 u20 20) u84 84),(R u103 Z330 103),(R u103 Z330 103)⟩,Z1358,(R u49 Z2586 49),(R (R (R Z4295 u20 20) u84 84) u112 112)⟩,⟨⟨Z512,(R Z5536 u96 96),Z512,Z512⟩,(R u29 Z1565 29),(R Z2942 u125 125),(R (R Z4825 u8 8) u127 127)⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z7099,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,(R u109 (R u103 Z1911 103) 109),Z3433,Z4979⟩⟩,⟨⟨⟨Z139,(R (R (R Z5197 u20 20) u84 84) u96 96),Z139,Z139⟩,Z1186,(R u109 Z2322 109),Z3852⟩,⟨⟨Z382,(R (R (R (R Z5368 u20 20) u84 84) u96 96) u112 112),Z382,Z382⟩,Z1409,(R (R (R Z2653 u20 20) u56 56) u60 60),(R Z4738 u8 8)⟩,⟨⟨Z545,(R (R Z5607 u96 96) u127 127),Z545,Z545⟩,(R u49 (R u1 Z1675 1) 49),Z3016,(R Z4861 u8 8)⟩,⟨⟨(R Z931 u84 84),(R (R Z7424 u16 16) u80 80),(R Z931 u84 84),(R Z931 u84 84)⟩,(R u103 Z2013 103),Z3506,(R (R Z5011 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5076 u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1070 93),Z7490,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u45 Z2084 45),Z3615⟩,⟨⟨(R u65 Z232 65),(R Z5236 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u93 Z1281 93),(R u113 Z2508 113),Z3886⟩,⟨⟨Z471,Z5444,Z471,Z471⟩,(R u93 Z1484 93),Z2805,(R Z4770 u8 8)⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z5732 u96 96),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,Z1785,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R Z4926 u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5104 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1122,(R (R Z7797 u44 44) u108 108),Z1122,Z1122⟩,Z2171,Z3735⟩,⟨⟨Z294,(R Z5297 u127 127),Z294,Z294⟩,Z1328,(R u113 Z2552 113),(R Z4234 u112 112)⟩,⟨⟨Z499,(R Z5498 u127 127),Z499,Z499⟩,(R u62 (R u29 Z1509 29) 62),(R u128 (R u120 Z2881 120) 128),(R (R (R (R Z4798 u8 8) u20 20) u84 84) u127 127)⟩,⟨⟨Z715,(R (R Z6856 u44 44) u108 108),Z715,Z715⟩,Z1830,Z3339,(R Z4955 u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5143 u96 96) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1151,(R Z2239 u108 108),Z3800⟩,⟨⟨Z334,(R (R Z5334 u20 20) u84 84),Z334,Z334⟩,Z1364,(R u49 Z2591 49),Z4374⟩,⟨⟨Z519,(R Z5550 u127 127),Z519,Z519⟩,(R u29 Z1569 29),(R u62 Z2964 62),(R Z4831 u8 8)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z7191 u16 16) u80 80),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u38 Z1934 38),Z3454,Z4985⟩⟩,⟨⟨⟨Z174,(R (R (R Z5203 u20 20) u84 84) u112 112),Z174,Z174⟩,Z1198,Z2382,Z3857⟩,⟨⟨(R Z401 u80 80),(R (R (R Z5403 u20 20) u84 84) u112 112),(R Z401 u80 80),(R Z401 u80 80)⟩,Z1413,(R u124 (R u120 Z2671 120) 124),(R Z4744 u8 8)⟩,⟨⟨Z550,(R Z5642 u127 127),Z550,Z550⟩,(R u113 (R u65 Z1701 65) 113),(R u124 Z3028 124),(R (R (R Z4897 u8 8) u112 112) u127 127)⟩,⟨⟨Z936,(R (R Z7428 u16 16) u80 80),Z936,Z936⟩,(R u103 Z2021 103),Z3546,Z5036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5082 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1083 93),(R (R Z7605 u44 44) u108 108),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u109 Z2116 109),Z3619⟩,⟨⟨(R u38 Z256 38),(R Z5246 u127 127),(R u38 Z256 38),(R u38 Z256 38)⟩,(R u93 Z1293 93),(R u113 Z2513 113),(R (R Z4005 u8 8) u96 96)⟩,⟨⟨Z477,(R Z5453 u127 127),Z477,Z477⟩,(R u93 Z1490 93),(R u120 (R u103 Z2819 103) 120),(R Z4774 u8 8)⟩,⟨⟨(R Z612 u80 80),(R (R Z5742 u96 96) u127 127),(R Z612 u80 80),(R Z612 u80 80)⟩,(R u103 Z1797 103),(R (R Z3234 u61 61) u64 64),(R Z4936 u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5110 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1133,(R Z2183 u108 108),Z3760⟩,⟨⟨(R Z298 u102 102),(R (R Z5313 u20 20) u84 84),(R Z298 u102 102),(R Z298 u102 102)⟩,Z1344,(R u113 Z2556 113),(R (R Z4258 u20 20) u84 84)⟩,⟨⟨Z503,(R Z5520 u127 127),Z503,Z503⟩,(R u93 Z1534 93),(R u128 (R u120 Z2886 120) 128),(R (R Z4802 u8 8) u96 96)⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R (R Z6994 u44 44) u108 108),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,(R Z1865 u108 108),Z3359,(R Z4965 u127 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5173 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1158,(R u45 Z2303 45),Z3823⟩,⟨⟨(R u103 Z341 103),(R (R (R Z5347 u20 20) u84 84) u112 112),(R u103 Z341 103),(R u103 Z341 103)⟩,Z1376,(R u113 Z2614 113),(R Z4465 u127 127)⟩,⟨⟨Z530,(R (R Z5580 u112 112) u127 127),Z530,Z530⟩,(R (R Z1604 u96 96) u127 127),(R u124 Z2976 124),(R Z4839 u8 8)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z7399 u16 16) u80 80),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u38 Z1943 38),Z3460,Z4992⟩⟩,⟨⟨⟨Z185,Z5210,Z185,Z185⟩,Z1203,(R u45 Z2394 45),Z3873⟩,⟨⟨(R Z405 u80 80),Z5419,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1425,(R Z2731 u125 125),(R (R (R Z4752 u8 8) u20 20) u84 84)⟩,⟨⟨Z556,(R (R Z5658 u96 96) u112 112),Z556,Z556⟩,(R u38 Z1729 38),(R u124 Z3035 124),Z4907⟩,⟨⟨(R Z959 u20 20),(R (R Z7436 u16 16) u80 80),(R Z959 u20 20),(R Z959 u20 20)⟩,(R u103 Z2025 103),Z3560,(R (R Z5050 u112 112) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5090,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1099,(R (R Z7667 u44 44) u108 108),Z1099,Z1099⟩,Z2133,Z3651⟩,⟨⟨(R u38 Z267 38),(R Z5261 u96 96),(R u38 Z267 38),(R u38 Z267 38)⟩,Z1310,(R u113 Z2521 113),Z4098⟩,⟨⟨Z488,(R (R Z5459 u96 96) u112 112),Z488,Z488⟩,(R u29 Z1501 29),(R u103 Z2832 103),(R (R (R Z4785 u8 8) u20 20) u84 84)⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z5842 u127 127),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,(R u103 Z1809 103),Z3321,(R (R Z4940 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5122 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1142,(R Z2188 u108 108),Z3765⟩,⟨⟨Z317,(R (R Z5320 u20 20) u84 84),Z317,Z317⟩,Z1354,(R u49 Z2576 49),(R (R (R Z4272 u20 20) u84 84) u96 96)⟩,⟨⟨Z507,Z5526,Z507,Z507⟩,(R u29 Z1555 29),(R u49 Z2908 49),(R Z4814 u8 8)⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z7070 u16 16) u80 80),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,(R Z1870 u108 108),Z3417,Z4969⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5193 u20 20) u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1170,(R u109 Z2314 109),Z3843⟩,⟨⟨(R u103 Z345 103),(R (R (R Z5358 u20 20) u84 84) u112 112),(R u103 Z345 103),(R u103 Z345 103)⟩,Z1400,Z2626,(R Z4734 u8 8)⟩,⟨⟨Z541,(R Z5597 u127 127),Z541,Z541⟩,(R (R Z1629 u16 16) u64 64),(R u124 Z2988 124),(R (R Z4849 u8 8) u96 96)⟩,⟨⟨(R Z907 u20 20),(R (R Z7411 u16 16) u80 80),(R Z907 u20 20),(R Z907 u20 20)⟩,(R u103 Z2007 103),Z3467,(R Z5002 u96 96)⟩⟩,⟨⟨⟨(R Z192 u84 84),Z5216,(R Z192 u84 84),(R Z192 u84 84)⟩,(R u120 Z1237 120),(R u109 Z2421 109),Z3877⟩,⟨⟨(R u65 Z434 65),Z5425,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u124 Z1449 124),(R u62 (R u38 Z2751 38) 62),(R Z4756 u8 8)⟩,⟨⟨Z560,(R Z5688 u112 112),Z560,Z560⟩,Z1753,(R u124 Z3082 124),Z4911⟩,⟨⟨(R Z983 u84 84),(R (R (R (R Z7454 u16 16) u44 44) u80 80) u108 108),(R Z983 u84 84),(R Z983 u84 84)⟩,(R u103 Z2029 103),Z3575,Z5061⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5073 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u29 Z1044 29),(R (R (R (R Z7470 u16 16) u44 44) u80 80) u108 108),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u120 (R u103 Z2066 103) 120),Z3596⟩,⟨⟨(R u65 Z221 65),Z5228,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u29 Z1260 29),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3882⟩,⟨⟨Z460,Z5436,Z460,Z460⟩,(R u29 Z1473 29),(R (R Z2785 u102 102) u126 126),(R (R Z4767 u8 8) u127 127)⟩,⟨⟨Z579,(R Z5710 u96 96),Z579,Z579⟩,(R Z1761 u102 102),(R u128 (R u124 Z3096 124) 128),Z4922⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5101 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1117,(R (R Z7748 u44 44) u108 108),Z1117,Z1117⟩,(R (R Z2158 u44 44) u46 46),Z3719⟩,⟨⟨Z285,Z5271,Z285,Z285⟩,Z1322,(R u49 Z2527 49),(R (R Z4189 u20 20) u84 84)⟩,⟨⟨Z496,Z5488,Z496,Z496⟩,(R u29 Z1506 29),(R u128 (R u120 Z2877 120) 128),(R (R (R Z4792 u8 8) u20 20) u84 84)⟩,⟨⟨(R (R (R Z694 u13 13) u16 16) u46 46),(R (R Z6832 u44 44) u108 108),(R (R (R Z694 u13 13) u16 16) u46 46),(R (R (R Z694 u13 13) u16 16) u46 46)⟩,Z1822,Z3331,Z4952⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5138 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1147,(R Z2236 u108 108),Z3793⟩,⟨⟨Z331,(R (R Z5328 u20 20) u84 84),Z331,Z331⟩,Z1359,(R u49 Z2587 49),(R (R (R Z4310 u20 20) u84 84) u127 127)⟩,⟨⟨Z513,(R (R Z5537 u96 96) u112 112),Z513,Z513⟩,(R u29 Z1566 29),Z2946,(R Z4826 u8 8)⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R Z7111 u44 44) u108 108),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,(R u109 (R u103 Z1912 103) 109),Z3434,(R Z4980 u96 96)⟩⟩,⟨⟨⟨Z141,(R (R Z5198 u20 20) u84 84),Z141,Z141⟩,Z1195,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3853⟩,⟨⟨Z385,(R (R (R (R Z5372 u20 20) u84 84) u96 96) u127 127),Z385,Z385⟩,Z1410,(R (R (R Z2654 u20 20) u56 56) u60 60),(R Z4739 u8 8)⟩,⟨⟨Z546,(R Z5616 u127 127),Z546,Z546⟩,(R u49 (R u1 Z1678 1) 49),Z3018,(R (R Z4867 u8 8) u127 127)⟩,⟨⟨(R Z932 u84 84),(R (R Z7425 u16 16) u80 80),(R Z932 u84 84),(R Z932 u84 84)⟩,(R u103 Z2015 103),Z3531,Z5014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5077 u20 20) u84 84) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1076 93),Z7497,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u45 Z2095 45),Z3616⟩,⟨⟨(R u65 Z233 65),Z5237,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u93 Z1286 93),(R u113 Z2509 113),(R (R (R Z3986 u8 8) u20 20) u84 84)⟩,⟨⟨Z472,Z5447,Z472,Z472⟩,(R u93 Z1485 93),(R (R Z2810 u39 39) u56 56),(R Z4771 u8 8)⟩,⟨⟨Z593,(R (R Z5733 u96 96) u112 112),Z593,Z593⟩,(R Z1786 u39 39),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),Z4927⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5105,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1127,(R (R Z7798 u44 44) u108 108),Z1127,Z1127⟩,Z2179,Z3756⟩,⟨⟨(R Z295 u102 102),(R Z5298 u112 112),(R Z295 u102 102),(R Z295 u102 102)⟩,Z1330,(R u113 Z2553 113),(R Z4250 u127 127)⟩,⟨⟨Z500,(R (R Z5502 u112 112) u127 127),Z500,Z500⟩,(R u62 (R u29 Z1510 29) 62),(R u120 Z2882 120),(R Z4799 u8 8)⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R (R Z6863 u44 44) u108 108),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,Z1831,Z3340,Z4956⟩⟩,⟨⟨⟨Z113,(R (R Z5147 u96 96) u127 127),Z113,Z113⟩,Z1152,(R Z2240 u108 108),Z3820⟩,⟨⟨(R u103 Z335 103),(R (R (R Z5335 u20 20) u84 84) u112 112),(R u103 Z335 103),(R u103 Z335 103)⟩,Z1369,(R u113 Z2604 113),(R Z4377 u96 96)⟩,⟨⟨Z522,Z5566,Z522,Z522⟩,(R u93 Z1590 93),(R u62 Z2965 62),(R (R Z4833 u8 8) u112 112)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R (R Z7195 u16 16) u44 44) u80 80) u108 108),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u38 Z1936 38),Z3455,(R Z4986 u112 112)⟩⟩,⟨⟨⟨Z176,(R (R (R Z5207 u20 20) u84 84) u127 127),Z176,Z176⟩,Z1199,(R u45 Z2383 45),Z3861⟩,⟨⟨Z402,(R (R (R Z5407 u20 20) u84 84) u127 127),Z402,Z402⟩,Z1414,(R u49 Z2682 49),(R (R Z4746 u8 8) u112 112)⟩,⟨⟨Z551,(R (R Z5646 u112 112) u127 127),Z551,Z551⟩,(R u113 (R u65 Z1704 65) 113),(R u124 Z3029 124),Z4904⟩,⟨⟨Z953,(R (R Z7430 u16 16) u80 80),Z953,Z953⟩,(R u103 Z2022 103),Z3553,(R Z5037 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5083 u20 20) u84 84) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1091,(R (R Z7614 u44 44) u108 108),Z1091,Z1091⟩,(R u109 Z2121 109),Z3620⟩,⟨⟨Z264,(R Z5247 u96 96),Z264,Z264⟩,(R u93 Z1299 93),(R u113 Z2515 113),(R Z4021 u8 8)⟩,⟨⟨Z478,(R Z5454 u96 96),Z478,Z478⟩,(R u93 Z1493 93),(R u120 Z2820 120),(R Z4777 u8 8)⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R (R Z5746 u96 96) u112 112) u127 127),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,(R u103 Z1798 103),(R (R Z3235 u61 61) u64 64),(R (R Z4937 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5114 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1139,(R Z2184 u108 108),Z3762⟩,⟨⟨(R Z299 u102 102),(R (R Z5314 u20 20) u84 84),(R Z299 u102 102),(R Z299 u102 102)⟩,Z1347,(R u113 Z2557 113),(R (R Z4262 u20 20) u84 84)⟩,⟨⟨Z504,(R Z5521 u96 96),Z504,Z504⟩,(R (R Z1552 u96 96) u126 126),(R u120 Z2889 120),(R Z4803 u8 8)⟩,⟨⟨(R Z722 u77 77),(R (R Z7009 u44 44) u108 108),(R Z722 u77 77),(R Z722 u77 77)⟩,(R Z1866 u108 108),Z3382,Z4966⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5177 u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1161,(R u45 Z2306 45),Z3825⟩,⟨⟨(R u103 Z342 103),(R (R (R Z5351 u20 20) u84 84) u127 127),(R u103 Z342 103),(R u103 Z342 103)⟩,Z1381,(R u113 Z2615 113),(R Z4529 u96 96)⟩,⟨⟨Z531,(R Z5587 u96 96),Z531,Z531⟩,Z1611,Z2982,(R Z4842 u8 8)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z7400 u16 16) u80 80),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R (R u38 Z1945 38) u46 46),Z3462,Z4996⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z5211 u96 96),(R Z188 u84 84),(R Z188 u84 84)⟩,(R (R (R Z1224 u8 8) u20 20) u56 56),(R u45 Z2395 45),Z3874⟩,⟨⟨(R u1 Z408 1),(R Z5420 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1437 u20 20) u60 60),Z2734,(R Z4753 u8 8)⟩,⟨⟨Z557,(R (R Z5662 u96 96) u127 127),Z557,Z557⟩,(R u38 Z1730 38),Z3041,Z4908⟩,⟨⟨(R Z960 u20 20),(R (R (R (R Z7437 u16 16) u44 44) u80 80) u108 108),(R Z960 u20 20),(R Z960 u20 20)⟩,(R u103 Z2026 103),Z3561,(R (R Z5057 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5091 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1101,(R (R Z7669 u44 44) u108 108),Z1101,Z1101⟩,Z2136,Z3675⟩,⟨⟨Z275,(R Z5262 u96 96),Z275,Z275⟩,Z1311,Z2522,(R Z4117 u127 127)⟩,⟨⟨Z489,(R (R Z5463 u96 96) u127 127),Z489,Z489⟩,(R u29 Z1502 29),(R u128 (R u120 Z2868 120) 128),(R (R (R Z4786 u8 8) u20 20) u84 84)⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z6781 u16 16) u80 80),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,Z1815,Z3323,(R (R (R Z4941 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5126 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1143,Z2189,Z3767⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z5321 u20 20) u84 84),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,Z1355,(R u49 Z2577 49),(R (R Z4276 u20 20) u84 84)⟩,⟨⟨Z508,(R Z5531 u127 127),Z508,Z508⟩,(R u29 Z1556 29),(R u113 Z2921 113),(R (R Z4815 u8 8) u96 96)⟩,⟨⟨Z767,(R (R Z7074 u16 16) u80 80),Z767,Z767⟩,Z1871,Z3422,Z4972⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5194 u20 20) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1177,(R u109 Z2315 109),Z3847⟩,⟨⟨(R u103 Z346 103),(R (R (R Z5362 u20 20) u84 84) u127 127),(R u103 Z346 103),(R u103 Z346 103)⟩,Z1406,(R (R Z2649 u56 56) u60 60),(R (R (R Z4735 u8 8) u20 20) u84 84)⟩,⟨⟨Z542,(R Z5598 u96 96),Z542,Z542⟩,(R (R Z1630 u16 16) u64 64),(R Z2997 u126 126),(R (R Z4852 u8 8) u96 96)⟩,⟨⟨Z926,(R (R Z7415 u16 16) u80 80),Z926,Z926⟩,(R u103 Z2008 103),Z3489,(R Z5005 u96 96)⟩⟩,⟨⟨⟨(R Z193 u84 84),(R Z5221 u127 127),(R Z193 u84 84),(R Z193 u84 84)⟩,(R u120 Z1243 120),(R u109 (R u103 Z2423 103) 109),Z3878⟩,⟨⟨(R u65 Z441 65),(R Z5426 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u124 Z1455 124),(R u62 Z2752 62),(R (R Z4757 u8 8) u96 96)⟩,⟨⟨Z562,(R Z5692 u127 127),Z562,Z562⟩,Z1754,(R u128 (R u124 Z3083 124) 128),Z4915⟩,⟨⟨(R Z984 u84 84),(R (R (R (R Z7461 u16 16) u44 44) u80 80) u108 108),(R Z984 u84 84),(R Z984 u84 84)⟩,Z2030,Z3582,(R Z5062 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5074 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 Z1050 29),(R (R (R (R Z7471 u16 16) u44 44) u80 80) u108 108),(R u29 Z1050 29),(R u29 Z1050 29)⟩,(R u120 Z2075 120),Z3613⟩,⟨⟨(R u65 Z226 65),Z5229,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u29 Z1261 29),(R u49 Z2490 49),Z3883⟩,⟨⟨Z465,(R Z5438 u112 112),Z465,Z465⟩,(R u29 Z1474 29),Z2787,(R (R (R Z4768 u8 8) u20 20) u84 84)⟩,⟨⟨(R Z586 u16 16),(R Z5711 u96 96),(R Z586 u16 16),(R Z586 u16 16)⟩,(R Z1763 u102 102),(R u124 (R Z3102 u108 108) 124),Z4923⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5102,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1119,(R (R Z7749 u44 44) u108 108),Z1119,Z1119⟩,(R (R Z2159 u44 44) u46 46),Z3722⟩,⟨⟨Z287,(R Z5276 u127 127),Z287,Z287⟩,Z1323,(R u49 Z2530 49),(R (R Z4190 u20 20) u84 84)⟩,⟨⟨Z497,(R Z5493 u127 127),Z497,Z497⟩,(R u62 (R u29 Z1507 29) 62),(R u120 Z2878 120),(R (R (R Z4793 u8 8) u20 20) u84 84)⟩,⟨⟨(R (R (R Z695 u13 13) u16 16) u46 46),(R (R Z6841 u44 44) u108 108),(R (R (R Z695 u13 13) u16 16) u46 46),(R (R (R Z695 u13 13) u16 16) u46 46)⟩,Z1825,Z3333,Z4953⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5141 u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1148,(R Z2237 u108 108),Z3794⟩,⟨⟨Z332,(R (R (R Z5329 u20 20) u84 84) u96 96),Z332,Z332⟩,Z1360,(R u49 Z2588 49),(R (R (R Z4311 u20 20) u84 84) u127 127)⟩,⟨⟨Z517,(R (R Z5541 u96 96) u127 127),Z517,Z517⟩,(R u29 Z1567 29),(R u62 Z2952 62),(R (R Z4827 u8 8) u96 96)⟩,⟨⟨(R Z776 u77 77),(R (R Z7121 u44 44) u108 108),(R Z776 u77 77),(R Z776 u77 77)⟩,(R u38 Z1925 38),Z3451,Z4981⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z5201 u20 20) u84 84),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,Z1196,(R u109 Z2362 109),Z3854⟩,⟨⟨Z391,(R (R (R Z5398 u20 20) u84 84) u112 112),Z391,Z391⟩,Z1411,(R u124 (R u120 Z2659 120) 124),(R (R Z4740 u8 8) u96 96)⟩,⟨⟨Z547,(R Z5633 u112 112),Z547,Z547⟩,(R u49 (R u1 Z1679 1) 49),(R Z3021 u60 60),(R (R Z4884 u8 8) u112 112)⟩,⟨⟨(R Z933 u84 84),(R (R Z7426 u16 16) u80 80),(R Z933 u84 84),(R Z933 u84 84)⟩,(R u103 Z2016 103),Z3536,Z5015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5078 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1077 93),(R (R Z7571 u44 44) u108 108),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u109 Z2110 109),Z3617⟩,⟨⟨(R Z244 u77 77),Z5241,(R Z244 u77 77),(R Z244 u77 77)⟩,(R u93 Z1287 93),(R u113 Z2510 113),(R (R (R Z3988 u8 8) u20 20) u84 84)⟩,⟨⟨Z475,Z5448,Z475,Z475⟩,(R u93 Z1486 93),(R u120 (R u103 Z2816 103) 120),(R Z4772 u8 8)⟩,⟨⟨Z594,(R (R Z5737 u96 96) u127 127),Z594,Z594⟩,(R Z1788 u39 39),(R u62 (R (R Z3183 u46 46) u61 61) 62),Z4931⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5108,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1128,(R (R Z7799 u44 44) u108 108),Z1128,Z1128⟩,Z2180,Z3758⟩,⟨⟨(R Z296 u102 102),(R Z5302 u127 127),(R Z296 u102 102),(R Z296 u102 102)⟩,Z1335,(R u113 Z2554 113),(R (R Z4253 u20 20) u84 84)⟩,⟨⟨Z501,Z5509,Z501,Z501⟩,(R u93 Z1531 93),(R u128 (R u120 Z2883 120) 128),(R Z4800 u8 8)⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R (R Z6934 u16 16) u80 80),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,Z1834,Z3351,Z4959⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5156 u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1154,Z2241,Z3821⟩,⟨⟨(R u103 Z336 103),(R (R (R Z5339 u20 20) u84 84) u127 127),(R u103 Z336 103),(R u103 Z336 103)⟩,Z1370,(R u113 Z2605 113),(R Z4402 u112 112)⟩,⟨⟨Z524,(R Z5571 u127 127),Z524,Z524⟩,(R u93 Z1591 93),(R Z2970 u60 60),(R (R Z4837 u8 8) u127 127)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R (R Z7300 u16 16) u44 44) u80 80) u108 108),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u38 Z1937 38),Z3456,(R Z4990 u127 127)⟩⟩,⟨⟨⟨Z178,Z5208,Z178,Z178⟩,Z1200,(R u45 Z2385 45),Z3866⟩,⟨⟨(R Z403 u80 80),(R (R (R (R Z5411 u20 20) u84 84) u112 112) u127 127),(R Z403 u80 80),(R Z403 u80 80)⟩,Z1416,(R u49 Z2693 49),(R (R Z4750 u8 8) u127 127)⟩,⟨⟨Z554,(R Z5656 u96 96),Z554,Z554⟩,(R u113 (R u65 Z1705 65) 113),(R u124 Z3033 124),(R (R Z4905 u20 20) u84 84)⟩,⟨⟨Z954,(R (R Z7431 u16 16) u80 80),Z954,Z954⟩,(R u103 Z2023 103),Z3555,(R Z5041 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5087 u20 20) u84 84) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1095,(R (R Z7645 u44 44) u108 108),Z1095,Z1095⟩,(R u109 Z2122 109),Z3639⟩,⟨⟨(R u38 Z265 38),(R Z5257 u127 127),(R u38 Z265 38),(R u38 Z265 38)⟩,Z1307,(R u113 Z2516 113),Z4054⟩,⟨⟨Z483,(R Z5457 u96 96),Z483,Z483⟩,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R u120 (R u103 Z2823 103) 120),(R (R Z4783 u8 8) u127 127)⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z5773 u127 127),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,Z1800,Z3317,(R (R Z4938 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5116 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1140,(R Z2185 u108 108),Z3763⟩,⟨⟨Z300,(R (R Z5315 u20 20) u84 84),Z300,Z300⟩,Z1348,(R u113 Z2558 113),(R (R Z4266 u20 20) u84 84)⟩,⟨⟨Z505,Z5522,Z505,Z505⟩,Z1553,(R u49 Z2895 49),(R Z4806 u8 8)⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z7017 u44 44) u108 108),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,(R Z1868 u108 108),Z3385,Z4967⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5182 u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1164,(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),Z3830⟩,⟨⟨Z343,(R (R (R Z5352 u20 20) u84 84) u96 96),Z343,Z343⟩,Z1383,(R u113 Z2616 113),(R Z4690 u127 127)⟩,⟨⟨Z536,Z5588,Z536,Z536⟩,(R Z1627 u16 16),(R u124 Z2986 124),(R (R Z4844 u8 8) u112 112)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z7403 u16 16) u80 80),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R (R u38 Z1948 38) u46 46),Z3463,(R Z4997 u112 112)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z5212,(R Z190 u84 84),(R Z190 u84 84)⟩,Z1230,(R u45 Z2398 45),Z3875⟩,⟨⟨(R u1 Z414 1),Z5421,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1442,(R u62 (R u38 Z2742 38) 62),(R Z4754 u8 8)⟩,⟨⟨Z558,(R Z5671 u127 127),Z558,Z558⟩,Z1736,(R Z3051 u127 127),Z4909⟩,⟨⟨Z979,(R (R (R (R Z7446 u16 16) u44 44) u80 80) u108 108),Z979,Z979⟩,(R u103 Z2027 103),Z3566,Z5058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5092,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1105,(R (R Z7714 u44 44) u108 108),Z1105,Z1105⟩,Z2146,Z3708⟩,⟨⟨Z276,(R (R Z5263 u96 96) u112 112),Z276,Z276⟩,Z1316,(R u49 Z2523 49),(R Z4118 u127 127)⟩,⟨⟨Z491,Z5466,Z491,Z491⟩,(R u29 Z1503 29),(R u128 (R u120 Z2871 120) 128),(R (R (R Z4787 u8 8) u20 20) u84 84)⟩,⟨⟨Z671,(R (R Z6785 u16 16) u80 80),Z671,Z671⟩,Z1818,Z3325,(R (R Z4946 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5127 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1144,(R Z2211 u44 44),Z3771⟩,⟨⟨Z328,(R (R (R Z5322 u20 20) u84 84) u112 112),Z328,Z328⟩,Z1356,(R u49 Z2578 49),(R (R Z4286 u20 20) u84 84)⟩,⟨⟨Z509,(R Z5532 u96 96),Z509,Z509⟩,(R u29 Z1557 29),(R u113 Z2927 113),(R Z4816 u8 8)⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R (R (R (R Z7075 u16 16) u44 44) u80 80) u108 108),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,(R u45 (R u38 Z1879 38) 45),Z3424,Z4973⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5195 u20 20) u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1180,(R u109 Z2318 109),Z3848⟩,⟨⟨Z347,(R (R (R Z5363 u20 20) u84 84) u96 96),Z347,Z347⟩,Z1407,(R (R Z2651 u20 20) u56 56),(R Z4736 u8 8)⟩,⟨⟨Z543,(R Z5602 u96 96),Z543,Z543⟩,(R (R Z1631 u16 16) u64 64),Z2999,(R (R (R Z4854 u8 8) u96 96) u112 112)⟩,⟨⟨Z927,(R (R (R (R Z7416 u16 16) u44 44) u80 80) u108 108),Z927,Z927⟩,(R u103 Z2010 103),Z3498,(R Z5006 u96 96)⟩⟩,⟨⟨⟨Z194,Z5223,Z194,Z194⟩,(R (R Z1248 u84 84) u96 96),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3879⟩,⟨⟨(R u65 Z447 65),(R Z5430 u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1460 u84 84) u96 96),(R u62 (R u38 Z2754 38) 62),(R Z4758 u8 8)⟩,⟨⟨Z564,(R Z5693 u112 112),Z564,Z564⟩,Z1758,(R u128 (R u124 Z3085 124) 128),(R Z4916 u112 112)⟩,⟨⟨(R Z985 u84 84),(R (R Z7462 u16 16) u80 80),(R Z985 u84 84),(R Z985 u84 84)⟩,(R u38 Z2041 38),Z3589,Z5063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5075 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u29 Z1051 29),(R (R (R (R Z7472 u16 16) u44 44) u80 80) u108 108),(R u29 Z1051 29),(R u29 Z1051 29)⟩,Z2083,Z3614⟩,⟨⟨(R u65 Z227 65),(R Z5234 u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1278,(R u49 Z2505 49),Z3885⟩,⟨⟨Z470,(R Z5443 u96 96),Z470,Z470⟩,(R (R u29 (R Z1483 u13 13) 29) u61 61),Z2802,(R Z4769 u8 8)⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z5716 u96 96) u127 127),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,Z1765,(R (R u62 (R Z3180 u61 61) 62) u64 64),Z4925⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5103,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1120,(R (R Z7776 u44 44) u108 108),Z1120,Z1120⟩,Z2170,Z3733⟩,⟨⟨Z290,Z5292,Z290,Z290⟩,Z1327,(R u113 Z2551 113),Z4197⟩,⟨⟨Z498,(R Z5494 u112 112),Z498,Z498⟩,(R u29 Z1508 29),(R u128 (R u120 Z2880 120) 128),(R (R (R (R Z4794 u8 8) u20 20) u84 84) u112 112)⟩,⟨⟨Z714,(R (R Z6849 u44 44) u108 108),Z714,Z714⟩,Z1828,Z3337,Z4954⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5142 u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1149,(R Z2238 u108 108),Z3799⟩,⟨⟨(R u103 Z333 103),(R (R Z5330 u20 20) u84 84),(R u103 Z333 103),(R u103 Z333 103)⟩,Z1363,(R u49 Z2590 49),(R (R (R Z4312 u20 20) u84 84) u127 127)⟩,⟨⟨Z518,Z5544,Z518,Z518⟩,(R u29 Z1568 29),(R u62 Z2953 62),(R Z4828 u8 8)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z7145 u44 44) u108 108),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u38 Z1931 38),Z3452,Z4984⟩⟩,⟨⟨⟨Z172,(R (R Z5202 u20 20) u84 84),Z172,Z172⟩,Z1197,(R (R (R Z2381 u102 102) u112 112) u126 126),Z3855⟩,⟨⟨(R Z400 u80 80),(R (R (R Z5402 u20 20) u84 84) u127 127),(R Z400 u80 80),(R Z400 u80 80)⟩,Z1412,(R u124 (R u120 Z2665 120) 124),(R Z4741 u8 8)⟩,⟨⟨Z548,(R Z5638 u112 112),Z548,Z548⟩,(R u113 (R u65 Z1695 65) 113),(R Z3023 u60 60),(R (R Z4888 u8 8) u127 127)⟩,⟨⟨Z934,(R (R (R (R Z7427 u16 16) u44 44) u80 80) u108 108),Z934,Z934⟩,(R u103 Z2019 103),Z3545,(R Z5020 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5081 u20 20) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1082 93),(R (R Z7581 u44 44) u108 108),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u109 Z2115 109),Z3618⟩,⟨⟨Z247,(R Z5242 u112 112),Z247,Z247⟩,(R u93 Z1292 93),(R u113 Z2512 113),(R Z3993 u8 8)⟩,⟨⟨Z476,(R Z5449 u112 112),Z476,Z476⟩,(R u93 Z1489 93),(R u120 Z2817 120),(R (R Z4773 u8 8) u96 96)⟩,⟨⟨Z599,(R (R Z5738 u96 96) u112 112),Z599,Z599⟩,(R u103 Z1796 103),(R (R Z3233 u61 61) u64 64),(R Z4932 u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5109,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1131,Z2182,Z3759⟩,⟨⟨(R Z297 u102 102),(R (R Z5306 u112 112) u127 127),(R Z297 u102 102),(R Z297 u102 102)⟩,Z1336,(R u113 Z2555 113),(R (R Z4254 u20 20) u84 84)⟩,⟨⟨Z502,(R Z5510 u96 96),Z502,Z502⟩,(R u93 Z1532 93),(R u128 (R u120 Z2884 120) 128),(R Z4801 u8 8)⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R (R (R (R Z6939 u16 16) u44 44) u80 80) u108 108),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,Z1837,Z3357,Z4960⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5172,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1155,(R u45 Z2302 45),Z3822⟩,⟨⟨Z340,(R (R Z5346 u20 20) u84 84),Z340,Z340⟩,Z1375,(R u113 Z2612 113),Z4441⟩,⟨⟨Z525,(R Z5576 u127 127),Z525,Z525⟩,(R u93 Z1593 93),(R u124 Z2975 124),(R (R Z4838 u8 8) u96 96)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z7398 u16 16) u80 80),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u38 Z1940 38),Z3458,(R Z4991 u96 96)⟩⟩,⟨⟨⟨Z182,Z5209,Z182,Z182⟩,Z1201,(R u45 Z2386 45),Z3868⟩,⟨⟨(R Z404 u80 80),Z5418,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1419,(R u113 Z2720 113),(R Z4751 u8 8)⟩,⟨⟨Z555,(R Z5657 u96 96),Z555,Z555⟩,(R u38 Z1723 38),(R u124 Z3034 124),Z4906⟩,⟨⟨Z955,(R (R Z7432 u16 16) u80 80),Z955,Z955⟩,(R u103 Z2024 103),Z3559,(R Z5046 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5088,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1098,(R (R Z7660 u44 44) u108 108),Z1098,Z1098⟩,(R u109 Z2128 109),Z3642⟩,⟨⟨(R u38 Z266 38),(R Z5258 u96 96),(R u38 Z266 38),(R u38 Z266 38)⟩,Z1309,(R u113 Z2517 113),Z4065⟩,⟨⟨Z486,(R Z5458 u96 96),Z486,Z486⟩,Z1500,(R u103 Z2829 103),(R (R (R Z4784 u8 8) u20 20) u84 84)⟩,⟨⟨(R Z615 u108 108),(R Z5778 u127 127),(R Z615 u108 108),(R Z615 u108 108)⟩,(R u103 Z1808 103),Z3318,(R (R Z4939 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5121,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1141,(R Z2186 u108 108),Z3764⟩,⟨⟨Z314,(R (R (R Z5316 u20 20) u84 84) u96 96),Z314,Z314⟩,Z1353,Z2574,(R (R (R Z4270 u20 20) u84 84) u96 96)⟩,⟨⟨Z506,Z5525,Z506,Z506⟩,(R u29 Z1554 29),(R u49 Z2902 49),(R (R Z4812 u8 8) u127 127)⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z7069 u16 16) u80 80),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,(R Z1869 u108 108),Z3390,(R Z4968 u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5186 u112 112) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1167,(R u109 Z2313 109),Z3842⟩,⟨⟨(R u103 Z344 103),(R (R Z5357 u20 20) u84 84),(R u103 Z344 103),(R u103 Z344 103)⟩,Z1394,(R u113 Z2617 113),(R Z4733 u8 8)⟩,⟨⟨Z539,(R Z5593 u112 112),Z539,Z539⟩,(R Z1628 u64 64),(R u124 Z2987 124),(R (R Z4848 u8 8) u127 127)⟩,⟨⟨Z883,(R (R (R (R Z7404 u16 16) u44 44) u80 80) u108 108),Z883,Z883⟩,(R u103 Z2004 103),Z3465,(R Z5001 u127 127)⟩⟩,⟨⟨⟨(R Z191 u84 84),Z5215,(R Z191 u84 84),(R Z191 u84 84)⟩,(R u120 Z1231 120),(R u109 (R u103 Z2419 103) 109),Z3876⟩,⟨⟨(R u1 Z420 1),Z5424,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u124 Z1443 124),(R u62 Z2743 62),(R Z4755 u8 8)⟩,⟨⟨Z559,Z5687,Z559,Z559⟩,Z1752,(R u128 (R u124 Z3079 124) 128),(R Z4910 u96 96)⟩,⟨⟨Z980,(R (R Z7453 u16 16) u80 80),Z980,Z980⟩,(R u103 Z2028 103),Z3572,Z5059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5096,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1111,(R (R Z7734 u44 44) u108 108),Z1111,Z1111⟩,Z2156,Z3710⟩,⟨⟨Z281,(R (R Z5267 u96 96) u127 127),Z281,Z281⟩,Z1317,(R u49 Z2524 49),(R (R Z4125 u20 20) u84 84)⟩,⟨⟨Z492,Z5467,Z492,Z492⟩,(R u62 (R u29 Z1504 29) 62),(R u128 (R u120 Z2874 120) 128),(R (R (R (R Z4788 u8 8) u20 20) u84 84) u96 96)⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R (R (R (R Z6786 u16 16) u44 44) u80 80) u108 108),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,Z1819,Z3326,(R (R (R Z4947 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5131,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1145,(R Z2212 u44 44),Z3773⟩,⟨⟨Z329,(R (R (R Z5326 u20 20) u84 84) u127 127),Z329,Z329⟩,Z1357,(R u49 Z2579 49),(R (R Z4290 u20 20) u84 84)⟩,⟨⟨Z511,(R Z5535 u96 96),Z511,Z511⟩,(R u29 Z1564 29),(R u113 Z2934 113),(R Z4819 u8 8)⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z7078 u16 16) u80 80),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,(R u45 (R u38 Z1880 38) 45),Z3430,(R Z4978 u127 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5196 u20 20) u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1182,(R u109 Z2319 109),Z3850⟩,⟨⟨Z380,(R (R (R Z5367 u20 20) u84 84) u96 96),Z380,Z380⟩,Z1408,(R (R Z2652 u20 20) u60 60),(R Z4737 u8 8)⟩,⟨⟨Z544,(R (R Z5603 u96 96) u112 112),Z544,Z544⟩,(R u49 (R u1 Z1669 1) 49),Z3011,(R (R (R Z4858 u8 8) u96 96) u127 127)⟩,⟨⟨(R Z930 u84 84),(R (R Z7423 u16 16) u80 80),(R Z930 u84 84),(R Z930 u84 84)⟩,(R u103 Z2012 103),Z3501,(R (R Z5007 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5224 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1254,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3880⟩,⟨⟨(R Z455 u77 77),(R Z5432 u96 96),(R Z455 u77 77),(R Z455 u77 77)⟩,(R u29 Z1468 29),(R u120 Z2764 120),(R Z4761 u8 8)⟩,⟨⟨Z565,(R Z5697 u127 127),Z565,Z565⟩,(R Z1759 u102 102),(R u128 (R u124 Z3089 124) 128),(R Z4920 u127 127)⟩,⟨⟨(R Z986 u84 84),(R (R (R (R Z7468 u16 16) u44 44) u80 80) u108 108),(R Z986 u84 84),(R Z986 u84 84)⟩,(R u120 (R u103 Z2062 103) 120),Z3591,(R Z5068 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21743 ok21743)
