import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s31548 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 702645109250031640) (lf 57349) (lf 57349)) (node (lf 237595) (lf 7526983236581629083676) (lf 237595) (lf 237595)) (node (lf 8412634141899923931268) (lf 85221681266702) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906726093) (lf 91268994875406) (lf 15906726093) (lf 15906726093))) (node (node (lf 13356032135) (lf 107214598930486) (lf 13356032135) (lf 13356032135)) (node (lf 12416491657) (lf 8264952079822667284510) (lf 12416491657) (lf 12416491657)) (node (lf 121509793800333) (lf 1269808) (lf 121509793800333) (lf 121509793800333)) (node (lf 140753999134904) (lf 13153992772) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 17043571204107) (lf 14362632278) (lf 17043571204107) (lf 17043571204107)) (node (lf 99517816152213) (lf 7896071250339426730030) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564384921) (lf 138001057775664) (lf 14564384921) (lf 14564384921)) (lf 3309863)) (node (node (lf 810733704834072708) (lf 5829873772398985314328) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1548459) (lf 16845438984) (lf 1548459) (lf 1548459)) (node (lf 1876163) (lf 10402725968) (lf 1876163) (lf 1876163)) (lf 3178857))) (node (node (node (lf 1597575) (lf 963853888912646168) (lf 1597575) (lf 1597575)) (node (lf 1302559) (lf 7379481341585722294300) (lf 1302559) (lf 1302559)) (node (lf 44535120453701) (lf 1130493676355878932) (lf 44535120453701) (lf 44535120453701)) (node (lf 1958063) (lf 108861583835156) (lf 1958063) (lf 1958063))) (node (node (lf 110510650499205) (lf 123158389948512) (lf 110510650499205) (lf 110510650499205)) (node (lf 8633859947400709554314) (lf 8265060166213724373022) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130856783528134) (lf 2056296) (lf 130856783528134) (lf 130856783528134)) (node (lf 2105537) (lf 14496366680) (lf 2105537) (lf 2105537))) (node (node (lf 96217938911367) (lf 83572547584016) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424767508519) (lf 7527136372163099492404) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056403) (lf 135250333057072) (lf 2056403) (lf 2056403)) (lf 3408193)) (node (node (lf 87421443301511) (lf 7379409281792660979736) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362575901) (lf 1098963530357309448) (lf 4362575901) (lf 4362575901)) (node (lf 7852630117) (lf 138004682096744) (lf 7852630117) (lf 7852630117)) (lf 3178869))) (node (node (node (lf 4630814725) (lf 900827138327379996) (lf 4630814725) (lf 4630814725)) (node (lf 1351717) (lf 8264961085922410414108) (lf 1351717) (lf 1351717)) (node (lf 57730333810761) (lf 1130537656821645332) (lf 57730333810761) (lf 57730333810761)) (node (lf 2007157) (lf 972859988790345750) (lf 2007157) (lf 2007157))) (node (node (lf 13624270987) (lf 12080930868) (lf 13624270987) (lf 13624270987)) (node (lf 96218744414351) (lf 1008905284121002036) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761367) (lf 1130512369127571492) (lf 1761367) (lf 1761367)) (node (lf 3293449) (lf 972878680488017976) (lf 3293449) (lf 3293449))) (node (node (lf 10035389073414974177288) (lf 86871082516496) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9076653869361651826838) (lf 7896071254737473241142) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101321431) (lf 107757508788251) (lf 15101321431) (lf 15101321431)) (lf 3244363)) (node (node (lf 7896026202252887867526) (lf 7084333434206809341976) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12819292319) (lf 1130511268005314572) (lf 12819292319) (lf 12819292319)) (node (lf 7047274567) (lf 9127460872) (lf 7047274567) (lf 7047274567)) (lf 3506557))) (node (node (node (lf 4764803079) (lf 864777994370547742) (lf 4764803079) (lf 4764803079)) (node (lf 56628003266567) (lf 900814494077878302) (lf 56628003266567) (lf 56628003266567)) (node (lf 1679563) (lf 137998776270870) (lf 1679563) (lf 1679563)) (node (lf 16577781975) (lf 12348489776) (lf 16577781975) (lf 16577781975))) (node (node (lf 95117487743109) (lf 963875884313002048) (lf 95117487743109) (lf 95117487743109)) (node (lf 12148170899) (lf 15033794656) (lf 12148170899) (lf 12148170899)) (node (lf 135804116066455) (lf 1130511269750145062) (lf 135804116066455) (lf 135804116066455)) (lf 3391773)) (node (node (lf 15944596496403) (lf 6715425569931664982032) (lf 15944596496403) (lf 15944596496403)) (node (lf 1515703) (lf 8265060184905422045248) (lf 1515703) (lf 1515703)) (node (lf 1153045214564942040) (lf 108862053679174) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3490139)) (node (node (lf 10330573028832560971784) (lf 7379562404179991855128) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 581699) (lf 1130538755796418572) (lf 581699) (lf 581699)) (node (lf 197919140266084) (lf 972852293282758664) (lf 197919140266084) (lf 197919140266084)) (lf 783705503086960656)))) (node (node (node (node (lf 548871) (lf 783709901133471768) (lf 548871) (lf 548871)) (node (lf 1269907) (lf 783720903631814684) (lf 1269907) (lf 1269907)) (node (lf 12027736550504451858498) (lf 85221681463310) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15906676909) (lf 9530114062) (lf 15906676909) (lf 15906676909))) (node (node (lf 9740205138888510980100) (lf 109962706092067) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 101166211170440) (lf 100066161770526) (lf 101166211170440) (lf 101166211170440)) (node (lf 990904631520952460) (lf 16845832248) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056435) (lf 17181474884) (lf 2056435) (lf 2056435))) (node (node (lf 9961448974183116652550) (lf 15033720928) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 134702591025301) (lf 112161863598126) (lf 134702591025301) (lf 134702591025301)) (node (lf 1008925627905540248) (lf 138001997414448) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3457327)) (node (node (lf 17044108140551) (lf 6715317487938654404632) (lf 17044108140551) (lf 17044108140551)) (node (lf 1564843) (lf 828747552714588168) (lf 1564843) (lf 1564843)) (node (lf 1892547) (lf 130852286480464) (lf 1892547) (lf 1892547)) (lf 3342697))) (node (node (node (lf 1335443) (lf 711654507528044572) (lf 1335443) (lf 1335443)) (node (lf 999886538786652302) (lf 8264925057125391384604) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 48933703852103) (lf 1130504671472320532) (lf 48933703852103) (lf 48933703852103)) (node (lf 1949932) (lf 135249863294996) (lf 1949932) (lf 1949932))) (node (node (lf 10268844169) (lf 819750800632234030) (lf 10268844169) (lf 10268844169)) (node (lf 1062944631225090188) (lf 810743601981456430) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130856783495310) (lf 16846323828) (lf 130856783495310) (lf 130856783495310)) (node (lf 3187075) (lf 2097256) (lf 3187075) (lf 3187075))) (node (node (lf 6420178585566483398790) (lf 6641530507245635469328) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11437233557518980268054) (lf 7527172400960118521908) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 9224371956932425629850) (lf 891813891691561016) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3547567)) (node (node (lf 118207768879239) (lf 8264852997332330070040) (lf 118207768879239) (lf 118207768879239)) (node (lf 499741) (lf 698139315498287116) (lf 499741) (lf 499741)) (node (lf 7852564517) (lf 1130537662861443182) (lf 7852564517) (lf 7852564517)) (lf 3162487))) (node (node (node (lf 13221568645) (lf 10469531676) (lf 13221568645) (lf 13221568645)) (node (lf 12148121765) (lf 8265006121918684200988) (lf 12148121765) (lf 12148121765)) (node (lf 99135164195684672269221896) (lf 16845553686) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443662517) (lf 101166076067876) (lf 16443662517) (lf 16443662517))) (node (node (lf 42333143932939) (lf 900819991971561526) (lf 42333143932939) (lf 42333143932939)) (node (lf 855780147877691534) (lf 963870387358842934) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48934106488855) (lf 137999715991588) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162383) (lf 107759119499332) (lf 3162383) (lf 3162383))) (node (node (lf 79724123619464) (lf 819749699845537808) (lf 79724123619464) (lf 79724123619464)) (node (lf 31339772813337) (lf 112162400469046) (lf 31339772813337) (lf 31339772813337)) (node (lf 14967038111) (lf 1130522266879852612) (lf 14967038111) (lf 14967038111)) (lf 3211601)) (node (node (lf 13745439023113) (lf 8264925054926368129048) (lf 13745439023113) (lf 13745439023113)) (node (lf 1441187618913452080) (lf 137998105182220) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7449927719) (lf 17180983304) (lf 7449927719) (lf 7449927719)) (lf 3408255))) (node (node (node (lf 2617434119) (lf 918821190502998046) (lf 2617434119) (lf 2617434119)) (node (lf 10847144912192639614982) (lf 1008900885134966814) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1663115) (lf 137998776467478) (lf 1663115) (lf 1663115)) (node (lf 1112522164304265398) (lf 14496235568) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 112711552868493) (lf 918844286085726280) (lf 112711552868493) (lf 112711552868493)) (node (lf 16308920467) (lf 7527082325669036064814) (lf 16308920467) (lf 16308920467)) (node (lf 9076770979996205891734) (lf 137999850012710) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3359007)) (node (node (lf 10182836929063844724740) (lf 7084369458605781860368) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12953526453) (lf 112163608428616) (lf 12953526453) (lf 12953526453)) (node (lf 843877) (lf 108862053875782) (lf 843877) (lf 843877)) (lf 3408225)) (node (node (lf 101715094462601) (lf 8265006119719660945432) (lf 101715094462601) (lf 101715094462601)) (node (lf 1630403) (lf 16845488142) (lf 1630403) (lf 1630403)) (node (lf 197919140249672) (lf 9395634188) (lf 197919140249672) (lf 197919140249672)) (lf 819734301515366416)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878301993096364056) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1279055281468424212) (lf 900814493943660572) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 14430052551) (lf 1130534357884059662) (lf 14430052551) (lf 14430052551)) (node (lf 1957999) (lf 135249460641806) (lf 1957999) (lf 1957999))) (node (node (lf 84122371432583) (lf 112161729380387) (lf 84122371432583) (lf 84122371432583)) (node (lf 7181033515) (lf 105563719991326) (lf 7181033515) (lf 7181033515)) (node (lf 1062970472097415308) (lf 13288128539) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 25502318652) (lf 134153707094086) (lf 25502318652) (lf 25502318652))) (node (node (lf 87420906365063) (lf 5756068777307456864272) (lf 87420906365063) (lf 87420906365063)) (node (lf 6936804533563976614036) (lf 123156980039726) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810635) (lf 138003205521456) (lf 1810635) (lf 1810635)) (lf 3195187)) (node (node (lf 30238650327059) (lf 85772107743256) (lf 30238650327059) (lf 30238650327059)) (node (lf 1466523) (lf 891797947497889800) (lf 1466523) (lf 1466523)) (node (lf 1925283) (lf 118757658525784) (lf 1925283) (lf 1925283)) (lf 3260781))) (node (node (node (lf 1409359877) (lf 783712101566103580) (lf 1409359877) (lf 1409359877)) (node (lf 303139) (lf 7527082315773431414812) (lf 303139) (lf 303139)) (node (lf 48933166964745) (lf 1130512368053829652) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986896979) (lf 107762206408726) (lf 7986896979) (lf 7986896979))) (node (node (lf 7379382255801213173892) (lf 918829992434565166) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1433647) (lf 963865989312331822) (lf 1433647) (lf 1433647)) (node (lf 53331750395921) (lf 747687708499165220) (lf 53331750395921) (lf 53331750395921)) (node (lf 3318163) (lf 17181818990) (lf 3318163) (lf 3318163))) (node (node (lf 44531361898509) (lf 85771570872336) (lf 44531361898509) (lf 44531361898509)) (node (lf 135801968418983) (lf 7896125296833490157620) (lf 135801968418983) (lf 135801968418983)) (node (lf 123160135041180) (lf 1130522266074546232) (lf 123160135041180) (lf 123160135041180)) (lf 3342661)) (node (node (lf 118209782145171) (lf 864785696656195608) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685058221) (lf 16845471756) (lf 12685058221) (lf 12685058221)) (node (lf 15906676901) (lf 6789041405042750504968) (lf 15906676901) (lf 15906676901)) (lf 3277175))) (node (node (node (lf 11074183301) (lf 1008892084880957468) (lf 11074183301) (lf 11074183301)) (node (lf 15369412773) (lf 112160655638556) (lf 15369412773) (lf 15369412773)) (node (lf 119310502109321) (lf 85222217875478) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986896983) (lf 17181212708) (lf 7986896983) (lf 7986896983))) (node (node (lf 9887797105876965343236) (lf 1008913531129298998) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1071961176664227982) (lf 963875884916981824) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 103367511432038939215151174) (lf 1130534359360454692) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3277077) (lf 972886378143219782) (lf 3277077) (lf 3277077))) (node (node (lf 9731932296) (lf 11543904272) (lf 9731932296) (lf 9731932296)) (node (lf 106115288719541) (lf 123157516910646) (lf 106115288719541) (lf 106115288719541)) (node (lf 1585320401457315920) (lf 1130533261996294212) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3195219)) (node (node (lf 48929945346057) (lf 98966247473176) (lf 48929945346057) (lf 48929945346057)) (node (lf 175926222979120) (lf 137998105378828) (lf 175926222979120) (lf 175926222979120)) (node (lf 16577847527) (lf 882780299124572168) (lf 16577847527) (lf 16577847527)) (lf 3539327))) (node (node (node (lf 10134560903) (lf 963857187447529502) (lf 10134560903) (lf 10134560903)) (node (lf 12282290311) (lf 95668115193886) (lf 12282290311) (lf 12282290311)) (node (lf 59928551710733) (lf 1098963531296833558) (lf 59928551710733) (lf 59928551710733)) (node (lf 17249001689) (lf 107764488110136) (lf 17249001689) (lf 17249001689))) (node (node (lf 112711552966797) (lf 13422362691) (lf 112711552966797) (lf 112711552966797)) (node (lf 64325255864371) (lf 7084369475098456277038) (lf 64325255864371) (lf 64325255864371)) (node (lf 53332287348809) (lf 137999850209318) (lf 53332287348809) (lf 53332287348809)) (lf 3522847)) (node (node (lf 86321931657349) (lf 7527136352371890192400) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953526425) (lf 117661435084876) (lf 12953526425) (lf 12953526425)) (node (lf 942183) (lf 1071965573368102982) (lf 942183) (lf 942183)) (lf 3514795)) (node (node (lf 119309428007061) (lf 7896125281440327368728) (lf 119309428007061) (lf 119309428007061)) (node (lf 11953940561512800755778) (lf 1130494775464869902) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16040960235) (lf 17181016076) (lf 16040960235) (lf 16040960235)) (lf 900827137522073616)))) (node (node (node (node (lf 1335429) (lf 900809545872900120) (lf 1335429) (lf 1335429)) (node (lf 990878240020267148) (lf 1008900885000749084) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15503909063) (lf 1130538755930636302) (lf 15503909063) (lf 15503909063)) (node (lf 1958123) (lf 82473304375316) (lf 1958123) (lf 1958123))) (node (node (lf 110511187370119) (lf 1409187) (lf 110511187370119) (lf 110511187370119)) (node (lf 15772000427) (lf 109961766567966) (lf 15772000427) (lf 15772000427)) (node (lf 16040845511) (lf 2056272) (lf 16040845511) (lf 16040845511)) (node (lf 25636552798) (lf 852048) (lf 25636552798) (lf 25636552798))) (node (node (lf 11745239183) (lf 6641512492847125954576) (lf 11745239183) (lf 11745239183)) (node (lf 9002857884217955877012) (lf 7527091336166825705524) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827019) (lf 138004547862576) (lf 1827019) (lf 1827019)) (lf 3359035)) (node (node (lf 84023517546404981246148614) (lf 6420178589958019465240) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 2056347) (lf 1130522262853320712) (lf 2056347) (lf 2056347)) (node (lf 7315726437) (lf 1130537661385048152) (lf 7315726437) (lf 7315726437)) (lf 3260783))) (node (node (node (lf 2483134469) (lf 819740898585133084) (lf 2483134469) (lf 2483134469)) (node (lf 1351843) (lf 7379517370382741323804) (lf 1351843) (lf 1351843)) (node (lf 44535120437257) (lf 85222084116500) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577880275) (lf 17181098006) (lf 16577880275) (lf 16577880275))) (node (node (lf 9597722763) (lf 1008913530592428078) (lf 9597722763) (lf 9597722763)) (node (lf 61026184060943) (lf 900818893063913524) (lf 61026184060943) (lf 61026184060943)) (node (lf 12470512451469747699730) (lf 1130504672546062372) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 3547567) (lf 101162049536048) (lf 3547567) (lf 3547567))) (node (node (lf 26939175837705) (lf 6641539514444890226704) (lf 26939175837705) (lf 26939175837705)) (node (lf 7010591510958326464662) (lf 8265105214304626065460) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510338079) (lf 1130537659237564472) (lf 6510338079) (lf 6510338079)) (lf 3260743)) (node (node (lf 118209782145159) (lf 963864888458526744) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953575607) (lf 85221546786828) (lf 12953575607) (lf 12953575607)) (node (lf 1099008066820014244) (lf 9127198728) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3219847))) (node (node (node (lf 1105927) (lf 783715955963707422) (lf 1105927) (lf 1105927)) (node (lf 125905692565637) (lf 783720903766032414) (lf 125905692565637) (lf 125905692565637)) (node (lf 118760746303624) (lf 1130511268676403222) (lf 118760746303624) (lf 118760746303624)) (node (lf 7986667575) (lf 118758396592166) (lf 7986667575) (lf 7986667575))) (node (node (lf 95118293049483) (lf 12885426211) (lf 95118293049483) (lf 95118293049483)) (node (lf 1466419) (lf 13691617356) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 1130538757407031332) (lf 135804250415303) (lf 135804250415303)) (lf 3326231)) (node (node (lf 14161191059) (lf 7379481334988652527632) (lf 14161191059) (lf 14161191059)) (node (lf 12953526455) (lf 7896107289032050409536) (lf 12953526455) (lf 12953526455)) (node (lf 193520556769360) (lf 1130537660042870852) (lf 193520556769360) (lf 193520556769360)) (lf 3211609)) (node (node (lf 48932092846101) (lf 7527091320773662916632) (lf 48932092846101) (lf 48932092846101)) (node (lf 140750441922748) (lf 1130534357749841932) (lf 140750441922748) (lf 140750441922748)) (node (lf 16577781927) (lf 7969885227341442498568) (lf 16577781927) (lf 16577781927)) (lf 711647910458277904))) (node (node (node (lf 11208351879) (lf 95669054717987) (lf 11208351879) (lf 11208351879)) (node (lf 8486322024707295297670) (lf 7379508364282998194206) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928551661581) (lf 11007123492) (lf 59928551661581) (lf 59928551661581)) (node (lf 17248985273) (lf 12348883000) (lf 17248985273) (lf 17248985273))) (node (node (lf 7527046286980976582794) (lf 13690830915) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 64325255864341) (lf 8264961095818015064110) (lf 64325255864341) (lf 64325255864341)) (node (lf 1549287205854838808) (lf 1130534359494672422) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3309861)) (node (node (lf 6641530511650192507012) (lf 7896107262643771342864) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 499739) (lf 1130480481410842632) (lf 499739) (lf 499739)) (node (lf 548899) (lf 1130538759688732742) (lf 548899) (lf 548899)) (lf 3228003)) (node (node (lf 972878684850667668) (lf 774706007795548188) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 125907571875973) (lf 882790748645785614) (lf 125907571875973) (lf 125907571875973)) (node (lf 1941613) (lf 8707691942095406694412) (lf 1941613) (lf 1941613)) (lf 10939924496))))) (node (node (node (node (node (lf 90117) (lf 711652306357305368) (lf 90117) (lf 90117)) (node (lf 253979) (lf 86871887822876) (lf 253979) (lf 253979)) (node (lf 1026930679425286276) (lf 137998239399950) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906726061) (lf 9529851918) (lf 15906726061) (lf 15906726061))) (node (node (lf 1122313) (lf 105564660326464) (lf 1122313) (lf 1122313)) (node (lf 101166211170440) (lf 7084369466302363254814) (lf 101166211170440) (lf 101166211170440)) (node (lf 130305886822541) (lf 2056240) (lf 130305886822541) (lf 130305886822541)) (node (lf 135256306548920) (lf 118760409858116) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 17043571204103) (lf 14362001475) (lf 17043571204103) (lf 17043571204103)) (node (lf 134702322573477) (lf 8265006131814288850990) (lf 134702322573477) (lf 134702322573477)) (node (lf 15101272265) (lf 107762541953072) (lf 15101272265) (lf 15101272265)) (lf 3326247)) (node (node (lf 810733705035423876) (lf 774704908015468568) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1548443) (lf 738675560167014408) (lf 1548443) (lf 1548443)) (node (lf 1876131) (lf 16845176912) (lf 1876131) (lf 1876131)) (lf 3211625))) (node (node (node (lf 1204363) (lf 963853888912908312) (lf 1204363) (lf 1204363)) (node (lf 1288081172555055126) (lf 7527055294175667142684) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 48933166964805) (lf 747682760227078164) (lf 48933166964805) (lf 48933166964805)) (node (lf 17248936173) (lf 9932767252) (lf 17248936173) (lf 17248936173))) (node (node (lf 10268778629) (lf 810743593928343587) (lf 10268778629) (lf 10268778629)) (node (lf 130303739076749) (lf 117658348077086) (lf 130303739076749) (lf 130303739076749)) (node (lf 122059348295822) (lf 15838961772) (lf 122059348295822) (lf 122059348295822)) (node (lf 17248821441) (lf 135254426697816) (lf 17248821441) (lf 17248821441))) (node (node (lf 10671480967) (lf 8264825971336519286800) (lf 10671480967) (lf 10671480967)) (node (lf 65424767508503) (lf 105565196386356) (lf 65424767508503) (lf 65424767508503)) (node (lf 1728667) (lf 138005219033136) (lf 1728667) (lf 1728667)) (lf 3440961)) (node (node (lf 100615985504407) (lf 7526983234382605828120) (lf 100615985504407) (lf 100615985504407)) (node (lf 532541) (lf 1130537656016338952) (lf 532541) (lf 532541)) (node (lf 7315693637) (lf 138005219033192) (lf 7315693637) (lf 7315693637)) (lf 3228021))) (node (node (node (lf 9463472261) (lf 918820090991370268) (lf 9463472261) (lf 9463472261)) (node (lf 1315106070263537698) (lf 7527136358968959959068) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 48933703852041) (lf 1130538756333289492) (lf 48933703852041) (lf 48933703852041)) (node (lf 7852679221) (lf 140747555340310) (lf 7852679221) (lf 7852679221))) (node (node (lf 7453250302387237781643) (lf 12080144436) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384971407) (lf 864791195556511798) (lf 131403384971407) (lf 131403384971407)) (node (lf 65426915254355) (lf 972867689868099620) (lf 65426915254355) (lf 65426915254355)) (node (lf 3326217) (lf 101162049732664) (lf 3326217) (lf 3326217))) (node (node (lf 10035389090457605750792) (lf 8264852992934283558928) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 9076653868811560468630) (lf 8265006136212335362102) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843423) (lf 107762542051396) (lf 1843423) (lf 1843423)) (lf 3293515)) (node (node (lf 7896026205551489900678) (lf 7527055291976643887128) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12819226783) (lf 891797947766325260) (lf 12819226783) (lf 12819226783)) (node (lf 7047274535) (lf 118756383326216) (lf 7047274535) (lf 7047274535)) (lf 3539325))) (node (node (node (lf 1543626759) (lf 900809546275553310) (lf 1543626759) (lf 1543626759)) (node (lf 10846928735012479320070) (lf 918828892587393054) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15772262603) (lf 972862741730230294) (lf 15772262603) (lf 15772262603)) (node (lf 16577781943) (lf 13153894448) (lf 16577781943) (lf 16577781943))) (node (node (lf 112709673787525) (lf 963875879145463872) (lf 112709673787525) (lf 112709673787525)) (node (lf 16308936883) (lf 1008923975818674262) (lf 16308936883) (lf 16308936883)) (node (lf 9076798002144061571270) (lf 891803996086911014) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3473693)) (node (node (lf 29139004465171) (lf 7084360451406527102992) (lf 29139004465171) (lf 29139004465171)) (node (lf 12416639129) (lf 117660629778496) (lf 12416639129) (lf 12416639129)) (node (lf 140752589668572) (lf 138001997496390) (lf 140752589668572) (lf 140752589668572)) (lf 3539291)) (node (node (lf 84122774184073) (lf 7527136356769936703512) (lf 84122774184073) (lf 84122774184073)) (node (lf 614467) (lf 698140415144149006) (lf 614467) (lf 614467)) (node (lf 1621353597059760200) (lf 78074720927756) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 783715955024183312)))) (node (node (node (node (lf 548875) (lf 878297595049787416) (lf 548875) (lf 548875)) (node (lf 1269899) (lf 810742501396086812) (lf 1269899) (lf 1269899)) (node (lf 12027664485213765386246) (lf 137998239596558) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15906480301) (lf 118756785979406) (lf 15906480301) (lf 15906480301))) (node (node (lf 9740205143286557491204) (lf 109962706837576) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12349390984) (lf 7896026205547059920926) (lf 12349390984) (lf 12349390984)) (node (lf 1062962225558880396) (lf 13153894427) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056427) (lf 13288210502) (lf 2056427) (lf 2056427))) (node (node (lf 87420906365067) (lf 15033172035) (lf 87420906365067) (lf 87420906365067)) (node (lf 103915996881045) (lf 7896125293534955274286) (lf 103915996881045) (lf 103915996881045)) (node (lf 1558297153620230170) (lf 10402529328) (lf 1558297153620230170) (lf 1558297153620230170)) (lf 3178801)) (node (node (lf 30238650343447) (lf 7084252369413516525592) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564827) (lf 1130504670667014152) (lf 1564827) (lf 1564827)) (node (lf 1892515) (lf 138004682096720) (lf 1892515) (lf 1892515)) (lf 3178861))) (node (node (node (lf 7158066364012550996100) (lf 878288799225069596) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 999903581552459926) (lf 6715425576528734748700) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 57729796874311) (lf 882790749048438804) (lf 57729796874311) (lf 57729796874311)) (node (lf 2097390) (lf 17181081620) (lf 2097390) (lf 2097390))) (node (node (lf 110511187435657) (lf 864786790262095907) (lf 110511187435657) (lf 110511187435657)) (node (lf 1062952877763674252) (lf 819750801236213806) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1071978770662473870) (lf 16510050422) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 3227907) (lf 135255768875116) (lf 3227907) (lf 3227907))) (node (node (lf 1187857) (lf 6715317483540607893520) (lf 1187857) (lf 1187857)) (node (lf 11437512781245968695318) (lf 109963242962996) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 15101305037) (lf 1130512370469748792) (lf 15101305037) (lf 15101305037)) (lf 3195205)) (node (node (lf 118209782161559) (lf 783720903363379224) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953559221) (lf 1130484879725854732) (lf 12953559221) (lf 12953559221)) (node (lf 6778560549) (lf 1130538762373087342) (lf 6778560549) (lf 6778560549)) (lf 3211639))) (node (node (node (lf 10000375941) (lf 963856087935901724) (lf 10000375941) (lf 10000375941)) (node (lf 11611185285) (lf 7527172387765978988572) (lf 11611185285) (lf 11611185285)) (node (lf 119310502125765) (lf 738675561106538518) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443547829) (lf 11006509092) (lf 16443547829) (lf 16443547829))) (node (node (lf 15944059559941) (lf 12215148598) (lf 15944059559941) (lf 15944059559941)) (node (lf 1071961176664260774) (lf 1008906383632629814) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 65426915254295) (lf 1062939682415673380) (lf 65426915254295) (lf 65426915254295)) (node (lf 3244303) (lf 972885278631592004) (lf 3244303) (lf 3244303))) (node (node (lf 79724123619464) (lf 864785696119324688) (lf 79724123619464) (lf 79724123619464)) (node (lf 35737953558553) (lf 7896125297933001785398) (lf 35737953558553) (lf 35737953558553)) (node (lf 1826975) (lf 107762542248004) (lf 1826975) (lf 1826975)) (lf 3244369)) (node (node (lf 31337759301653) (lf 6715425574329711493144) (lf 31337759301653) (lf 31337759301653)) (node (lf 1441187618913452080) (lf 972862741059141644) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7986798663) (lf 7231952413996934955016) (lf 7986798663) (lf 7986798663)) (lf 3441023))) (node (node (node (lf 4764917767) (lf 10603487262) (lf 4764917767) (lf 4764917767)) (node (lf 12282355879) (lf 6641611579735509680158) (lf 12282355879) (lf 12282355879)) (node (lf 1679437) (lf 1130533258909286422) (lf 1679437) (lf 1679437)) (node (lf 17249001717) (lf 852016) (lf 17249001717) (lf 17249001717))) (node (node (lf 95118293049477) (lf 918844280247222339) (lf 95118293049477) (lf 95118293049477)) (node (lf 8929043885775664726162) (lf 98967723868206) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798002144061472918) (lf 972868789379727398) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3408159)) (node (node (lf 86321931657363) (lf 7527091316375616405520) (lf 86321931657363) (lf 86321931657363)) (node (lf 12416622745) (lf 7896125307828606435400) (lf 12416622745) (lf 12416622745)) (node (lf 942181) (lf 138001997692998) (lf 942181) (lf 942181)) (lf 3440993)) (node (node (lf 119307280507017) (lf 7527172385566955733016) (lf 119307280507017) (lf 119307280507017)) (node (lf 1663171) (lf 738675560569667598) (lf 1663171) (lf 1663171)) (node (lf 7449976939) (lf 9395896332) (lf 7449976939) (lf 7449976939)) (lf 864780748316999696)))) (node (node (node (node (lf 1106053) (lf 864774695634100248) (lf 1106053) (lf 1106053)) (node (lf 1279055281468424204) (lf 918828892453175324) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 15503794375) (lf 1098963530759962638) (lf 15503794375) (lf 15503794375)) (node (lf 7449960495) (lf 17181032462) (lf 7449960495) (lf 7449960495))) (node (node (lf 9731907719) (lf 112161730093132) (lf 9731907719) (lf 9731907719)) (node (lf 10994736874783047434250) (lf 7896071241543333707806) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16040681671) (lf 13288824902) (lf 16040681671) (lf 16040681671)) (node (lf 25502253116) (lf 135253218738246) (lf 25502253116) (lf 25502253116))) (node (node (lf 9731956871) (lf 5829855753602429288464) (lf 9731956871) (lf 9731956871)) (node (lf 9002857885867424759972) (lf 8265105211006091182126) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056413) (lf 10402725936) (lf 2056413) (lf 2056413)) (lf 3391797)) (node (node (lf 47830836371475) (lf 7895909108658213191704) (lf 47830836371475) (lf 47830836371475)) (node (lf 2056371) (lf 1130512367248523272) (lf 2056371) (lf 2056371)) (node (lf 1990819) (lf 1130533263338471512) (lf 1990819) (lf 1990819)) (lf 3162479))) (node (node (node (lf 2483101701) (lf 810737553593761820) (lf 2483101701) (lf 2483101701)) (node (lf 319523) (lf 7896017197248293535772) (lf 319523) (lf 319523)) (node (lf 57729259986953) (lf 85222083919892) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577896691) (lf 10066984982) (lf 16577896691) (lf 16577896691))) (node (node (lf 1006739467) (lf 11677319203) (lf 1006739467) (lf 1006739467)) (node (lf 61026184060971) (lf 1008901985586118702) (lf 61026184060971) (lf 61026184060971)) (node (lf 53331750363153) (lf 1130494776941264932) (lf 53331750363153) (lf 53331750363153)) (node (lf 3350935) (lf 135256305746036) (lf 3350935) (lf 3350935))) (node (node (lf 26939175854089) (lf 8264843985735028801552) (lf 26939175854089) (lf 26939175854089)) (node (lf 105015642742935) (lf 8265060178308352278580) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826911) (lf 138001058168888) (lf 1826911) (lf 1826911)) (lf 3162439)) (node (node (lf 100615985488007) (lf 900814493675225112) (lf 100615985488007) (lf 100615985488007)) (node (lf 12685058205) (lf 738675560435449868) (lf 12685058205) (lf 12685058205)) (node (lf 16443547845) (lf 81372987424776) (lf 16443547845) (lf 16443547845)) (lf 3342711))) (node (node (node (lf 13221666949) (lf 1008913529384468508) (lf 13221666949) (lf 13221666949)) (node (lf 15369281669) (lf 7896125283639350624284) (lf 15369281669) (lf 15369281669)) (node (lf 118760746303684) (lf 137998776008726) (lf 118760746303684) (lf 118760746303684)) (node (lf 7986896951) (lf 11140464678) (lf 7986896951) (lf 7986896951))) (node (node (lf 9887797112474035109892) (lf 900825483422752832) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 35737416622097) (lf 1008911881190768704) (lf 35737416622097) (lf 35737416622097)) (node (lf 103366625961301253300994070) (lf 1098968479434702884) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3211543) (lf 118754235842640) (lf 3211543) (lf 3211543))) (node (node (lf 1543675923) (lf 963864887921655824) (lf 1543675923) (lf 1543675923)) (node (lf 12416639157) (lf 8265105215404137693238) (lf 12416639157) (lf 12416639157)) (node (lf 1585320401457315920) (lf 1071964473856475204) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359063)) (node (node (lf 48932092846103) (lf 7896017195049270280216) (lf 48932092846103) (lf 48932092846103)) (node (lf 106115624304824) (lf 1062934733606715404) (lf 106115624304824) (lf 106115624304824)) (node (lf 16040911047) (lf 7969876220142187741192) (lf 16040911047) (lf 16040911047)) (lf 878285499884830736))) (node (node (node (lf 11208302727) (lf 963857187447791646) (lf 11208302727) (lf 11208302727)) (node (lf 15503646887) (lf 7895990176750040891422) (lf 15503646887) (lf 15503646887)) (node (lf 59928820162629) (lf 1130537656955863062) (lf 59928820162629) (lf 59928820162629)) (node (lf 17249001657) (lf 108863999754296) (lf 17249001657) (lf 17249001657))) (node (node (lf 6346382602072256233604) (lf 13423370312) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 64324987412501) (lf 7379517380278345973806) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332287348761) (lf 1062940781927301158) (lf 53332287348761) (lf 53332287348761)) (lf 3178789)) (node (node (lf 99516339658901) (lf 105562780467216) (lf 99516339658901) (lf 99516339658901)) (node (lf 1581241) (lf 123158993305676) (lf 1581241) (lf 1581241)) (node (lf 843843) (lf 1130534361642156102) (lf 843843) (lf 843843)) (lf 3539297)) (node (node (lf 119309428007049) (lf 117657945423896) (lf 119309428007049) (lf 119309428007049)) (node (lf 97926681079912863791333380) (lf 85221681004558) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906726059) (lf 738667310071709708) (lf 15906726059) (lf 15906726059)) (lf 918813493921603600)))) (node (node (node (node (lf 1138823) (lf 900827138058944536) (lf 1138823) (lf 1138823)) (node (lf 990895282651873428) (lf 6641611578635998052380) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 14430036103) (lf 140747891392526) (lf 14430036103) (lf 14430036103)) (node (lf 16040943791) (lf 9932505108) (lf 16040943791) (lf 16040943791))) (node (node (lf 13490004103) (lf 1409091) (lf 13490004103) (lf 13490004103)) (node (lf 11745452171) (lf 7896107270340352737310) (lf 11745452171) (lf 11745452171)) (node (lf 14966907023) (lf 14496235547) (lf 14966907023) (lf 14966907023)) (node (lf 25636487262) (lf 16375513168) (lf 25636487262) (lf 25636487262))) (node (node (lf 96217938911371) (lf 7084234350616960499728) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002857885867424645268) (lf 100067638165556) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056415) (lf 130852286480432) (lf 2056415) (lf 2056415)) (lf 3391803)) (node (node (lf 87421443301523) (lf 6641539518842936737816) (lf 87421443301523) (lf 87421443301523)) (node (lf 9224227824150015983770) (lf 137997836943368) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7852597349) (lf 1130538760896692312) (lf 7852597349) (lf 7852597349)) (lf 3285391))) (node (node (node (lf 4630618117) (lf 864780749122306076) (lf 4630618117) (lf 4630618117)) (node (lf 1368227) (lf 7527091322972686172188) (lf 1368227) (lf 1368227)) (node (lf 57730333745221) (lf 137998642249748) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577880243) (lf 828744798566744086) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476770955) (lf 878301994975412276) (lf 11476770955) (lf 11476770955)) (node (lf 61026049810471) (lf 918833291573428276) (lf 61026049810471) (lf 61026049810471)) (node (lf 16309215443) (lf 882795697320525860) (lf 16309215443) (lf 16309215443)) (node (lf 3178761) (lf 882806687403638840) (lf 3178761) (lf 3178761))) (node (node (lf 44531361882121) (lf 7084261372214724771856) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653869361651925158) (lf 7379562420672666271798) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778327) (lf 1130538758749208632) (lf 778327) (lf 778327)) (lf 3293511)) (node (node (lf 6715326495144419672198) (lf 1008900884732313624) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953575599) (lf 828747552983023628) (lf 12953575599) (lf 12953575599)) (node (lf 1892455) (lf 101164197019656) (lf 1892455) (lf 1892455)) (lf 3375485))) (node (node (node (lf 1006706695) (lf 810734798842003486) (lf 1006706695) (lf 1006706695)) (node (lf 125906229436549) (lf 810742501530304542) (lf 125906229436549) (lf 125906229436549)) (node (lf 118760746287240) (lf 891797948437413910) (lf 118760746287240) (lf 118760746287240)) (node (lf 13798700558169410289718) (lf 130853024677926) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 112710479093899) (lf 12886237248) (lf 112710479093899) (lf 112710479093899)) (node (lf 3691421747) (lf 963882481986748492) (lf 3691421747) (lf 3691421747)) (node (lf 119311441649815) (lf 91269867372582) (lf 119311441649815) (lf 119311441649815)) (lf 3408153)) (node (node (lf 14161207443) (lf 95667175669776) (lf 14161207443) (lf 14161207443)) (node (lf 106115288719513) (lf 8265042170506912530496) (lf 106115288719513) (lf 106115288719513)) (node (lf 141302345490649) (lf 1107993270875504708) (lf 141302345490649) (lf 141302345490649)) (lf 3293529)) (node (node (lf 48932092846089) (lf 100065759117336) (lf 48932092846089) (lf 48932092846089)) (node (lf 140750441922744) (lf 1098963530625744908) (lf 140750441922744) (lf 140750441922744)) (node (lf 15503777959) (lf 891787499989942280) (lf 15503777959) (lf 15503777959)) (lf 94568939913232))) (node (node (node (lf 13355835527) (lf 95669055676462) (lf 13355835527) (lf 13355835527)) (node (lf 12416508069) (lf 7527082316872943042590) (lf 12416508069) (lf 12416508069)) (node (lf 12248998395249496195084) (lf 16845668388) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16443449529) (lf 130854232637496) (lf 16443449529) (lf 16443449529))) (node (node (lf 7527046286980775231620) (lf 13691805772) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 64324987297813) (lf 7379562416274619760686) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101272279) (lf 1098969578946330662) (lf 15101272279) (lf 15101272279)) (lf 3326245)) (node (node (lf 702645114753925252) (lf 112159850332176) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1414163271698956314) (lf 698136016694919176) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 106994141370981130044981282) (lf 140754334302278) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260771)) (node (node (lf 7969822186296669536392) (lf 6420178592157042720796) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 125907840311429) (lf 1130511268139532302) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315742797) (lf 81373390077966) (lf 7315742797) (lf 7315742797)) (lf 9664225296))))) (node (node (node (node (node (lf 548869) (lf 878288798956634136) (lf 548869) (lf 548869)) (node (lf 1286299) (lf 7895918118056491204636) (lf 1286299) (lf 1286299)) (node (lf 1026932878448541828) (lf 972862741193359374) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 130307900154029) (lf 101164599672846) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 40133852274697) (lf 105564659540032) (lf 40133852274697) (lf 40133852274697)) (node (lf 12349391012) (lf 7379517371482252951582) (lf 12349391012) (lf 12349391012)) (node (lf 130306960629901) (lf 12348489755) (lf 130306960629901) (lf 130306960629901)) (node (lf 140753998905528) (lf 13154189380) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 25840603766799) (lf 14362894422) (lf 25840603766799) (lf 25840603766799)) (node (lf 101716973625493) (lf 7527172397661583638574) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101272217) (lf 138001863180336) (lf 15101272217) (lf 15101272217)) (lf 3195179)) (node (node (lf 1237015) (lf 6420169582758764707864) (lf 1237015) (lf 1237015)) (node (lf 2056381) (lf 1130493675550572552) (lf 2056381) (lf 2056381)) (node (lf 1925351) (lf 129752774836304) (lf 1925351) (lf 1925351)) (lf 3228009))) (node (node (node (lf 1335435) (lf 1008913529116033048) (lf 1335435) (lf 1335435)) (node (lf 1288081172555055118) (lf 95667980976156) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 57729259987013) (lf 1130494775867523092) (lf 57729259987013) (lf 57729259987013)) (node (lf 17181819116) (lf 118757188632596) (lf 17181819116) (lf 17181819116))) (node (node (lf 110511187370117) (lf 810743601377476654) (lf 110511187370117) (lf 110511187370117)) (node (lf 846771849111306380) (lf 123155906297886) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130855441318030) (lf 15973179502) (lf 130855441318030) (lf 130855441318030)) (node (lf 17248821441) (lf 17181638744) (lf 17248821441) (lf 17248821441))) (node (node (lf 11745222791) (lf 774704907478597648) (lf 11745222791) (lf 11745222791)) (node (lf 65424633258007) (lf 7896071253637961613364) (lf 65424633258007) (lf 65424633258007)) (node (lf 2056395) (lf 882806692436803640) (lf 2056395) (lf 2056395)) (lf 3506497)) (node (node (lf 118208171548823) (lf 86871619387416) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094074909) (lf 1107970729612066824) (lf 4094074909) (lf 4094074909)) (node (lf 7315693605) (lf 1130534364192292972) (lf 7315693605) (lf 7315693605)) (lf 3277173))) (node (node (node (lf 10000343173) (lf 10469269532) (lf 10000343173) (lf 10000343173)) (node (lf 1315106069256880132) (lf 105563585773596) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 57729796874249) (lf 10066550806) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852564533) (lf 972859989864153110) (lf 7852564533) (lf 7852564533))) (node (node (lf 1155085) (lf 864791194952532022) (lf 1155085) (lf 1155085)) (node (lf 105015105872015) (lf 918834391085056054) (lf 105015105872015) (lf 105015105872015)) (node (lf 48934106587159) (lf 1130522264732368932) (lf 48934106587159) (lf 48934106587159)) (node (lf 3195149) (lf 1062950674377605176) (lf 3195149) (lf 3195149))) (node (node (lf 79724190736521) (lf 783720902826508304) (lf 79724190736521) (lf 79724190736521)) (node (lf 1515577) (lf 7527172402059630149686) (lf 1515577) (lf 1515577)) (node (lf 15101321375) (lf 138001863278660) (lf 15101321375) (lf 15101321375)) (lf 3391821)) (node (node (lf 7896026205551422750854) (lf 95667712540696) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 864796144030826654) (lf 1130512367516958732) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7986864231) (lf 9127657480) (lf 7986864231) (lf 7986864231)) (lf 3359103))) (node (node (node (lf 2617368583) (lf 900806791725080606) (lf 2617368583) (lf 2617368583)) (node (lf 10847144912193109418018) (lf 11544018974) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 13758980235) (lf 1130522263792844822) (lf 13758980235) (lf 13758980235)) (node (lf 16577650871) (lf 13288128560) (lf 16577650871) (lf 16577650871))) (node (node (lf 95118293082253) (lf 1008911880586788928) (lf 95118293082253) (lf 95118293082253)) (node (lf 12282388627) (lf 6715425586424339398702) (lf 12282388627) (lf 12282388627)) (node (lf 8191327264458147414166) (lf 1130512369261789222) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3490077)) (node (node (lf 29139004497941) (lf 98965710602256) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953526453) (lf 123158187999296) (lf 12953526453) (lf 12953526453)) (node (lf 140752589668568) (lf 972886381565771846) (lf 140752589668568) (lf 140752589668568)) (lf 3318163)) (node (node (lf 101715094462613) (lf 105563317338136) (lf 101715094462613) (lf 101715094462613)) (node (lf 680003) (lf 1130485979371716622) (lf 680003) (lf 680003)) (node (lf 1621353597059760200) (lf 81373255860236) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 810727102260609040)))) (node (node (node (node (lf 286739) (lf 878300893584719896) (lf 286739) (lf 286739)) (node (lf 1286173) (lf 819749700650844188) (lf 1286173) (lf 1286173)) (node (lf 12027736542807803314182) (lf 1130533258372415502) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 130307497500845) (lf 9530310670) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9740205143287027277830) (lf 109962706092099) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12349374600) (lf 8264961087021922041886) (lf 12349374600) (lf 12349374600)) (node (lf 1062970472097464460) (lf 13154607172) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 25502318700) (lf 118760544075846) (lf 25502318700) (lf 25502318700))) (node (node (lf 96216999387275) (lf 15033983072) (lf 96216999387275) (lf 96216999387275)) (node (lf 134702859460773) (lf 8265060175009817395246) (lf 134702859460773) (lf 134702859460773)) (node (lf 1827037) (lf 16844980272) (lf 1827037) (lf 1827037)) (lf 3211569)) (node (node (lf 47830836387863) (lf 7379400274593406222360) (lf 47830836387863) (lf 47830836387863)) (node (lf 2056383) (lf 882790748243132424) (lf 2056383) (lf 2056383)) (node (lf 1990891) (lf 138005084799056) (lf 1990891) (lf 1990891)) (lf 3195245))) (node (node (node (lf 1089541) (lf 94568940011548) (lf 1089541) (lf 1089541)) (node (lf 999903581552459918) (lf 7084360458003596869660) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 44535120453641) (lf 1130511268542185492) (lf 44535120453641) (lf 44535120453641)) (node (lf 2097388) (lf 972858889278717972) (lf 2097388) (lf 2097388))) (node (node (lf 13490069641) (lf 864786796906020910) (lf 13490069641) (lf 13490069641)) (node (lf 8707709974640019669132) (lf 864786797510000686) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750395977) (lf 16846340214) (lf 53331750395977) (lf 53331750395977)) (node (lf 3260675) (lf 17181802604) (lf 3260675) (lf 3260675))) (node (node (lf 9346855575561) (lf 7084252365015470014480) (lf 9346855575561) (lf 9346855575561)) (node (lf 101717107859607) (lf 7896107282434980642868) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101304989) (lf 101165472284728) (lf 15101304989) (lf 15101304989)) (lf 3227973)) (node (node (lf 100615985488019) (lf 810742501127651352) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953559213) (lf 698140415009931276) (lf 12953559213) (lf 12953559213)) (node (lf 16443613413) (lf 76974940848136) (lf 16443613413) (lf 16443613413)) (lf 3228023))) (node (node (node (lf 11074117765) (lf 963856087936163868) (lf 11074117765) (lf 11074117765)) (node (lf 15369347237) (lf 109961632350236) (lf 15369347237) (lf 15369347237)) (node (lf 110514274869385) (lf 1130493676490096662) (lf 110514274869385) (lf 110514274869385)) (node (lf 134706416615604) (lf 118758262374436) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 42333143965709) (lf 12214362166) (lf 42333143965709) (lf 42333143965709)) (node (lf 1071952929991475342) (lf 918839888643194944) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 65426781003799) (lf 1130533259848810532) (lf 65426781003799) (lf 65426781003799)) (node (lf 3457297) (lf 972886377069412422) (lf 3457297) (lf 3457297))) (node (node (lf 9731948684) (lf 900814493138354192) (lf 9731948684) (lf 9731948684)) (node (lf 35737953542169) (lf 8265060179407863906358) (lf 35737953542169) (lf 35737953542169)) (node (lf 1843297) (lf 138001863475268) (lf 1843297) (lf 1843297)) (lf 3293521)) (node (node (lf 48929945346069) (lf 7084360455804573614104) (lf 48929945346069) (lf 48929945346069)) (node (lf 175926223011896) (lf 1130522263121756172) (lf 175926223011896) (lf 175926223011896)) (node (lf 7986798631) (lf 828737103596027912) (lf 7986798631) (lf 7986798631)) (lf 3473791))) (node (node (node (lf 4765048839) (lf 10940039198) (lf 4765048839) (lf 4765048839)) (node (lf 11745419399) (lf 7084333437505344225310) (lf 11745419399) (lf 11745419399)) (node (lf 59928820162635) (lf 1071941933532561430) (lf 59928820162635) (lf 59928820162635)) (node (lf 16577896665) (lf 15972810800) (lf 16577896665) (lf 16577896665))) (node (node (lf 112710479093893) (lf 918844288233209928) (lf 112710479093893) (lf 112710479093893)) (node (lf 1482805) (lf 7896017207143898185774) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 1130522264866586662) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3440927)) (node (node (lf 99516071190675) (lf 100065222246416) (lf 99516071190675) (lf 99516071190675)) (node (lf 1515701) (lf 117661166649416) (lf 1515701) (lf 1515701)) (node (lf 827459) (lf 1062958374113345606) (lf 827459) (lf 827459)) (lf 3473761)) (node (node (lf 101715094446217) (lf 109961363914776) (lf 101715094446217) (lf 101715094446217)) (node (lf 1728707) (lf 1130493675953225742) (lf 1728707) (lf 1728707)) (node (lf 7449960523) (lf 118756651761676) (lf 7449960523) (lf 7449960523)) (lf 864770297789153296)))) (node (node (node (node (lf 1138821) (lf 864780748853870616) (lf 1138821) (lf 1138821)) (node (lf 121506572181645) (lf 11544002588) (lf 121506572181645) (lf 121506572181645)) (node (lf 13490512007) (lf 1130537656418992142) (lf 13490512007) (lf 13490512007)) (node (lf 7449927727) (lf 747675608838094862) (lf 7449927727) (lf 7449927727))) (node (node (lf 110510650499207) (lf 112163273670732) (lf 110510650499207) (lf 110510650499207)) (node (lf 11745468587) (lf 8265006123018195828766) (lf 11745468587) (lf 11745468587)) (node (lf 13624729743) (lf 16845946950) (lf 13624729743) (lf 13624729743)) (node (lf 208914994790460) (lf 17181491270) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 96217938927759) (lf 774702708455309328) (lf 96217938927759) (lf 96217938927759)) (node (lf 9002857885867424759956) (lf 7084369478396991160372) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810587) (lf 16845176880) (lf 1810587) (lf 1810587)) (lf 3424567)) (node (node (lf 47832447049751) (lf 8264843990133075312664) (lf 47832447049751) (lf 47832447049751)) (node (lf 1400987) (lf 85221278613512) (lf 1400987) (lf 1400987)) (node (lf 8929278100447367282850) (lf 1071975468972752984) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211631))) (node (node (node (lf 4630585349) (lf 810733699330375708) (lf 4630585349) (lf 4630585349)) (node (lf 352291) (lf 8264952078723155656732) (lf 352291) (lf 352291)) (node (lf 48933703852101) (lf 137998642053140) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443662547) (lf 118757322850326) (lf 16443662547) (lf 16443662547))) (node (node (lf 5033271307) (lf 1008901980485435427) (lf 5033271307) (lf 5033271307)) (node (lf 26941189316623) (lf 819754099771097140) (lf 26941189316623) (lf 26941189316623)) (node (lf 1513254010118275088) (lf 90170355744804) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 3449251) (lf 101160438923312) (lf 3449251) (lf 3449251))) (node (node (lf 44531361898505) (lf 774706006990241808) (lf 44531361898505) (lf 44531361898505)) (node (lf 135802505322663) (lf 117659824472116) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510338135) (lf 1130533261190987832) (lf 6510338135) (lf 6510338135)) (lf 3211591)) (node (node (lf 118208171532423) (lf 918828892184739864) (lf 118208171532423) (lf 118208171532423)) (node (lf 12684992669) (lf 1130493675819008012) (lf 12684992669) (lf 12684992669)) (node (lf 16443547813) (lf 82472499068936) (lf 16443547813) (lf 16443547813)) (lf 3449251))) (node (node (node (lf 13221798021) (lf 94568603738142) (lf 13221798021) (lf 13221798021)) (node (lf 99517413499013) (lf 117658213859356) (lf 99517413499013) (lf 99517413499013)) (node (lf 110514207752328) (lf 1130504671606538262) (lf 110514207752328) (lf 110514207752328)) (node (lf 7986798679) (lf 101166210285606) (lf 7986798679) (lf 7986798679))) (node (node (lf 86321394720907) (lf 918839888039215168) (lf 86321394720907) (lf 86321394720907)) (node (lf 167130062790702) (lf 918844286689706056) (lf 167130062790702) (lf 167130062790702)) (node (lf 119311441748167) (lf 1130537657895387172) (lf 119311441748167) (lf 119311441748167)) (lf 3227927)) (node (node (lf 10134659219) (lf 1008900884195442704) (lf 10134659219) (lf 10134659219)) (node (lf 101717107974297) (lf 7527172407557188288576) (lf 101717107974297) (lf 101717107974297)) (node (lf 193520556818520) (lf 1130534361507938372) (lf 193520556818520) (lf 193520556818520)) (lf 3408215)) (node (node (lf 31337759285257) (lf 8264952076524132401176) (lf 31337759285257) (lf 31337759285257)) (node (lf 1153027620231151800) (lf 1130533258238197772) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911015) (lf 882780300735184904) (lf 16040911015) (lf 16040911015)) (lf 702640711203520528))) (node (node (node (lf 13355786375) (lf 1008893184392585246) (lf 13355786375) (lf 13355786375)) (node (lf 100617059360903) (lf 6715425577628246376478) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535388872717) (lf 1130538756467507222) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577667257) (lf 12348686392) (lf 16577667257) (lf 16577667257))) (node (node (lf 7526974222789667537028) (lf 963880284506996808) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 31339638464533) (lf 100067235512366) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106505241) (lf 1130533259983028262) (lf 48934106505241) (lf 48934106505241)) (lf 3195173)) (node (node (lf 99516071190661) (lf 8265006115321614434320) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953526425) (lf 123159664394326) (lf 12953526425) (lf 12953526425)) (node (lf 876611) (lf 1098987171132375110) (lf 876611) (lf 876611)) (lf 3162467)) (node (node (lf 828746454143238280) (lf 123155503644696) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11953940559313576148996) (lf 137998239137806) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040943787) (lf 7231952416195958210572) (lf 16040943787) (lf 16040943787)) (lf 918841536031588368)))) (node (node (node (node (lf 1204359) (lf 10939990040) (lf 1204359) (lf 1204359)) (node (lf 990895282651873420) (lf 6715398554930970476572) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8486466154191170060422) (lf 9932333076) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958119) (lf 101165002326036) (lf 1958119) (lf 1958119))) (node (node (lf 84122371432581) (lf 123156846370912) (lf 84122371432581) (lf 84122371432581)) (node (lf 15772016811) (lf 112160789856286) (lf 15772016811) (lf 15772016811)) (node (lf 16040648847) (lf 16846094424) (lf 16040648847) (lf 16040648847)) (node (lf 210014640652382) (lf 16509747280) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10671480971) (lf 7379382255796850196496) (lf 10671480971) (lf 10671480971)) (node (lf 1499191) (lf 7896026217641687826484) (lf 1499191) (lf 1499191)) (node (lf 1826971) (lf 134150821412912) (lf 1826971) (lf 1826971)) (lf 3350935)) (node (node (lf 100615582834835) (lf 6715326495137909162008) (lf 100615582834835) (lf 100615582834835)) (node (lf 1548349) (lf 1062934733338279944) (lf 1548349) (lf 1548349)) (node (lf 7047258181) (lf 129752774836328) (lf 7047258181) (lf 7047258181)) (lf 3309935))) (node (node (node (lf 2483200005) (lf 864776894858919964) (lf 2483200005) (lf 2483200005)) (node (lf 1400995) (lf 100066027552796) (lf 1400995) (lf 1400995)) (node (lf 48933166948361) (lf 1130533258775068692) (lf 48933166948361) (lf 48933166948361)) (node (lf 16309182643) (lf 828744800177422358) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624254603) (lf 864790095440904244) (lf 13624254603) (lf 13624254603)) (node (lf 61026049777679) (lf 12081004596) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430134419) (lf 1130511269615927332) (lf 14430134419) (lf 14430134419)) (node (lf 3211529) (lf 882806689014251576) (lf 3211529) (lf 3211529))) (node (node (lf 44533509398541) (lf 7379409277394614468624) (lf 44533509398541) (lf 44533509398541)) (node (lf 9076653869361651925142) (lf 7527136373262611120182) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6376054815) (lf 891820488761327684) (lf 6376054815) (lf 6376054815)) (lf 3342663)) (node (node (lf 7895918115861830975622) (lf 6641611576436974796824) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953575583) (lf 1130504670935449612) (lf 12953575583) (lf 12953575583)) (node (lf 7449944167) (lf 107761266884616) (lf 7449944167) (lf 7449944167)) (lf 3391869))) (node (node (node (lf 1543577607) (lf 819741998096760862) (lf 1543577607) (lf 1543577607)) (node (lf 8412526040113556504708) (lf 819749700785061918) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663051) (lf 1130512368188047382) (lf 1663051) (lf 1663051)) (node (lf 16577880279) (lf 135251071254566) (lf 16577880279) (lf 16577880279))) (node (node (lf 112711552835723) (lf 12885450816) (lf 112711552835723) (lf 112711552835723)) (node (lf 92487031301390908245950482) (lf 1008918478260535372) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804250415255) (lf 137999849750566) (lf 135804250415255) (lf 135804250415255)) (lf 3424537)) (node (node (lf 7748434236364146507923) (lf 7895990169053459496976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526455) (lf 112163071557696) (lf 12953526455) (lf 12953526455)) (node (lf 141302345474265) (lf 1130538759554515012) (lf 141302345474265) (lf 141302345474265)) (lf 3359067)) (node (node (lf 10330428896601853558792) (lf 7896026202248525037592) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 140750441906360) (lf 1130537656284774412) (lf 140750441906360) (lf 140750441906360)) (node (lf 1108016365720617126) (lf 972852292208951304) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 94567664214032))) (node (node (node (lf 11208417415) (lf 107214062059566) (lf 11208417415) (lf 11208417415)) (node (lf 11208532105) (lf 98966650126366) (lf 11208532105) (lf 11208532105)) (node (lf 112713566560397) (lf 11141341222) (lf 112713566560397) (lf 112713566560397)) (node (lf 17248755897) (lf 135252279214136) (lf 17248755897) (lf 17248755897))) (node (node (lf 7527046286980976582788) (lf 963882476215304227) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 93089501971846011145191444) (lf 7527136368864564609070) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14564384969) (lf 1130537658029604902) (lf 14564384969) (lf 14564384969)) (lf 3162407)) (node (node (lf 810733705035423890) (lf 117657408552976) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1564861) (lf 698139315229851656) (lf 1564861) (lf 1564861)) (node (lf 1892581) (lf 118757658394704) (lf 1892581) (lf 1892581)) (lf 3309923)) (node (node (lf 972878684850667656) (lf 6715326497336932417564) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1026932878649893058) (lf 891797947900542990) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7315693645) (lf 82472901722126) (lf 7315693645) (lf 7315693645)) (lf 963849490866397200))))) (node (node (node (node (node (lf 90119) (lf 107213927677976) (lf 90119) (lf 90119)) (node (lf 1302683) (lf 8264852999531353325596) (lf 1302683) (lf 1302683)) (node (lf 1630279) (lf 1130522263255973902) (lf 1630279) (lf 1630279)) (node (lf 15906676941) (lf 108861181181966) (lf 15906676941) (lf 15906676941))) (node (node (lf 9739988966106397196292) (lf 107215270019136) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11141415048) (lf 7527091324072197799966) (lf 11141415048) (lf 11141415048)) (node (lf 1062970472097464516) (lf 12349300792) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 140753864687800) (lf 135253084520516) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 81604190059559036492267526) (lf 15033172003) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 134702591025317) (lf 109962840309806) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564270233) (lf 108862053597232) (lf 14564270233) (lf 14564270233)) (lf 3244331)) (node (node (lf 17044108140563) (lf 6641530511643681980440) (lf 17044108140563) (lf 17044108140563)) (node (lf 1564851) (lf 747682759421771784) (lf 1564851) (lf 1564851)) (node (lf 1990887) (lf 138004547862608) (lf 1990887) (lf 1990887)) (lf 3309929))) (node (node (node (lf 1597579) (lf 734173611149213724) (lf 1597579) (lf 1597579)) (node (lf 855771350710796430) (lf 7895990175650529263644) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 40136939708425) (lf 137998641790996) (lf 40136939708425) (lf 40136939708425)) (node (lf 17181819116) (lf 9932963860) (lf 17181819116) (lf 17181819116))) (node (node (lf 13490004101) (lf 878300895061114926) (lf 13490004101) (lf 13490004101)) (node (lf 1062952877763674276) (lf 8265105202209998159902) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130856783528078) (lf 16846274670) (lf 130856783528078) (lf 130856783528078)) (node (lf 3162371) (lf 16509747304) (lf 3162371) (lf 3162371))) (node (node (lf 11745353871) (lf 6420169578360718196752) (lf 11745353871) (lf 11745353871)) (node (lf 65424633159703) (lf 8265006135112823734324) (lf 65424633159703) (lf 65424633159703)) (node (lf 1663131) (lf 1130511270958104632) (lf 1663131) (lf 1663131)) (lf 3522881)) (node (node (lf 100615582834823) (lf 7895918115857467949080) (lf 100615582834823) (lf 100615582834823)) (node (lf 499765) (lf 698136016963354636) (lf 499765) (lf 499765)) (node (lf 7852564549) (lf 1130537662727225452) (lf 7852564549) (lf 7852564549)) (lf 3309941))) (node (node (node (lf 11074084997) (lf 10940022812) (lf 11074084997) (lf 11074084997)) (node (lf 10773348927598900822020) (lf 7896071240443822080028) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57730333745161) (lf 10403102742) (lf 57730333745161) (lf 57730333745161)) (node (lf 1675403390463279156) (lf 140747555536918) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 15944059559947) (lf 864791188510081078) (lf 15944059559947) (lf 15944059559947)) (node (lf 131403384938639) (lf 12215222326) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426915254343) (lf 90170356203556) (lf 65426915254343) (lf 65426915254343)) (node (lf 3244301) (lf 972885277557784644) (lf 3244301) (lf 3244301))) (node (node (lf 79724123619464) (lf 810742500590780432) (lf 79724123619464) (lf 79724123619464)) (node (lf 35737953558581) (lf 109963377180726) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827031) (lf 972885282054144068) (lf 1827031) (lf 1827031)) (lf 3457357)) (node (node (lf 1253401) (lf 7895990173451506008088) (lf 1253401) (lf 1253401)) (node (lf 1581121) (lf 85221547048972) (lf 1581121) (lf 1581121)) (node (lf 7449927751) (lf 135249057988616) (lf 7449927751) (lf 7449927751)) (lf 3383707))) (node (node (node (lf 4764852231) (lf 900827138461597726) (lf 4764852231) (lf 4764852231)) (node (lf 10847144907794593103878) (lf 963864888861179934) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1925323) (lf 85222218334230) (lf 1925323) (lf 1925323)) (node (lf 135805995245751) (lf 655408) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 112710479126669) (lf 1008913531800387648) (lf 112710479126669) (lf 112710479126669)) (node (lf 16308953267) (lf 7084360467899201519662) (lf 16308953267) (lf 16308953267)) (node (lf 9076798002144061571222) (lf 91269867634726) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3522845)) (node (node (lf 29139004465157) (lf 8264952072126085890064) (lf 29139004465157) (lf 29139004465157)) (node (lf 106115288703129) (lf 8265105220901695832128) (lf 106115288703129) (lf 106115288703129)) (node (lf 140752589652184) (lf 1130522267014070342) (lf 140752589652184) (lf 140752589652184)) (lf 3375457)) (node (node (lf 119307280507029) (lf 7896071238244798824472) (lf 119307280507029) (lf 119307280507029)) (node (lf 1614019) (lf 10403037198) (lf 1614019) (lf 1614019)) (node (lf 197919140266056) (lf 7969669056758351577100) (lf 197919140266056) (lf 197919140266056)) (lf 878300893047848976)))) (node (node (node (node (lf 548883) (lf 819738698689306648) (lf 548883) (lf 548883)) (node (lf 1279038238836817932) (lf 864785696924631068) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 98531217821732469624815622) (lf 1071941932995690510) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1067481769849749676) (lf 130851414065166) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9740205143287027277828) (lf 109964250415176) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1400875) (lf 7527136360068471586846) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 16845930564) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 208914994790460) (lf 13288407110) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 9731956875) (lf 1008923977362178134) (lf 9731956875) (lf 9731956875)) (node (lf 134702322458773) (lf 117659421818926) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810643) (lf 118757658394672) (lf 1810643) (lf 1810643)) (lf 3244337)) (node (node (lf 47832447000599) (lf 7526974227183351070744) (lf 47832447000599) (lf 47832447000599)) (node (lf 1466539) (lf 1130511267736879112) (lf 1466539) (lf 1466539)) (node (lf 1925315) (lf 138005219033168) (lf 1925315) (lf 1925315)) (lf 3244397))) (node (node (node (lf 872488965) (lf 107213927710748) (lf 872488965) (lf 872488965)) (node (lf 8191210140077751713934) (lf 7379508363183486566428) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57730333745223) (lf 891797948303196180) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986913395) (lf 101165136543766) (lf 7986913395) (lf 7986913395))) (node (node (lf 13490135177) (lf 900815593925050414) (lf 13490135177) (lf 13490135177)) (node (lf 1062952877763625100) (lf 11678351406) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535388905489) (lf 2097403) (lf 44535388905489) (lf 44535388905489)) (node (lf 3293443) (lf 135255903092846) (lf 3293443) (lf 3293443))) (node (node (lf 26939175854093) (lf 7379400270195359711248) (lf 26939175854093) (lf 26939175854093)) (node (lf 135802102669479) (lf 112162266251316) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832738461) (lf 138001057972280) (lf 14832738461) (lf 14832738461)) (lf 3293509)) (node (node (lf 118208171532435) (lf 819749700382408728) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953559197) (lf 10403020812) (lf 12953559197) (lf 12953559197)) (node (lf 15906676933) (lf 78074452492296) (lf 15906676933) (lf 15906676933)) (lf 3252619))) (node (node (node (lf 13221601413) (lf 1008895937198424092) (lf 13221601413) (lf 13221601413)) (node (lf 12148056197) (lf 7896107269240841109532) (lf 12148056197) (lf 12148056197)) (node (lf 119310502125705) (lf 747682760361295894) (lf 119310502125705) (lf 119310502125705)) (node (lf 2023543) (lf 135250937036836) (lf 2023543) (lf 2023543))) (node (node (lf 42333143932933) (lf 1008906378532118582) (lf 42333143932933) (lf 42333143932933)) (node (lf 1071961176664260750) (lf 12886310976) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 65426780905495) (lf 1071946881670430756) (lf 65426780905495) (lf 65426780905495)) (node (lf 3490065) (lf 108858631127110) (lf 3490065) (lf 3490065))) (node (node (lf 9731948680) (lf 918828891647868944) (lf 9731948680) (lf 9731948680)) (node (lf 1405154423445291032) (lf 117659958689846) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 53332690018385) (lf 1062957274601717828) (lf 53332690018385) (lf 53332690018385)) (lf 3342673)) (node (node (lf 31337759301641) (lf 7527082313574408159256) (lf 31337759301641) (lf 31337759301641)) (node (lf 175926223011888) (lf 85221547245580) (lf 175926223011888) (lf 175926223011888)) (node (lf 6912794663) (lf 828737105206640648) (lf 6912794663) (lf 6912794663)) (lf 3506559))) (node (node (node (lf 9597689991) (lf 10603749406) (lf 9597689991) (lf 9597689991)) (node (lf 15503581351) (lf 7527055295275178770462) (lf 15503581351) (lf 15503581351)) (node (lf 44535388921869) (lf 1130534358420930582) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577896633) (lf 16509747248) (lf 16577896633) (lf 16577896633))) (node (node (lf 112711552835717) (lf 13423108168) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339638579221) (lf 8264952088618760306734) (lf 31339638579221) (lf 31339638579221)) (node (lf 1777753) (lf 91269867831334) (lf 1777753) (lf 1777753)) (lf 3490079)) (node (node (lf 99516339626131) (lf 8264961079325340647440) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416622745) (lf 123158724870216) (lf 12416622745) (lf 12416622745)) (node (lf 876647) (lf 1130533262130511942) (lf 876647) (lf 876647)) (lf 3490145)) (node (node (lf 119307280490633) (lf 112160387203096) (lf 119307280490633) (lf 119307280490633)) (node (lf 1613893) (lf 747682759824424974) (lf 1613893) (lf 1613893)) (node (lf 7449960491) (lf 135249326424076) (lf 7449960491) (lf 7449960491)) (lf 900799095143686160)))) (node (node (node (node (lf 1204357) (lf 864774695835664408) (lf 1204357) (lf 1204357)) (node (lf 846763051944411276) (lf 963864888726962204) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 118210990497927) (lf 1107970730014720014) (lf 118210990497927) (lf 118210990497927)) (node (lf 1648378493627318318) (lf 828740402130911246) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 10268778631) (lf 1409059) (lf 10268778631) (lf 10268778631)) (node (lf 11611234443) (lf 7527172388865490616350) (lf 11611234443) (lf 11611234443)) (node (lf 16040681615) (lf 1269840) (lf 16040681615) (lf 16040681615)) (node (lf 25636552814) (lf 14496235600) (lf 25636552814) (lf 25636552814))) (node (node (lf 10671497359) (lf 6420151563962208682000) (lf 10671497359) (lf 10671497359)) (node (lf 9002839869819446395028) (lf 7379517383576880857140) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827027) (lf 129752774836272) (lf 1827027) (lf 1827027)) (lf 3211577)) (node (node (lf 84022336846697872777953286) (lf 774706007527112728) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 2056363) (lf 137997836746760) (lf 2056363) (lf 2056363)) (node (lf 1876069) (lf 1130534362850115672) (lf 1876069) (lf 1876069)) (lf 3244399))) (node (node (node (lf 1409392645) (lf 819744752848519196) (lf 1409392645) (lf 1409392645)) (node (lf 417827) (lf 7084369465202851627036) (lf 417827) (lf 417827)) (node (lf 57729796874309) (lf 1130522263658627092) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443662515) (lf 135249997512726) (lf 16443662515) (lf 16443662515))) (node (node (lf 5033287691) (lf 1008901984982138926) (lf 5033287691) (lf 5033287691)) (node (lf 61026184060967) (lf 864790096044884020) (lf 61026184060967) (lf 61026184060967)) (node (lf 1728595) (lf 828752501791981604) (lf 1728595) (lf 1728595)) (node (lf 3514795) (lf 972878680487821360) (lf 3514795) (lf 3514795))) (node (node (lf 44533509398543) (lf 6420178585559972954128) (lf 44533509398543) (lf 44533509398543)) (node (lf 135801968320663) (lf 123157382692916) (lf 135801968320663) (lf 135801968320663)) (node (lf 794719) (lf 1130534360702631992) (lf 794719) (lf 794719)) (lf 3227975)) (node (node (lf 118209782210711) (lf 11543969816) (lf 118209782210711) (lf 118209782210711)) (node (lf 864795044384964764) (lf 747682759690207244) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15369543845) (lf 675614716265152520) (lf 15369543845) (lf 15369543845)) (lf 3187075))) (node (node (node (lf 7231862348606289805445) (lf 107213927727134) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125906229502117) (lf 123155772080156) (lf 125906229502117) (lf 125906229502117)) (node (lf 972888033719779464) (lf 882790749182656534) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7986798647) (lf 11140726822) (lf 7986798647) (lf 7986798647))) (node (node (lf 95117487743115) (lf 918839882200670272) (lf 95117487743115) (lf 95117487743115)) (node (lf 167129056133136) (lf 13423181896) (lf 167129056133136) (lf 167129056133136)) (node (lf 122610110881991) (lf 1107975678689460260) (lf 122610110881991) (lf 122610110881991)) (lf 3277079)) (node (node (lf 12013707411) (lf 6715398548333900709904) (lf 12013707411) (lf 12013707411)) (node (lf 12416639157) (lf 109964048269376) (lf 12416639157) (lf 12416639157)) (node (lf 193520556818512) (lf 1098986071620747332) (lf 193520556818512) (lf 193520556818512)) (lf 3424599)) (node (node (lf 48929945329673) (lf 7084369463003828371480) (lf 48929945329673) (lf 48929945329673)) (node (lf 1153027620231151800) (lf 1071941932861472780) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577781959) (lf 891787498379329544) (lf 16577781959) (lf 16577781959)) (lf 878287698908119056))) (node (node (node (lf 10134610055) (lf 1008913529518686238) (lf 10134610055) (lf 10134610055)) (node (lf 127005875364007) (lf 7084360459103108497438) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928820162573) (lf 11006148635) (lf 59928820162573) (lf 59928820162573)) (node (lf 17248985305) (lf 118759604551736) (lf 17248985305) (lf 17248985305))) (node (node (lf 7527046280383705464964) (lf 13690830883) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 64325255864357) (lf 7896026214343152943150) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332287234073) (lf 1071947981182058534) (lf 53332287234073) (lf 53332287234073)) (lf 3227941)) (node (node (lf 99516339626117) (lf 109960827043856) (lf 99516339626117) (lf 99516339626117)) (node (lf 1515673) (lf 698134917183275016) (lf 1515673) (lf 1515673)) (node (lf 942147) (lf 1130537660177088582) (lf 942147) (lf 942147)) (lf 3195235)) (node (node (lf 972861642219094152) (lf 8265105198911463276568) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 125907840344261) (lf 1130504671069667342) (lf 125907840344261) (lf 125907840344261)) (node (lf 9224444023324234301610) (lf 828739302619283468) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 9663963152)))) (node (node (node (node (lf 1335431) (lf 10201096216) (lf 1335431) (lf 1335431)) (node (lf 8117414155484147122316) (lf 7084333436405832597532) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1646665) (lf 16845537300) (lf 1646665) (lf 1646665)) (node (lf 16040911023) (lf 107762072190996) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731907717) (lf 123156845822019) (lf 9731907717) (lf 9731907717)) (node (lf 15771984011) (lf 7896125284738862252062) (lf 15771984011) (lf 15771984011)) (node (lf 16040845455) (lf 1269864) (lf 16040845455) (lf 16040845455)) (node (lf 2105569) (lf 2097232) (lf 2105569) (lf 2105569))) (node (node (lf 11745222795) (lf 7526956208386795044880) (lf 11745222795) (lf 11745222795)) (node (lf 31339772698647) (lf 8264961099116549947444) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728715) (lf 138005084799024) (lf 1728715) (lf 1728715)) (lf 3375425)) (node (node (lf 118207768879251) (lf 7084261376612771282968) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362575925) (lf 1071941932593037320) (lf 4362575925) (lf 4362575925)) (node (lf 7047258149) (lf 138004547862632) (lf 7047258149) (lf 7047258149)) (lf 3482023))) (node (node (node (lf 4630683653) (lf 900805692213452828) (lf 4630683653) (lf 4630683653)) (node (lf 1466531) (lf 7896026204447548293148) (lf 1466531) (lf 1466531)) (node (lf 57729259970569) (lf 1130534358286712852) (lf 57729259970569) (lf 57729259970569)) (node (lf 9224480056519836713138) (lf 7969876227838769135638) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11476787339) (lf 918833285130780707) (lf 11476787339) (lf 11476787339)) (node (lf 11142328842871013425166) (lf 963869287847215156) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 16309182611) (lf 891802896575283236) (lf 16309182611) (lf 16309182611)) (node (lf 3227913) (lf 8707746009480191049784) (lf 3227913) (lf 3227913))) (node (node (lf 44533509398537) (lf 7526983229984559317008) (lf 44533509398537) (lf 44533509398537)) (node (lf 9076626847213796245654) (lf 105565330604086) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778271) (lf 1130512371275055172) (lf 778271) (lf 778271)) (lf 3457353)) (node (node (lf 7896026205551489900690) (lf 6715398552731947221016) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12819292335) (lf 882790748511567884) (lf 12819292335) (lf 12819292335)) (node (lf 7986815079) (lf 108860778528776) (lf 7986815079) (lf 7986815079)) (lf 3416479))) (node (node (node (lf 2617319431) (lf 864780749256523806) (lf 2617319431) (lf 2617319431)) (node (lf 1368103) (lf 864785697058848798) (lf 1368103) (lf 1368103)) (node (lf 12175328511995280900106) (lf 85222218137622) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16577880247) (lf 17181229094) (lf 16577880247) (lf 16577880247))) (node (node (lf 86321394720901) (lf 13087801408) (lf 86321394720901) (lf 86321394720901)) (node (lf 12282405043) (lf 14362706006) (lf 12282405043) (lf 12282405043)) (node (lf 118211661586583) (lf 882796796832153638) (lf 118211661586583) (lf 118211661586583)) (lf 3375389)) (node (node (lf 1220629) (lf 8264925050528321617936) (lf 1220629) (lf 1220629)) (node (lf 12416639129) (lf 7896125303430559924288) (lf 12416639129) (lf 12416639129)) (node (lf 123709958095064) (lf 108857020432411) (lf 123709958095064) (lf 123709958095064)) (lf 3391835)) (node (node (lf 10330573028832560988168) (lf 8264961083723387158552) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 565315) (lf 1107970729880502284) (lf 565315) (lf 565315)) (node (lf 1621353597059760200) (lf 74773770665992) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 107213927612432))) (node (node (node (lf 13355901063) (lf 107214464712756) (lf 13355901063) (lf 13355901063)) (node (lf 12416508041) (lf 7896017198347805163550) (lf 12416508041) (lf 12416508041)) (node (lf 130306960629957) (lf 16845684774) (lf 130306960629957) (lf 130306960629957)) (node (lf 140753999134936) (lf 108864805060676) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 1171471) (lf 14362001443) (lf 1171471) (lf 1171471)) (node (lf 101716973740197) (lf 105564793733166) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441666201) (lf 1107976778201088038) (lf 119311441666201) (lf 119311441666201)) (lf 3211559)) (node (node (lf 810731505810817156) (lf 123154966773776) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1548467) (lf 10402988040) (lf 1548467) (lf 1548467)) (node (lf 1990885) (lf 138003205521488) (lf 1990885) (lf 1990885)) (lf 3342691)) (node (node (lf 972878684850651272) (lf 7084261378811794538524) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 918844288368394372) (lf 1130512367651176462) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1639370194860933196) (lf 675618014800035854) (lf 1639370194860933196) (lf 1639370194860933196)) (lf 734172511369134104))))))
set_option maxRecDepth 524288 in
private def p31548 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x662254c7b90f19129625285190951169e2d386468d931edc36447978f5e1e5a7d1cfa305ad1c663e3871906f5404e1199012a0731c7436c440b87c2102a81bc31f202940d60f79033808a02c2818c665067d4036036900ca05f1994274440387ce100a816c51f0a32138a7d1cfa30df940ae191865aa0530c7c13450118a3e138a7dec3e7009e3ef2806d011201a023a813c461094d023e119808ea04b17ac2ff5023861205f2115c22b1fa140862c4858b00554036806873a9f7b120c200447d890211f429443358b8e1032198c331066a0e6a3d4c71d0f651cbe3dc87770af51ac6358872e8b9b196c3d087b70f51000e0018108811f17347de408d811a0004047501f87be00d41fa501d8b9e3e8280dc6cf0dd5406614e839a9f5712740a7472b9f561caa80bc0352005405611985cf04d1404e15a8266a0230f842e584c7081d403e3c385e48f131e243814f939f261c0a806c7650e01402e2cc85e4a0131794803cf8b0f01401615b8266a0070f7c2d383f49f271c7439e840c89d70fa42268f9289d313a428b84eaa00318cc2d985949f2b16cc7ca4ef987ce3be236bc3270dad1e2638e87890bc137ce019802f1be51b063b286c08683175c03a841c867f0cfc1c383409fff010c0a28fce9eff08c47bf46d784661b5a7fec1c1037e005c08b80b08d971ebc3654ffb802e004c0dd46d78b8601a4134431b8f361b5a18bc31b06fe0c5a7fcc2030a6e1a6477382229fef151c20884e29feb06942a484e69fe7150c2b14e7787462ada0e1c1c31c3a075c73b41c383aa076c71241bf838600740df4ff18a723dc271ac4610945386670c8e251cee072c71a4e199fe238740e98e189fe307640e68e2e9fdf05540bc4fed8a063fae34f85649fd3008c06d8efc818312a425080c102513f9e2e085e49fcb16dc12e4fe3817203ca7f0c11d005509e61e083c304f13f7e1f385b704ba05bc01580db08093f761df83389fb705540de4fd98e3a1e227ebc5e50d531aa43c04245846200e41224fd582aa05fa37dc5e5046200e437d4fd38d4218b27e8c0b902513f3e05c80f69e17081c78585289f9b08ec7e5c5d904f13f26286851109411ed61f3852b0809159e1b983da8457152c11545658ace14342b2432b86561f2c38ac7b50e293f1e1f385b308093f1615382af052e03d279cc3c31e710876102821c9f870dcc1e94fc1817203d27dfc23d052e00aa7d0c0611f413ef619082688d531aa4399840c9f77007c2ca4fb98b9e10361f0840c9f6f14742514fb587c201b420747a58f361e927d9c2df07353ec611d85d50b293ebe77b86ba9f5b022437ac6f51f571ee435e4fa98f0a1c3e3d7870e9f4f178c1338fa59dee1e023a6c7650e993e8e3db870a9f430f8420680891f3f1ccc3db86ba9f3b11142158b929f370a541644f999a720bd46204f9780de128a7cac3e708a23e4e02484028c73165434486390a513e461d083cc87e70f7c1f94f8f87c210227c6c6f31f171edc3994f89846209127c3c071016118d634486349f0b0f7c2ce843707e53e0e36386f69f03150c2af46358c6a14a27bfc2f50b3e00f41234f7d8b3a10ec2f24f7b852a02fc0944f7982aa05ea07ec1a50a9208ba07cc0f9002a03f277dc3c11df53dc67b885549eef080c0c582229eeb0e8c29a8f738aae3dc61e78f6f8ede1dc439243dd840e08aa116c6b50dd9060e28a850d045905f60be801703050f6e1ee837d07b53db602983fe9ed7155c7b4c69b1ecf1f143b346dd8f6a1b727b2c59f04893d8e09c813b1ccd3d862de85e6858302fc16081289ebf0b9c1cd4f5d85be0cea7adc05302fd3d661d183ce8e2f3d2c38b4f578f6e1e027aac3e704720154015447f8b5e11fc1fe4f538b5e11fc20247a79ea217923c9c7b70f251ac635887a6981f304460785289ea33d2c3c14f4f8b6e01542004f4d8eca1cba7a5c7b90de93d260aa8f4780a20c3c0bf46fb8f120914359c6b30df5030e10580c29e8b11842444f3b849600aa35cc6f10aae1ae43b946e99e761ba27a1c611059d3d0611d82789e7f05540dd4f3d824e0b3a79dc7c70ecd3ce62a58207024e08b2798c2051e613cde11d85db04f11b1e3d786c68da31e6c368478f8f5e1e3a79ac7b90e551d4e3e387529e671b3c3b447578f7a1da235ac6b50ead3cc629783af04393cbe39787650df13cb61d68f129db714bc76d4f2b801200042ce83f31e531794793c72b0f721e0a76fc57b1dbe1e2a792c29505953c8e37287c09e4303142fc8f129e3f1f143dd4f1d875a0f4a78dc37107a53c661b38ee29e2f03b410e4f15847a08fc1cd4f13852a0aaa788cf0307991b8639086cf8f7e1b8235bc6b70d9d3c3e1248f0d87620a92785c15b04551c4e3df87129e130fac1f685289e0f0b7c782c29507620e6a108c20104213c0e3de87209e030ecc77fc17304353bf610e8219076605fa77dc207034608aa77cc5b308053bde3db86fc9deb0b4c1e74ef38fa20f2c393c6b90e4d1dd635487750af51c263cf87089de305540154eef840e08b2776c24f05111ef63df87bc9dd71c7c774c7c70dd13b9e3e786ef8ee21bba3e2c7c70f893b9606282aa86cb0d94771c3ab07a53b861d882a69dbf1edc3ba4edd8f8a1f1c38f4edb840a03c41da821c8dcb1adc372421b840a086a76cc2010742084276bc2030a72088a76ac4670941) (ReplayFast.packedGroup 6 0xf32882c5c1086600cc881c59f1fb117d62fa82a0a20300d404550978d82425a822c59f20891bee2cf85bd0df54146017805b20a143fe26d844b0f3543f602a84029fb33f6404444d789ae13542944fd78b7a3f5a87dc0531df140ee24a903aa00b172480245a985ee16a412350f98b8e00bc09d8fa088c7118c2fb471785be0cf21a7c717069d43de2e4805f026a0af40448faf04cd43d621585e2a1e707ac7c350f19e520fca877c06f028a07ac05850ed807e0bd412350eb80d20c7c82950e9848e439e7a885e6a1b7010421290db048d439616f83bf06793ea616b8fa90bcd438e28684e6a1c30ec478950df833e057286ec3bb06c9436e7a587831fcd436602085ab20aa0bd439886b3048d435e0c386a6a1ab25e448e818d1279434e7bf87a78b3e1e9a868c547204d433e7bf90cd9e961e0c2f050cb8a960f72864c173076614bc10d50c78082167c862c5e30f063d2c7c450c38b3e179285cc5c3206d1c0e0208703048d3e962e18fa489230cb485c8f368917122c2888490a183182c314508f9e8a118428684a08e6f1704215840d0e6e3e2c3a58781211d42fe16390bd8baa3d0285dc02b035a04a285cc26b024e06fa83fd07f1fbd42de1e0833ca09701ac82545f386b60f4a05dc5f301750f561dc83d4a107155481ec7070ed1208e16f8310904300dc0a981cd207a20844119082a16b254c2798914853b0a742ca50b38a2e147c25350b18cd6188c2dc50af8f06177a856c51d0a4e128a855c2b90c2d02ee05d82a0a1133f7c23a9088a1530ef41ec50a788e63e12844d089096942963678ed8a05301a48144fa59f4a41222f4c5e92091428e0e9832309962772850c781213f3e2c7dc509d9f723e2c3c09036a1373cd484cc7830bcd17a677b85e8a12f1e1c2f350958b3617927efc03b1fbd423e25a85e308d6423a355c3c1045d04263558108a12718842525091875e086a847c597080142361e08226817b02f407a508b85c20572365c2e502b91aae36586aaa1131d2c39645e98f02179e2f485690bcd421e23280c2a10b32fc6608528a1070c6c00850818a9608a283fcf27206d3e967d29036a0fb40dc2ce803f20eb1e0c79a9054a093019482450418b86099a81bc59d0bc540062e9841c9ffb1e042f04fdf88ea3e127d3c6870c661a1237ec6fd1f713d962d784009e2f05543d74efd8a2e147c25147c781aa00aa3dfc6a507b51cf67dc85cf056a1bf639e86fd04cd1ee603385c1085641d420647b78d420f6a3d8c5990bc11b4636880108f5f06f40e083c10a963bba3cfc7970c2d1e6e2ed841c8eff01dc7fe477d84723f7a3bdc2051df91de62e18fa68ee3170c2f3476f885e41023b2c05b20911d8e1f390008ec301b481b475f84623d92112c20304491ca62978f16848708c412142478462091a109c2010425083e100820e87e30f7c1f842238406088a131c23304c5103e1f0840e84cf08cc1334265846609921fac43b07e91bc639486f08dcf1ca437347118ee21c4238ec7710edd1b0e38e86c28e0b1d9438246af8eca1aba3adc7650eb51cee3b2873a8e8f1e7c3a3473f8f3e1cfa366c79f0d991c1e3df870686f71efc1bd47458f7e1d1238dc7c70e351d763cd87b088bf1ebc22f42938f5e0a4a3a5c7af0e9512e63dc84b885bb1ee416e46ad8f721ab2362c7b90d891a9e3db86a68af71dfc2bd47518efa15ea3a1c77b0af51d063bc857a8a171d8c285471b8eba142a388c7610a151c1e3af850a89731d4425c445f8e82117a382c74308bd0dee38d837a85bb1c4416e42938e0e0a4a356c7050525004635680108d571aac00846a78d4e0042357c6af00210cd60338334a02b01b480a434187d20d0213cc23b04f13f9611c8fe4a0f716941224fb980da3ee207ec20701f93db61f38f6c9e3b0eec78e447f87ce11fa7a9c3e71ea50b0603c82c082bb08240ae463f8d1218fa150c23d0541085e10282168433081410c421f840a087a12ec23904b90ffe1f383fe880b0f9c20245f78d1617da20ec3e908390bae11f82ea8453081c114422f840e08ba113c207044d41e61d4869088030f9c20043fd87ce0ff27b5c5d71ed53cde0408f369e9f0f9c7a75077871e0e2419d50758e761d943c385e6a0131704204c3e1201210223d4c19b00550abe21d87a885530aa41c082aea0e7199434150718a22129a837c5b309d541b63108628a0d7188431543f5807e0fd2834c1190299419e22783e909b20d027dec04908a53d5e2868511094509a62e082691eae3f9a783c5af1f791cce1df8f068e070bb40bf46fd8e3a1c0a134c23307c21bf43998269081e0c7426081c0a0cb11842464fa784660adc7d34f938b823e4a354c5c10d511ea601f8f7d1e4e0fd236cc7a90db1418e7d285e4a0c316742e08fd6a0bf147c276505d8a96416e23084a09fd314bc7f450598b3617821fac3df0b3a0fd282bc23b0511412e1f0904aa0ab0f7c1fa5053846609a2814c2330b8640a2828c12d01113f2e03e823b066e3f2a827c5c10819413608f802aa0971324207500584664012824c5c32025411e2ce90458b7a178a821c139011141062cd8fe69fb31b0c7ec85e2a07f3f64361503d82a607340cc503b893614a27b5c3e900fe138420e47778bd6185c2bd87950f721dda3c6c5371ed500362e285eb0cb61eac3d987b90e3a1ddc36c857b001a)) (q (ReplayFast.packedGroup 6 0x4bc068416187060e54155859302c22dfc6c28049191a14542938049091e11e47d7c09f129e04f464b4d85805a2ddc0248047177e2ecc5e7875f0df23d348538bc682c305845d74b9d80c2166421985c11fb1058609c80830c52164c0168383072a0aac2938515091a36147d78477173a36046b080551c9608c488686f30df21b0424e814b1802016c0b090ec9f5f149c28a848d0272020c1c1839505563eba6c2c5270a2a123409c80830b260e0c1ca82ab1b0a3ebe0a8894e9b0b018409c8477173a360402a91051c9505860168205129e24943ee8477173a032402986a702c230ca395c3f30e5602226b6cf4b0e19353e09f8139178d345e1968ffa99970cb40dd4c0f8a7247625e9c2b9025e0b5a44ac4451a85223e030882d811240fc81b45938b2618a239ec73d05720ad467b473d8a4e147428a852317de0adc607459387060e5415585270a2a164c68b8bb9091a225423b8d0a8b270e0c1ca82ab0a4e08241c585150416223c416859305922f4c11c8f550056123c1f48ccb176e2e9c5df8bc300ca1cf42128bce9997353c9004bd387160e0c1ca82ab111e164c164882d0a4e082428a820b19962f4c900802b07ce123c6a7c89508f233ce66f82b517f1332e5db8ba7056a48025e9c383072a0aac4168593111e160c293851d0a2a12342518895240e2e722c9c82d07060e54155888f0a4e145424682090416081c44a8b9d07ce00ac2c985830b161644200862123fe02b40944bbb9f5e022244ac2090416224c44a802a973b2e7423b8473177d2e765e384791a8520b61c183950556223c104820b19e6361401582390b062eec6a792071ada173c5e982391996081441680390b0648244498401019a107c3ed8fa1015a2e72904c5270a2a1232903c5270a2a481c2468400a40f11341434bbb87060e541558bd30a4e14541f7848f1776224a6cec0ad050d36161c1839505562f4c293851507ce123c6a78895177711d46c2488f8a4e082428a820b047600ac1f383e9091e2eec5e98d4f1ada00ec4478ccb04fa2e746ce8139087e48162e08fa0911f0f9c6a7803b040a225441780cd1b3a1f7c1f48d6d07ce353c212875f111e1be405686c1173a01840444bbb8a2a149c1f3848f07d22eec2d28895240a2efc5e18041179e170421290c4a40b0f9c01c84791a960fa41f38d3d0b4a1704901d0cd0ebd2eee1f483e71776225423c84771a852eee1048205177e2f0c5d985a304f609f45dd8b77179e00d421f80610b82178c3c386c10116071c0ea817b17514806104820b10fa21ec01551ff850e08e401582530b2947f61bb81fb00a20a328fdc6010c0e16528fccf110d2547de2a48665036e139a849c411024e424a391c329079a1c5439151f5847a08ec16451f3835e06d401551f18a6e080438351ef861e0b428f6c29b059d47ae1f383eb090d47a61e08549036e0f728f3c3c10346089a8f2c549034a08a28f1c549034a0f728f0c3c10366089a8efcf330aad4776076821ea3b7147c28c84e6a3b308948ebc6e90aa947563e28ee92366089430880ff0955417e2a3905f0955474e32781851ff1474613582cca39f044c20d84a4a33702a48cd51cd82e60c5a8e5c50d0a224672168c5b504b90b361688389059947262a3819f0a02139a8d7c3b3235d471e08c8621059d4716135833e9f0314147c051c384d641dc16551c18f961a628dfcedd0d3146f60738218a377031410b51b9897a05728dbc3bb1e3546d620d8e34a3470dd48d143d787560d9c1eb51b38a7e1a6a8d8c469018546be0b98216a2c3057c8b04f1987763c628d6c3b907a53e062968f80a3570cb403e8f3e9e8703fc7a151a986d20f5a8d3c6a1229546962968ff2a3470ebc1eb4f3181ce3cc28d0c52d2329467e2308486a33b188408c84a6a3370ddc146518788d2461a8ccc6090c0616528cbc64120f1465634f8ff2a32703948c8c0a902a1463e2828fea8be70ee42f947bf86ea1efa8a8c6a122a1463612482e1062146260709188a3170924188518981ae00aa8c3c10f018546161248282a3070b7c18a51818a3212328bfcf030d2145f62d78402a2f71c443e051798c9e061419f51779e061a4a8bac0e902a145be1da916ea2e71f1434d51718c420b2a8b7c52d227145b61d4916b8bf21a4a8b4c1730629459e1248312a2cb0eb48a05163883216528b0c6410629457e072821686e31a841b8515d82be0c5a8adc0790055456604b828ca2af14b48a651558c1603a415551538d46159a8a8c36907b5453e03f8f3ea29b1a947f9514b87720d741eb51498d323b9c112514782ca08428a2c38f054d450e38887cea2830eec1ec513f87760b3a89ec6590d3144ee16d871886e30dc41ed46db822a0b3a0eec6db03b944e6072821c8db71b3c36d5137830a44d6327833ca26709ac16451318b5609122d4c5a905ee0d3a876c05b0266021a37ac1d521da1bd4046512f808216a479790029de301dc778512d827e0232895c1551ea9055e0ab82eaa2530974078817ca24f01e485f5125806604e47d6910c9ec73d8c04651238b86430a890c04d02a1447e3608787223b170c2f2511b8d7a44667a5875ea0ab00c421e9054a22f11142f350fd8b6e43f2381c5ab0e0544562a48eeea22718dc17551118eaa1342887c04f07fd44362cf8244a21716dc02a8404a213425c04451078e42) (ReplayFast.packedGroup 6 0x17043d3c7a72219251621584371a7921ee01583e909451f6e0228180891f0fa4250416180ae0e541c1838b0416081c5c882a502c21f6c24782cb025204ac4a29200891f05845c6848e8fb705845c68c81091e31f415b8ca4891f1274649416187060e545c882a5192e015c6408161173e21ec39e8b8900722ea488686f70df21b1c7a6848f1fbe33ca247c13d0b5e01245d087db015a1004235848f0c46306a5d4cc09056a33ba5c4ccb1056a2faa43dc38b072a0b241c18b91054a21ec64b8c81173e04f41c5839505922e341c18b91054a015c104820b171200ac4a2c09f12892e86104820b07ce01240154b9f971a325c02b8c810412082c5e18bb7174e0fa45d0802b00922efc5cf8fa5179d2e8664b838b072a0b246408bb7174e04dc15a814d0fc52e7e5df8437179d2e36293851d080e128c5c6840707060e545c882a5192e015c6408161173e0cbc5d08ba9085610846a54ba9827a2ea4053809f12992ea6104820b175200aa5d0c209041601240158ba11753222c1058207015a18840944ba1883e45f25cfcbb717662f3c2158b95a142448a2c8c5910c1d2e3664b83e7171a2efc5db84210b9e42745e74b8d972a0e54293851507ce122464b8057071645c41f3820b040e04a4646847508422e325cac527080e3eda5c8cc97041608247aa85270a2a122411c8057008e00ac5c48c81175e082c1048239008e00ac7aa8c8d027a11d421087f5171b02b44764b8987d2324a5c1c239008e00aa5bdc3950716082c1038129093a0b2a362c6c501a12dde08c814a83e308241028051060a07c40bc405780ae327a447c5c71f411f767c180d0846301448f7405782c2223c2f8805719020e541048383041622542d78f55054a08c45bb8b83172a00e4886842b0dee2e44363849d16f6123c235860e84630e0c1ca820b0412015c44a8f55054a223c20f8c81040e111c22284331a9e35f45e38df31c963584118910d093a400437986f90296300426d86c10fba24d4059805b18be435c876488f80ae0824105888f1eaa22565c4843f11292e265ca84371719223e02b8c810416081c4478b77173e2e0c5ca910d027a1bdc3878bd305ae2dec15881510251223e104820b088e10fc22284331a9e350c6be8bc71be636247258d6107ce443437b86f90e1e1b0416b82b719ce08ec87f802b18be014c0438c3280af32045bf805702c2353c5c4802f1742223c90285270a3a14542919085224a1bec02f805b00ba35c46718bfd18b642fc196828c974b34f45c38cba911f00bc6a78527041214541058f550912115444792051a79223e0178ba51ac217044474ba584720824102820b1fbe11d483f873111da292c2e086c30056093c7b18051165205946174ba196fe058464080571712149c104851504162e846be8ba519863d546a3848908b611d45b44ba5a24a1bec02d8d95093a30125d0c1611902015c5bf8b89174a31e40b08c8116fe015c5c48ba11a9e2e941f48209041608e47aa802b00a22eb46a98c2b1ec200bc3c187871e6a1b047b18087038e06f45d44bad87d200bc5eb87830f0e3cd43608bad1fbe3d8c04381c7037a317a5ebd047211236225d0cd4f212e2e825d6c209041608e47aa802b00a230cc7ef8c2a975308241058c4b18be3d547ef8c56974300bc7b190510112071c02e81bd17412e9688691250df61be402d805d0d823d8c0e381bd18da2e8624e8be29713353c5e58b8917422ecc0199097242a02240e3805d17492e865c483e90412082c11c85b11eaa00ac5df802d00a22ea45d09215010e071c5d2c1bd17592e8635e86c11e6a1e1c8019047206e2f6c5eb85bf0b8617c45ef8bb70c663ec25c4c20904162f0c5c485c100c23d545df803510592e265d98bc3170f01848824b7d81120184649432f8a4e14742504309893a052a02bc2090416015c1978b77171a3d541848b82865f32041978bbf0bce04e401787830f0e3d2c360910d1ec6022465d81db00be349413d8cde865f3204104820504163d541978bb30b3e00cc2f387830f0e3d2c3608247242a0bb40e381d103ae2eb45d480531fdd0cbe1848139041608247aa9097005e08241038f630112071c0ed81d100be32dc6258ccb19610c26873910c80af015c640408b80c2103a02bd097065e485c84d803507de0fd48018c87011604e47b18089038e015c02f820519f6408c6114057811604e404480611ec607440e38209041608ec13d8309185e015c90c4309840a081c5be408b840a2ea45ed830902fa071c0f2808b00ba2eb25bed1ab02fa0c24638432fa42e2ddc5c48b7d0b7616f42df85c3173e2e945c3832f1e82449c1588b7b025e3ea25bec03b0b3a082410285e5055e1e0c5be8f351e96400c8988ba117060c240288180a42f167410482052436179415787830f0e3cd47a586c1242e2ddc5be803b2262400c5c18ba100a20c3c0c0521ba132170c2e0820904163cd47a583f50bce1e1c360921716ee2e445c38b7d226208ec5c1805124330fa4015521783b648560468f63027e2f1a909c5f11f61484611c823b0509483e1f383e908ad06f6104820709b606f2906c59d0b3e340c02a8cb4a41716fc2f25209886e41fa903c06123ff076c04550218412082c8104d858b0a183a0b0c1611901072609e8475129d05860b08ca2810f01740e480868b270dac188448f8166))) (q (q (ReplayFast.packedGroup 6 0x10360418b7b1b1204ac2de8ce700be20b2197c1bd01c6041c197863307d22f4c026840d0bd21e0a319c49d1a1604cc600432f81c60fa45e98107009a06f419786bd0bd33d2c3af8e4a865f167483a8089065e1274206d0471b110cbe02d8c00837b038c083832f081a013c025804d037a17a4319849d0dea167483a85e68deb081c65d8c2b0b3e354c2de85e30f061e1c7a586c11efe02340438d25038e345c62b4633809e17a4026804b07d2328c37a8cbb18562fe42cf805b01121af43608f4b0f0e091c2f182fb0b7e16f46ab8d5b0c66354a37ac04f0bd201341f48ca30e621cd435e86c11e961e1c3af9047206e16fc80186f48e6b022402d8be68e63081c3988f350d861e0c044808d206e016c02e81c70b7e2f8c60b83371ff51bd66678cd719a618ce2f886330b5a3ec22f4cca3040a04ac09f81351a062fcc24e8d1b0b7a40dc3c18f351e96306c60980f8837b103400980e3037a04ac09f813516f62fca0dec107081a012c009832f01c617a4044808d00be01740e38c23189e06f40eb8cea8bd3041c206804d009e006419780e30d821e1c2f486f500be2eca37ac6c10f0e1af479a83e91946337c0f885f10ba6400c81b8cfb0b7e16b467f86330b2917a665d90b91961103619780e307d2041c651820904162f4c206846b090617a437a873501121af435d8f351dee306c7c28cbb19be08e43b2802b00f62ee239ac2090416016402f802b047232c237ac0e307d22f4c0418241050d17a66518205041604ac09f80f318263cbc60d440d81c60fa45e981070106328c102820b01f60a8c143432f81c60fa40838083194608141058001005a00d40198031175e2f4c09f832f090603ec1518cb1048a2e9c2f4849d17710cbe65d8c2b0b620a8c12e83050515038e0838ca3065e1034071802d006a00cc37a848319191bd6102820b01f60a8c65d85af0809038e65182050416038c37a8b7d025603d4079873505461cc46048e4a96fb1bd49028d608e6b11ac5e78bc28deb038c09f86f50d7a2df237ac13f1946149c102851d0a2a148c1058f351e961bd46468f8508d603ec151875f240a421237acca30b5e120c20240e39946004c027804d174a1bd423580e30e6a3cd45e78d3d178632ec5fec13f170d2e96026801301c21cd47a5875f18f11cd65d28735209e324a5d2c20b040e018402f805b19c62ff416381288deb0134025804f040a081c07c812b174a1af4044808d00c2017c02e81c71a7a30bc65f8ce318b6167437a8d171a512e965d28f350b3a48146178cbf0dea400c1fa8d291aea19ec6b2440d994608141058d0700c210345d780890d7a1b0479a8f4b0f0e304c60d80fb241a3f9a60dc46b0906342c7c28d029827328c151875f19692ebe102820b175d10360308ca3040a082c095840d005a00d407a84831a0510360958ca3040a082c20680f501e611ac2418d0b0546340c7c28cb50e623026359875e881b17040268cb50ebe3e342064beb9ea21d7a5ebc2a31c952f0e2418d42974f08141058d53174e333a5dcc20504162fe45d38bea975f00b401a80331a0632d45d3c483054603ea083c107005e2eba083c1c900ae01640838bb900f22f0c5eb8ba7203a33ba5e1cd6917863584017844522112f5e2e0843303923e825e7c59d07e52ee608390ac974f10b46c0410780ae020c0408107050d07c66778cf7208e337a083c08300ae0204145807b00fe016400981c917722e9c0838c09088a3002083c41f0106328c083917d1129041e5e78c6719de2ea46c0802f0166110c0838d910d7607c40438c38974f01ec03f808100b22e9c5e78c67181233bc5d48bd6974f01ec293851d094e007c65185f10b6200842e9859500f601fc040805918362fbc5f18ba70b8600bc04486bb0d823bdc3c386d70bc6305c2cd86331825306e0408c1b0d763bdc8248c7c983741445d74bb980ae01ec040807f003e328c66d8bf31a262ee46288d0b0b8600bc22290f720a2346c35e86bb0d8217c42e98f351dee1e1c7ef86d71a0634843b190951a391d5e3ab8692980b339c15a8c008d631e9432345a78d62169a5efc14500ad2f6e03790ac97af00bc82880b3020e1aea5e9c209041608ec040802a978f3eb47c44bbf8a4e081428a820b01f203cc0278486976f073c0464b8380be0222119c20904162e0a083c2330d923bdc1338263020e15cc0c886a6976711142e19102975b14fc112482d912a20b46a14ba187521a4a5cfceeb07992e4627a818d18c52e368868d6d05ad2e2681f900a8da310b487c4245856e3e8c80241698da205a20e4c05719022ebc097813917ce01bc5bf4161808216ac5c49130814f05840538425087635920b0cd3d1a9610bc6a340a79ad2108c6c84057814e360402b816104762e840538d430b3a2f1c2938515091232041ca82090706082c13f827d054a392c1228f4b0f06072401583e91ac2251621285c1206d07267258d2d070608141c88045013e30cc1888faf05ea282c0668946814f149c28a805702c208ec5d0848919020e541048383040a0e441058baf027a09fc13e82a5128a0fa40158045013e029c0518311129a072421b8c2b124a24540b28946839307246a54945928a352c6638d6908ea00ec2d58f8908422e2679783f2928b149c28e85150a4625145c48fdf20fe1cc42e086b3221a42125c4cd3d1976) (ReplayFast.packedGroup 6 0x45647e64fe984920a127f2c12520993c1610482e11e093f761d48fb79f6e08426bec1211af93f5e12a8175062d3eee0bb91dc9f6f3c8c83c4b4d94821bd45a64faf94521bd45864fad9fa2004c7e74fa987ee122a7d2cbdf0dd53e360b7817700553e0e37083ce9ec7068c5e14f4d9dd60f3a797ceeb044937ce057818503f536568f983dc9b2313f463c429d871e0e041ca829c9b1327dc0ca89a89b030e3c1c083129afb046c0154a8d93be2d4c0c68a8c9aeb0b8c31f45a78b4e00fa6b8c89d114216526b6c5070d0517de23385f69ad30b840154d658b7a48226b0c64106312efe0b7802a8d6f1adc39245278a3e128228ac5150a4e2efc2464d4f8436353c10e4d5b82e60c6214ecf15053a0e6a6abc2d31565354e0268fe29a9f012c07b4d4b8766087410d804b1f9d351e37083d09a871b3c37a8a189a7b3dec7e88f0e9a5b04ec6f44d2981723c3a692c2e3073534861f383e908a5347608282249a37331c18c448f87d6123a68bc2570551344e5cf8f769a1f3bac1e44d0b809e1012683c0230381340e09d8dc899ff03fc0c28226854302fc15042ff85fe0ab267dc2d31eb133de13580af051533ce14c846299df1c9c1e64ceb8f7a1a4a673c3b501e20aaa671c3c10735337e0ca853d0445336e28f848699af09441464cd38c9e1a0a667c2df04d60cea665c5950cc609dc19d4cc7871e0ab2661c5070d0d32fe32086908cc7197c33185949977308c1c38bae996f186430e8594996b0b7c85b4ca386de328a658c3b30435328e0578c9f84920a32643c547094d32061d8825718fb0a541534c79882213a230dc61b0c3e1652638c04b22511036212840c98db170c8054c67874647e2631c05f23fd317e218920698b710ac7eb4c578b56436a628c5c121e9313e21b8fa4989710948304c47802a3fa23bec0530ef930e625e91c8810f00c40434c338a7e4522617c3b322d130ae1d2914698470ec48b34c1b80ca404a25cc3e509710b7611b82dc852708d414946ad846a1ab222fc3e308bd1c161f18704982f14fc34c4c13887a405a01fc03f200530260f291aa980b0ed489c4c0180fe43fa394c2050e512f0e2a58bc28a3b16c428e42678b66099a5e9c3e917a51e6e040879a97f301547f24bef9dd21f145f74bf3877a478a5f7c53f0d32088c327818509cd2f8e29f87bb0f863ba43e28727044a46cc15c8f5897bf0ea436787bd0422458483c4bdb875208425ebc26b1fb92f3e29d913c979b197c33191fa979714fc77487c504460c8c34c4bc38786049c1174bbb8a6e15525dcc295076a0a9407580d9005609b41424baf975e165434482e31e092ece07291ae975f09bc30f8f248c6f05cc1b58317062218dc17085950c3e20b25d4c18b1dad2e9e29a8554974b2f345e58528972306dc8464b7f87122df61be82a682d302cc01b816896f714f40c6822292f3045c0a4495d8a96256608b8eee926f1554464cf670d3122be1df9132912b3dbc2ab487b83460f0419c4863871e0dfc12482a6905b0b2c16780b922b51d961d8876490330ec41b682490ecb45148b346338c66129a39ec52f04391cd61d482128e070ea437ac0cd042518ce7e8807b094117a607283b504920db4787828d071e024c04f831102de3efa28ec04d05460972206c59d1fce00d483a439184f20f721c5c05f20810d0e7a5870284cf014c202423380e205540f181c0837b082410581bc8393167c7f340f3a0c6099a071c0770389026e0718b7f013603cc0378bde81e7328c119809b01e6024c20f80571e0e325c6468437086a3642079c09b0c66149c104851d0416024c056887b19022f9c1c5823b23ea22bc15a8c7c8137328c319809b01e6015a04dc09b04660e5428e838b0a460d0c02b81c900ea01cc0378071059213941c885e91a26341c6288d0f081a13244bc45e984660d0c02b81c9071601cc1ca806f05920e4403a851d0a4601c42728207175210342f4809721a917a662782b517c510362f4842b088235921c8c0750a3a148c03884e5040e25644ae8937012e2e4448b43438c6603cc65141f18b5607c2119c40d0dea01d422783e90c662f4c1058209005608cc02b8ca31e0e408420e84db20ce0e441c58343193e18cc3988c8d192e081c054843710c6232440c818b188d1cc605881f305091bf6026828c8deb038c5bf8bdb0dea149c28e862109411bd610385270a3a082c2518bdf025118ce009804300ad041e036810683e301040f845e9980a342a206c0e316fd0cbe02085ab1f1103ce102820b01e6182c07a42c78416081c1638079025100860108fba83e30fcc7978f88820f173c37e40e38106328c08380e3083e3c1c44a80e3020e328c20f8f071a9610e46c041bd8472013401540e3993e041c6518205041606f4071802d006a00cc5e18bd701f5038e0de80e3020e0cbc0f8873107d210320f8c10701c606f419783e903e210365e9804f1a8507c607181bd065e18cc104820b03e23d547258d891a16339c2cf85e883e3337c206805f1a062fe409980891a061cf40f8463380b2020437a432f837a038c197863300b21bd603d8d0b0dea339a319c32f037a038c319873199ce017c685849d0deb30040998bbb0ec918ce197859d07de06f40718d0b081a1cf4319805b03e21af6099808883e31aec3608ef70f0e41040f8463397de36242f4c05f0ef1)) (q (ReplayFast.packedGroup 6 0x3b9e77491229ca70f7403b8eee9bfb0ec40bb80eb042d34f63dd87c5179d34a67298e03057a39b25f3cfe1044d2d6e20888d18a8e12821e9c0fd07622d6c7f4827107a62c0c47288e7025634a454a8d3d020a2f9c4684d29876203f41e988e511ce081c4684b5b84920a341d883d3168609247f48b0311ca239c095807316b627a46948a951a7a04140c58dfd227206ea694d0cb1c1a09241d89139228a15246948eee9c1b0924703c3b1008a010c89b4d29a3e63efc6944b5b9fd201cc7738f3707620f4c5a18b030256028c0578b5b22d62a5469e81051c0e38447068e05064610bc6fe81eb1c15460602180b0a2d7239447390f88a4f151c29351698f922f3a8b3c0150251458629e8bcf032a2b720eec3a903ba08428adc30107353fbe0af81fa96c30ea42fc860b0d2a3fbc5b050f98a960f7487c8eeea2930ec412a81770621451e28081fca28b01c40e0513d80860a92884c29505923c9407f8611190332045d650bd84ee0b2a5d7c0d90055234616f8c230762426c32488d08c071a3c3018baea0eb0a341428ee780e63f3265dc0732179320677391b291a342742ca866310a709cc19d4825852a3cf2347c609190103f6347829510a608141d880fd074609247d782a70c12180c1b68fe9047609bc83a87bb0f861c9c1e6882511a232ea412c2950762092415386030c120d2c5e5882513520f0c5d7507584920ec48b582a69e7b0f0c79e49c981d60a9245cc665036e0cf2347c853076203f41d1824906da3fa4146823b00e61a3c3e1872719f60f344e488b906962be416f827318460c44324817702de46647df82a68d1f08ec83a868f1e8205dc0b7858900563efc88451379e1e0e3c188507586a641d2891c53f1eed41fe23b8692932b14bc83248639dfa1392429c99510a63ebc4314fb785be426c399868922453ebe124835304d60a12431c2df05a60ec4514824906a60e8c1898fb70621214e42988629ac30d2c1e64863932a0b4c07e89c915f20d2c1d1824914520ec41e687210d9e1ef47d78d610c16218a6b0c21120f2057c6b0499586da41fc07e91370e421ef436783a30d1e39840af8211132944e61708155062144de1e883cf074226564ca834b148144ce1d18690a263193c6194f3d8c423cf2894c38705c23f847774c79830a31e2141c6110505448e16f8733077e1a2c66551058a024412884c0d91e1d44160d281f8a207151c3cd4cbba332192465d4cc78762331c18850ff84920aa287cc19b1fc143de3258251062d43d630582a89f07192434145278a4e139277fcf830de9350e12783109143093c18b489d87421bd207ec36f01f90a0e07f9026830701bc03b81f681fb0a0c6a1812b01fa08141d9817303060b7c1df8311049e46bc8648eff01ee144c14d839a830703f41418d430256060c31083a3114222745658a6920c21a443208c2f239a0e1c1c782e1049e3f9416750ed99de1f42873c4110949060e0c180a321c3093c14650db8c9230ba0c1c3b3078643248d78eff1f9e060a7a1c1a9082e13a207ec2831a8603f416f83bf04d62f5c19d887b030a193c534853f197f305c56ecee70445286660b9137044503f61418d43074632fc56580fd14d2286436f86cf1796441a50cca1907462b2c534906120f2190429f8735025e2eb437787cf1e8503f61418d4315960f0c56e86df0f8a2f3c07e8ae295bb350c1418a1907461bd456e88778a96188443b4cbf87460f3c38f87210f8a1ef45658cbf179e2b8c86d853f21ae29a286dc3a3079e1c7c3e28acb1e872f3c57186990c9e1404341490f8e420f3a43bc127204d18de11f8d6881fb049c07e42838762350c14181730c6e0b7c8c5463782e60a541d883a304923c3c34791cd054e0c4407587bb0f8616b4301823f070e1f143938637079a23445e58bcf10ee478c48742838762214c16f824904d62f5c18881e305052d368d98f431759214e14a83b10746092478782a7018a17e430586030c12026c34987bb0f821f0c37287270e6a2d341e68853109e2f2c5d783c3140d435e0d28bc2a1ab11e475d50bf9e461cd2856c7bd0d9e1cd434980c50bf24382826c50d23013fbe3e086e50de9350e7f7904d1566355c1d183cf0e421ef416f8d43197e30ba6a1cd5707460f3c38f8ee920c629a46ab83a3079e1c7c3e282df078221ec0d1833d0c9e176434c86970a76184457186671a8541367f782df07624134846c173231541367f782df07464234514904d18463ede0af86411f6d42368468feea13b1a2c14c839aa1370ec412b864b06254236169907f87460f3c39087bd20eb0b7c80b8690a0c714fc68e4fef9fde355c56583a3079e1c843de8cbf0e3e1f145e7869315c617e428086830c9e1a5c35bc6110c51050e35b8142a0c31eec3e19041979633ba3d4c1a10f51408e65f86829fdf3fbc588817320453fbe1d19041145209247f7828d209a057c0f782110d061b9c3e18cbea09b09241d8868f06221f0443186e50c163eba820c3a305a63d6439087bd197e1a4c81bc5f91031408e1698f590e421ef41d1868f8762092434750219f0608426b8c2570c960c5a6a1cd5707463d6450c87210d9e1ef45ef8d4304221a44349838115ba057c32085f908c60c5c1288d70a02f19046114fe182463f82809c2490bf219043b2468f86220c5c43186410bf21a3a7f7c2491fd2) (q (ReplayFast.packedGroup 6 0x36b6099812f1b5904ee09d8de31bd604b46e04de3826204d46d6413b9c12378c09d8dae9c07380c9288e66a3af14e48eb8222a5fb05d40b68fe09a370ec402780531a354bee9758a5ea5f34be46f581391b814be609e813f1b5934b67338d2d1b714bde0b681751fc9432e03b807921954bd62d7860ea5e70ecc1028d699e2a35a41cd4e5b85720ad472d52f18e3a155a977c3a307991cf6073873ca5db0a1c885845aa5d729641698934a5d314e4374c5570dd20892973c6ef04492c1625984b116094b962588b5ea5c7087c015850f02b9112628f84aa87a313dc04284b30891050e0a183d0a5c314d42684d078036341a5a6c7c51dd20a541df8b4ca5bf0d8c05492d2a5bb045c8f252db8782257294fc3a90d9e1ef439a8693018a4a7a96cc54b077a256296bcf1f0d254b560d38275067d4b4e139828a9b13125c31a8020951b36245464021804a00842ca516780de459c05852438b620972071c02701c5486601392189b13490c6c450f786da43da4e4c24b13914b4607592cf82e2085a966c1e907b9009e011801d02510086010802702514b2e24e84528c7716cc32642eb8c760baa964c12505994b1e1bb81fca58b143c7fb52c38b5a193295dc52f02e24aea2fac19d0be93bce7798bcea58306a403781fc9b2b15246ca52bf808607d295ec16514ad49ae1df926aa57703b410c4bd785ca2f5a57ccaef068e2be295cc3a30d254ade25d8528a56b197425d84e2a56719743309198a56349348c051cd9fc2473401552af897a05741c985288c73175c31c52ad875e42a2673c60b19cd1a561d3869497af0d845eb52ab802a008c0bf52a981d6087a1e9c3bf04d614fc5eb83d30675351e1a68d471855497630892949c93392492e8210a54f093415452a587f6122a951c24d05094a861bb828a9c3705940bc8e1a804b009400f8128a53f17e4154529d8c424a5231ec63d097a0baa94dc2e706754a6613583bf22114a5e3108626a0e31434838529584d60efc7925293897e18fa948c67125211c8e16d8722a52319dc31f528fa50a1a6a391c3470e454a3677487c5169946b61b083ad23593bfe1d08efea517182c316528587524a12944c34d23de30aa943c24b01460a32791cf230e054a163e487d124c233ba941c5070f354a0612580ef05513c6e1de8f1aa4ff0ef41d68fc2a4fb0b9419e42f38f761b7c1d2821105e641e2193c327182d49ee02181fa85a30a14168828aa4ef49dc4575279a4c2398293bc38f17ad49d631091d086b30d643db5261875249822fac2e517ad0b0e16185f4a4e70d641ed42d1808e0b42938c6a10acd0cae32c832b179d49be1c08f3ca4db09d4164526b9dd21f1450c838f169949a62fc862c83bb05940ee52679dd21f1411184cb0d3149963278684a4c717e424552618d9e1ef4108925f85f241e292ec2fb20f13c861d486cf0f7a1cd47908692a4b7193c34c52598d9e084292bc025003203d292ac04d00960c42929ce971b8604d47055251826a36e2927c31500a20c4a926c01b002603da925c53f04453fee283845a9f0f3fec7c34eeb879a3bac89152498c42409a8aec64122b9491e3278d6ca48b1044431c54710c52ebe0938baea487063c0c58aa6a483184407f82cc84b705dc12d8316a47f43b434d523d847a08ec165522f9fca48ba91dc26f059948e62838458a46f0b7c3258649199540663459018a46b48b47f152338f8a48cc30891b2a467080c77487c5175a0c9407f8719051e0b3a918c1b3035a00aa917c2cd23da09d401543258a7e305c19282229a4b1a24692522d8096013418b4d4f8a2211a46a745f5817e17d27ddc52f07663eea915c4bd0a51350e1d981771a852efe1d982050a5e43243948c47177e32c2914c07f1c69458e25384a508ce458a45cc3c11171489e07f861121a1286629f8ee90f8a2862912c3110b6a0c52911c6410d0d488630886930bf21892894c54b2251486e1d98177062e013410b517f874645fa671c2df19c5355e6ab921b160545fe8bf83cea43f1844315521d850a0a340398f40a4370b4c56948a182ea228207ec0fd15c1486603b81baa42f152411752159e0641e2906c3bd1ddd481e3258649196d48162a590269dc70ef477152018a963bea8ffc6e50f9d47e636f8ee920c547d60ff81f50a0207128f7c6e1079947767e880131f8147360d09080a31712f4276513d9dd6418a65fc0211e812ee6202910b009e0a925b0c3b104aa2722473c3b104aa44f21e9c64f030a32fa07ec36d07a62d841dd80fd077e2d0c1e18a9511ca239c1c48387076209246118311054a1904062918b13d2448c37586cf0e6a29240b78bb88a3314648e4c0d901852ebe31082cc96c30db45d783b107a60e1c124831107123c3c02582a7184619047f480fd22a223944738b61149205bc06c802b00f247225d7c3b107a60e1c124831107123c3c02582a7184619047f480fd22a2239447383c504e22d84524816f175d462e12483b102e6462c52486e707521f0c34a85f9054d472603e9080a3573f84840518b82be05cc5ed8a48a2d7104c2524fe986da3fa289bc4bb0cba180e3248d748bef46642fb859487a70f4c07e913711ca239c3014add8a7e2b748d94603852a0ec412482a70bf2026c30151398a0213a289bc369226d42b61d490aca26f3c741e950cb85be0ce21e9c36d07a5) (ReplayFast.packedGroup 6 0x1b0425a905108d61b422bfc021094a0db42bf877d08c2321c3cd828a9a9f346c49f477d86da00841d9857f1a9e3614314457fa0e20ecc10e8cb10096081425283e922d6116c20884150efa15fc6238d65263915fe20282670afe1a0c18982df0cd1353e838821d094a353c9268c870839342e2418d0a927f24fc4bb4d1b9c0639946d7813f1c110b1e1b68c9f058d095e32582568bef346c1ff425784ae16e22c1c595053217da24ac3a11ee50e462be841c86030c0414542c78a9600841638623094e409c23383910cfa12521c8c021058e160c311854b094e119c81384a506da183c32585b10d060e447b582268b07188c2a584a708ce409c2c192f508b6125633b860f0b6212522c1c6230a96129c23390270cfa183c2d7845a858f0db42a58021051a093c2c182c70cee3bbc840838706fa0c540f38f789a97254c29b92f10f9d23264648556997f0e8c49ec5371ee50b1e1b68d650516335c180854b004218a483682c709460fac9038d4b0d050c0622c920f0c5241b490386191f620c0479b458386da335c145854b0042153449e86770b0639ac2849137172218a4836861d0c3232fa735c93d06da0a341278cd70516152c01086291cd6118471a844b260539ae30e854b0042101422a841504f23bba6c4c5371aeb3da45dd493d86da335c1468d65127a43f46ba8461260535d61b6828d1aca335c49e83b30516152c01086290c420b1c6a784a29a973f2c11449538a6e1a6249ec54b040e116c22c920f0c52442c2498619240e14bc31c86828b0730bc1c38eee8a2b11a425144959dde0e461c3837d06250cc60b981fe858f3cdc5c8879a8587008c00b80f680433e0c01042c184721252010c36d0582186430e84970c42188c1c88021127a14548648c47025201e41454021893e03fc2a68fad1a5a0b0c298930d09de0a2c66b82c7224e362401083018cbe1a0a161cfad058608141d98d4b042e143c289828b051a335c8938301061e008419892910d050e461b682c1093a125c311811d02460e442c1893d92a624f41464953893a188c22c845507ee19c433b83e7246a41942878d751aca32da2c1c5831f764c0c22c83e70cee4c121c8c123023a0db4160849f0c3a1884311854d264e14c407c8d2d1ea63594145828d049e449c1c891e91df648c428487d312a639aa7a9c49d08b2115491c86710cee3d4a993c36d05820b0c1d98d4b0a261fd4893828aa3d7131c8044583876614bc7dd930323d6100c2c1931ca64b146c29284a0a61708ec9855323851601e498d495389e6254a763c08503bd338e21f8ec68feb081c67142c19f060b023f8c7f5095a1fc298ecf8d04354bde1d08212892b08f4153448f9ed61a0a160c2c106de125407f848f0c524bdc864932309de19dc91a931ca64743241b781ff03fa05d48be8fe3211e3dac990c683061e0a3297bc46106de152c09384a11df648b679b828a891f0b041b7849501fe18a424792f709de19dc916931d9a5a4c3297bc59106de07f40ff828b051a0944187860f0d06163c97b8fca891f16446c2836f0a96048c24781ff0a0219dc20e83171daa16c4307493da1fa4c0c6a9848a923b43f424542c1892a2474230893d06da18a42fc86070c02026c6b2828b051a01e4160824f21fa4c2c7e484a1211e146c7e88fe3058a0ecc8ad8cb0a6170fa42ed879b226e165249fc4f7124124f648e84610a9612841b68d6505160a342ed824f2615247624a836d261e03fc6b2828b051a18a412782510bf236147e7860f1a5a4c7449f8e991cea3704740843f123a24f40ed8c0e927f03fc49f84ef12822eb461986eb0c9e1ef4341931f8c821a3249fc93f095a303c49e531d8a964c2c76a522da45a3f3a971c3b31f1a18dc971531b851618a498ccd851e814c5e2fc809aa1bf12f486f5315929e12b44a65313941e0b4c504493f981e24fa988c5db23f5123e2a5848f25f94c3e7a783fd1eda16cc18b52f99bc618a2975c537112942de97c83fe892b12547c1c24906da0a327a9cf531fc641948858405062e0a242be817b1ef201e47a082e1216e009a7a9c24f00a60c5a6f6c9e509e62d8a368c0f91bd9125607f862906da1a846b2828b051a125422a845907ce442c27786710cee118424184a11a5a145c2a586d11aea47ec1378c0f25d512561b6828d04a2093c14580791aca1a8431485f9013603fc1f484950936104c7a984ef0cee3e0c7f18d2d26164c3629b85550ece3ba45d68934a617126c1f48079024e3f841c881ad1e6d3e0e27780ff260a02e408e811f0da2303c97d4f5387d2116c7a9910b0c0247ec31c8f82a5d74bac49d53098a6e0e8c7b84d1b80aa346a49bc537126d4be61d98177009e085a696d2f91a594c1e33c8318a60b0ecc31b8315062608e47c653038a5e121a82bcfcb09c537a6169887c9acb08e482b46d19bd2359422586d09cdb17e43144e6b81f239a46e18e971d424be4733c445129935967358de91cce39b46b28e62a603495407d45918b06164286fc2e121bd36162be8d849f8b0aa41538fc5071e4952732ce03026604dc6e046d19cce39b46dc86d11cc9005600a801302514bfe2588b54838b07fc0fe816d0389435686a8ec4a5db03ec0a85251a5da116c22c8f3722160d4c1464ecd9d9a3b4c2198ddca02340442504deb9d4217047464de38b5e0ff2685c5af1a15))))) (q (q (q (ReplayFast.packedGroup 6 0xa0419d90a917ea3bdc34583970d1208e407182c90efe2fc482482b71822174c847859517f616c47958c0d08e6300a5f8c3e90d161a2411c8bf1057233e42e9908f0b2a33842d88f2b19ea11cc674477f84ca2bcc5f880ad19d204dc4ab40e384fa42a477b80e304ca31fa071c27d18fe09f414090a917ea0adc1c9838d067646fc29080e3089a3fdc24e82331b2e35541578c3e81c709f414082b107260e3419d91bf07d2011c345868904721a0c2da859507d210643bf80a921f2038a5facef7071a0e4c66e8d010b8640a462985e70f063cd485a833b1a460c84047901500ca34245fa90df237f113c26d81eb0efd437e68890df1a0a45ae2db84eaa1bf000402382af2006309c68f830f2177078c7ea50b58bce1e0c79a8f8b0d1614941cc851b0a2608e47dc8d0907d2175c31c908f0b6216d46828d0d1a320fc468f50a98f02179c650508f8d161a2411c83e70b6e16521f8c5a108e60fc2828c2b5093a302a821d00b212a369a80dc5c10b8633926acc59d0b363562079c065056a03ca808c3af042d3ed62ea82869f07131c2e5865a9ed30be42d340f38b8603ca7a9cbbb1dcb3dbc1e64ed58a563fca735c3ad07b1399e054814e9ccb14e47b94e1981ce122a6cac02f2085173e2e78fb49b0b14ec8df8f589ad30ef46ca4d4f8316475a17fc3b1071e0bfa67bc7690d9e1ef439a8ba1018a498a675cbdb2036088a62fc5370746155c3b387690ee61f143de87270d321a441e6864f0c820d1434143cb868e0f2a623c3a5042122861af8cf6905b00cc62f4805840a311a2fac35f0be91bf61b588a0872b0eb485442e985d24a4a1c1c395013617e41c182aa84d301b41344603a47a20b2300c53f23a9164603b90ba8a67028c8fe433387663e3431b8318861b2d5c27b89e486070e846a740bb86da02ea09dc117029d02ee64f80bb1aca0a2c66b828d049e33ac893849f093a008408781130c2204ec22c830307da3624482866509c50c0e16f8619240e198c65b92930055083e26d877c82db151c80840bb8042053c0878113023205440b683e9041e0c0c1d980df01ce4c1431b864b1f8e18a422d80bb1b0a1644732860f083a00ac34584bd02ba0a2c98d833325e50c0e010814f021e05440b6820f0c521bf407d86010c0e120c22d930b051505b60108151018a129408781130232045c07f93250d42083c0b684590c5217e405d809b1cce118407384a10a2e14cc2a3828d051617e411d83030d0617647e6860305be24146b4430384760c0c187830d07360f1419982731c32180c4028905181d399e7e485911cce32c47c685810b1e183a733c6fd01f539962c88f8d2601382e1f4823b2621374e6e984371bc136be1898589a1f60c42107c02119d6044c08786291aca0a2c146824f041e0fa42ed8637005619dc3389293260a47ec976420f8a9a00840b6862919ae054468584550a12151c76a84a108c2183a0b6c36f041e05b4310828b1c160a32150d1ff1db1083e0b686190c4600842778ceb01fe045c087836b0516327c66b828d224e093c16f86770ce2141c61784030a6e054406280fb233e143c31f8fb10aaa083c3b3876906fa0e7477486cf0e2e084c0c28ed7105505b61b7802102da11848608d652542466c31486011b5e03fc08b81190226043c15085891c170dbc0ff81fd061e3f2c34145898c5217e404d919b049e11841b786a109de19dc28385010f3643f429b8fc9264a12848478f010a2e03142c482df25be180c6b4c5550ed21ef4107839d0d25083e2aa87690d9e0c540af91d9041e20aa2c4c537078a3d042c48d69073a1d5a701cbcf15051d5e3ab85549b5f129464392831b5d33ae0a7802082db0dbc64f816c920b24144794467874633aa0b6c36f004235949508cd7233618a4307824f1b0a163c233816d010235d46d78119021e00ac49a92510f3536be0a58c871a16116c3cd4d758a0e140420e416d8c52335c307858f1aca129476a81190226043c28b9323005618dc0b6819d02b9241627889049a9f47bc109493582da437a410c44b0a1104ee29b861109de35d2010c0210c2204ec3fcc4ef1b110b1e0828c0e804304ec01082c70d42346c314867d09de17e464f89350a7215543b487bd2572252a3c2cbdf0e6a0e3c772441585722eb2180c79b094904ee1b68c9f02750a2628d8525094d07162a384e4827704ec311861106020db40ff817503fa008468d81c50ff20a247ab841508c2121c66b8402882b4c543c6428987d23dac9038682838b0c041b681ff058e04ec30c862108b2483c22d8411082a49440e283f726423594331413b804212941f4830106da07fc0b981fd058e1e147b586830c92192c18782890a8e409c8b180f902761fe2144c79b05111e160fe84a500fe0fa485981ff02ea45ac22d8411038a18a42d784051aca180e8fd8bcd0c05112628b84488efb01fc20e46d18bb616522bfc5390dbe1b3c7748769044a04dc2ab430186da00842bf86230c42346c180893f1b863a5c7338ea08603116c92883f71aca0c022bfc0210afe1df46a78dc31d2e3a8422286d08efb15fc01084a5058e1a8420f84110da237b43be90270a660e8c3148d1b0bf2250449886930f761f048308ee90f8a1b9411182250d321cd410884cb00c602cc410477d81f204ec85a46d1a4a6370c7058e971d42179c3c287870e96) (ReplayFast.packedGroup 6 0x1d343618787011a402c60a4bf79a0a348c68f8bf7184d303625a808d08e607546164bf78c5e3da23b8c3e902aa00ac3b8848f88b6123a3b8c51b071a136c0f38fdb023a3bba396c33b19291b4601a90a68ad30cec13182390ad21aa62db8639192915a62b483f3060e098c13d86a90b62094c1288d351aa234646d39043027e1e0c3c38f350d8200fc5db808d187a303463546a98ad20fcc183833b04c61a2c11c86391aee34fc84a803524121e0c5e28f351f0a11ac6088d6e8c731a2c34483e90da115a619d82630d161a2411c8d6b1b3e0fa42ed863887e70c1c19d826304f61a2c34482390b76423c1f985691ad6367c1f486398b6216522b4c26304f60cec18385bb211e08e41f985690d161a242df85bd0c7204fc35485b10b2a0fa46b986231af51aa669a8eab1b4e179c3c187871e6a1b046098bb71b260fbc635463986761a2c29283990a36144c11c8d091a4634641f485b10c710fce1f985699a4e35346828d3f0b7e04fc6ae85e70f0e1b045db8c5909c20c821f9c569006a11cc1f9872d1e6a1d2c3c185e71a2a173e09f84b4867701b419d8b8087df1374190433b97ee3282190c6890bb20cdc334426398fe098c183c06d1701098e65085cf04c610cc02f8f9284c7173c77b87811942098c354830707de1dc46bf833b088a3d82183c30706411dc622387708d53173c77b87810e021b0465085c304c619ec61285e100be16642cd86a91a3e35dc6d384451b2a112c7838bdc984b098c33d85cf1dee1e0465083218b860c82608c2a30c1d173e02f8ca10b9e11142198bff9a1a41248028d8b1ac6127460146a98b3636322e7c263060e32842e786a917fe017c65085cf19061e0480290491aaa2fec24e909f1a7d2ffe65085cf0d521e0c79a8d59203d1aa66ac911c860f1a2418385b50c99173e641805f1942170c13190050d52362c09f85cf060e0c146d48c3f0b3600c436bc5e3207e2e0a2e7c05f200a412460885b707ce170c829868b0a4a0e6428d851304721b5c6d586391ae6425c6ca808d17b214746d28c6d0f023e2c2e7818f18de01dc5ff46d780be40148248c11211e193c36b85dd18de01ec5ff8bd9212e36525ffc05f0a3a02e46d28f5518da05543c38c3f0d8200c404446a99942179c650805f0d52423c2e885d320922ffc6bc8d630dae04fc62e909700ee017c6ca8089178a00c405c912b186130662e98d6a982b075461d4c0d838e3f525fbc4330bce10cc03086a897eb11146a24be58b8642523bfc47907e5175e21c8d828677359c6a48d970ba6423a18fc41f21f9099621f910084c70a2c036c27d050201b46508263063e099419d85d7211e1d863b08d49086e35fa19dc2650676359c2208d62867710bc2158d7e867334c42178d2a84cb107c83390fd203609942128c5919c2349c8148ef70f0219b4190cd590bc1099680d8264863f098c650806d083e0a0413e831f203643f419082659a56339462e8d3f04ca40a2190c425191d0c7e13e828104c601b420f851b0a4201d418f84e720020e5c1c682cb0a3614842738393067232746418c89195a312463f8ca70642132c15b8af6863f098c650806d050209f464c8c89195a312463f84370b7e40a46478ef71f2a1e0482c8ca884cb3bdc2ce8ffc84c701b420f828104fa0e341c9807104c63dac19d826509b646fc800828884cb0c7c036841f04c63dac1f48ca1050209f4345868904721a0c2da85950b76174c13287618876323a132cced1a2234c46cd8d971a920c8415b859d0f12099218fd16b04c701b4650841f21fa038e071842b086e34fa071cd63084a3512047c08f084a10bc6a4408f9ace10ec69f406d80da038c0478d6a81c701b4854827d213e33c2047c06d21523bdc1408d3304fa33c468a80e318d21a2418f8c0b056a019460d8263011e16ec18e8c251b450c7e13e828100da34541f490a91dee34cc678868b0a4a0e6428d8513047212746d085c9056e099418f83210c72368a18fc5b10c51038e0348761063e40146b5826320a23682036d0a91f163bdc140827d071a0e4c5fa85e70f063cd40718339181a170c824877f00da01a4875900517ee34dc698904b093a34aa036c6890a36148462a8be5182a31d460c8c5d09ca01b433490050ba231ba60cc68b0a4a0e6428d851304720fa42eb8639211e16c42da8c5918d631cc1f88c60982b3194190900d18311dfe82485c30efe31545f28c1518ea0c8480a8c1984ca317415b849d18dd30568338fb918b91dfe2e190eb0dae34ec8338fb91a55038e13e85e70f063cd407185bb0b861dfc80d40e384fa0a048548bf51dee1a240718c0d2092414c18e8c151832175c612c4e10cd130667c58ef7200a414c18e8689183219a42e88fb91ae53066260840f192930568548ef7200a0a0460a8bf71a6e127484f8d2a982b42a477b90051f16023c60c8dab093a3ee46bc4c0d84fa31fa3bfc27d07d2011c34586890472423c2ca8ce10b6a094467e803f21763092071c27d050242a45fa85e70f063cd477b868b0a4a1a241cc851b0a2608e400080e30efe0fa42eb906709c23dac31c908f0cd216d418e8c0d19c2400c67e4c0da092099415b8c0d17f6400c60a4c0da596329a3bfc27d0efd038e13e80e30efd2fc627e84e28eff32540368c7e81c709f414080e318fe32241908cac81c70fa41c9838d04fa)) (q (ReplayFast.packedGroup 6 0x7a434243e98a6e342411243e78fe20f9c60d88f287cf221c46f83e907ce1f4c1d18bbb0ed21dcc3de872722661a4c1e686410bf20d343f388190fbd0f9e1f38807261237a41d18bbb126e1dcc327872718ba0f344408345069a09ac1df8f5d10fd0f9e98482d317761da43b987bd0e4e0f9c40583a322661a4c1e686410bf20d3440c88a687cf0f9c94a87690ee61ef439388bb10220e8c8998693079a19042fc83471032203245dc7730e4e1da43de8c5d074644cc34983cd0c8217e41a68819117531565dd8f6f1f213036852876890370a54167458f873e163a36dcee90f8a3b5c62a86988b1f0d341e6458187861b6a244cc0f1fe20ae46c443ed8a920fb21f4cc2507d10fae041828c87d31fc4606848910ce0f9c1f483eb1a0a128407f85471036303a244c3e707d23f242c0848919c916061f3858f0b023394602860f0c5133961f483e7094a03fc6728c1b181d24162aa84ef120934561f383e907d6234267bc0ff19ed34461d68f1a98270ee46094d0f87763c92686c3ad236d342607f8d0587ce0fa42524cf79cb634a2629c0e5054930ee29b8c3a984f0f9c1f483eb0a961282479c4ef11e5304e1a88716971f1a8434248ed82320b32443c3e70d4218aa2f9c3af0be521f6350862490af0e5c67b47f98d3e158a1f3c3e70fe3029c486472b8d421caa3ebc11517210f9e1f387d686b70d6c78e43e78fe230341f3861110ae21f447687f9182521f642b85370c220fa42568867236636243e784ef0dde089411180ff030a218c629881a90af184442b47f187ce184442b87f090830ebc1de8fc28fe31fc425884b311d920be0bf821e9057343c5bd43d587560f521f3c3e70faf18443c644798b3a010487843e787d60f9c417848726061f5c23c861107d230347ab882b01fe32021f6c11507d91f5e30887d7096611e442b88408faf11e43eb485798363622417c887184e182c4178489171e1f3c37788570fbe418c310887c9a034b5c8d948878bf2182c613882f0c464ab468088870d2534063dd87c5171d221e1d1888699fb03140a64cf780da0a9a672c479105533760368397070a0a9a61ac3af236d23d61b091c4903723d440d4c25984a0fa41f38e81186a3a2a47ac4f311e932761d08e648aa740f42a947478e8e1db264bc67708a5324e1e081a30e2d3236072814c98eb2f8c348448987d60f9c29780e70911115e283845698df3c7c8d943d586a20f52636c52f237931a605481f498cb39fc6de84331d0931862138dc48dc31b841084c5d8746358262cc3bd235131560c2864f09d1314e22b88f3982623ca482c5551a42241261dc4b10aad30b61de9114982b0eec7cd4c118b8217825fac50d0435156e2de87b087db0f0c77740a7814e11e48ca852d1fda2102053c3e907ce30442ad83ed014e324c2108c148ab70fa464a842519410fb65fa83eb07da304c2ad855d0a51304e1f486d097eb30441f48e9517ea108c60a8ea49823304c1f483e7191e3a2473f8c8d08523044741447988f20f9c6138e8088f311e46138c2d186b109474c4c2d87d23a2c613c479184b0fa41f38c251cfe10ac7424c25884210dc7474bf587d20f9c74484211d2923ee11a823706f511e623c890d17ea23ec60acc971932304474f48fb9a4223ca23ccbf50f4211e447d83e719ed11e660a8c250ed21b3c3de873508f22e82612cbf511e6156460dc4ef1a41115e1f483e7015e115a60acbf518270f9c7404bf591e634845fa8503121930462ae855b1e1130361f483eb0a9630425facd2109de2fd45e38c0c9823045c2514bf59a4213bc5fa8c0d8ed22eea5fac3e717e92fde1d583d897eb1b3c3de8735174203142fc848b11f52f1e1d486cf0f7a41fc39a4b8f8c221eb629b869a8f4314dc2ab479f88ea11cc3bf47918c82057c7ee47898bf203143bfd0bf17411dc67ef84371e511d3e60d856f0bfd1d3602d8135088a0222396c06100662f1a395c3af228115862a2856082c311d40b0403b8b4600ea368c6d11d423a5c2158e8c8daf16947c446d18da23a642178e8a8da311042148e8e8d87167c62846b1a09631522ebc3a91e222e822dacd0b0c51169e2e1813f0dad15c6292851b1f2d0fc61f88f350f06402a1c5c2b70715123e8018f271ef900fe2ce803f0b4e3cd42b890ae87e7019c827403b80761dfa19dcf9d172e10cc6b140d18a361494255400b8f421e8c3ba86c700160342183c65b0bd61e7c3d642638f2218bc35842538f124122036c06d04c6094c39685db211e0c1c19d85d717350cee21f8437172d0c1e5c78bf51a99094e396833b07e60c1c13182390c7216c412682530b6a123a354c05d039e09922dac12b0a4a144c68681390266121c5e48fcf1805123e11c82630c72094c2da8081091e0cec1f9830704f601b43548d831a5e318484b8bb68d53360c6c68771186a179c793803e8ad3425c046448f991e0cee19d826304721aa21f9c3070676098c13d823907e616d431c8d2b1ad6342409f85e70f0e1b045db808d18ba071c0ea8f4918610fce183826304f601b411c83f30ad21cb42ed8639211e165c129848f0d86178c3c187871e6a1b043688d271a0a316409f8bb68d8734546a68c69027e00d4239805d0e55123e31c859701021dc424783ef0d8634cc693907d18511b0e5fb813f0d8612d460684730d82403c6a646c38e9e) (ReplayFast.packedGroup 6 0x352484c806d10223312047c0071942000c657808f1116323c1f88d2b0b82167c2068fe7055e2e2c3c1878118520d0c7c586b087e3167c89783f10b4a10346bb88110ae116962cf8b9310fe3f9a1f8c3f1192915c63c1920b0cd635e21f8d0d9225e167c34485c118ae3f9c17687830f023e2c8258571188219ac32685ad07e115c6624834382aa078c0228342811f023c4454339814e0e641c680b9028a3bc4115408f800e32840018caf011e349c19c8d2700da0e5c29283850a26188c6978d35054e121c2398ad48673220469b408f800601b41468ca1091e08ec31c8597000e323c02090e91942001c247823b0c72023c647879b195e0bb465490d90b5a146c290866b09ce0ce41f880451fa90fc661e8c430b7e219a19cc5210a36139c0f18c1e811f44bc647400799421d8465780031942123c047864100da0e4c1c28313000e331419d83f10d061a7c32789371581001e21784411ac6110404786410f36001c6c586830cca188479b40078c2208ec0038638811f08ec0478d31067234e421d86390b66349a047c23b0ae210bc220843b011e16946c685a30c72358a2d1c5b30b5a3542047c441085e08ec2d180a70d161a240478d771ae616cc7d845a58ae210bc03685bd0b4a023c6bb8cc121f630c43d88f511efd16962b884410476168e31c8d8d0b661d822b8cd990ec2029c0368cc50b3e08ec34586890b6643ec2ca8c370b76433a247c003101511e61a383cc867734c417b8d98848b091464443099aee0bdc695428986963baa122c2f71951038e03680e31972335417c8c2081c73e6417b82fb1851034e0368cd905ea310a001c0031905001e2d78628800732bc07183090092000c2fc8f071eca11ac311828904fe149428d85130a42001c5e88bc9088222ea003c06d0676001c72584791991001e01c80d31b0633c409e82b7048a0b5c00386c50e19034e1a28c7f221a1bdc38786c70de63bdc01c82b7200a0b5400385d701a50cee0368da119a233e42cf910d0b864332144c0e300063c1c657862304a701b463d8ca719421bec5d8400381c60c24247825304fe000a129c0490a360e3496689590161000e65780e306120cec12983f10ae2101c14480030c22167c53091b30f9e1bbc5d680f318fd15c612980e307e2149428d84a10946184407f8c8114c1123e2b8830884a732bc184867d0da20cec13f8253080e000e6c18d9f0b4a33c460582b500ca04dc16b870d0e163d2c36480031f11094e13f825319d2110433e8cec84a70cec2cf840704a6300c220867d180d094e2e18252867701b47258cc9067611e6220889286771484292806d0a36144c664833b210a33342cc827f196603cc5f68407893a18a219dc06d1c9610ac666859918a21e0413f909f19650c260718caf00da0c24203833b1c9633246668b85198204fc0308b9d005a1cda19dc4790676179c3c187811e963e2c3af80010066413c5c944799b06367c5cd8d6b027e1694216872c880f188c992430981c632bc0368309080e392c5cb859f00661d7c7a587830bc216fc4744407861211e41f88b81088a04fc4a68fab0c510c26184847900da33246c18d9f1736169409f80331f121bcc37b8ef70f1e1c3c16b82b1221e11ac8128da1093a174c605874f19e2020433c430988f20fc42928513091a101c6c18d9f17362f4423b813f129e0c24314440788f20fc4203848f0b462de2247c445027e123a2d1c13d091e111422088a6891f18a4184894c880f101c0368e4b172e2f2409c910d171a1bcc1588ef7091e33a404085db0cf1123e02f8bfe88f30fc4036868b0d1216bc3078e0b050d0fc60368397070a0a94783885681c732841f88caf00da1a2c4438e4b1a8a01043118d8b0b7a038c2d1847908d6183c2d68d8d091e237a071c06d1c9635140208397070a0a943af86f71e961c3c3c1904701c61d8421f8b97008601d40f9827f016233a409582b705ad23a63398d8e91bf19f46bf457180ea15c245dc67d1749229e33e8b98910f0fc46478887111701b463d4887995e10dc3118ca71103411c43fc78310233d2c197467986c23d021f8ccaf00da0fc440886790b7120466a685a3014e35340368cbd1aa216946a285130a4a121c1cb8385054e1a2c3448ad5111611dc31485951f6a2f047d88fff19c203cc5fd45a38cfa1d821f8c5130a4a121c657806d1022168c44085b910fe221c1f88e4b0082480a1f8c88700da10dc43383f119a9224e33e8cc4910f029c0368397070a0a9c34586891b0611cc56a8893084218a460c859490ff029c2898525090e01b41cb8385054e1a2c34485bb0b2a21fc6c18473112521fe11d85bf0b8621fc674847311d1220633c8cae90ff10dc3b086751b1d219e2d18041218920466c38d9f086e19e40538d9f00da1a2c34485b91b4e20442dd85c30b2a08ec67a481180da3334020848f0cfa364a3b7d0070edd20360978b8c901701b41424807808a01c40f180b082b3056478587f186fa086a3f3c3a104261b3c2bf890e8fbf44f467d4733814e0aac15380b91e75082e05383bf052a0b7c3998f0504160e0c92a802b219649b23e3c41920bd115e1c7838106210fa605380df0f8d05e606a8178837b37b45b24057814e06f402b43e786aa4392053c3e70ece029c48685371a2a24121f3c0a7121a3ba41f48c25184e0f9c22b88668fa7))) (q (q (ReplayFast.packedGroup 6 0x8e45c2915d0d912eae38f8ee90f8a2e025d2c23b04720a1a5d1c64106ee1a0a5cfc347173b0e8c788869097370dbc3424b99876222625cbc5f925712e4e1bb921097174ae43e1872711d20f325c2d21507992e065d6924123652cb611d823d07862cb25bec7c50e320acc34d4b798a723472596c1150591298611e823f075a0b0498b839a92b30dcc9084905a2a6229e46d918f003200a4453852d02fe086c1da8898914f241445388c0921b14b42b14905a31e2072479c6cf0f7a498472448df86ee237a474c3452421237e0548d6491774a7c88348a78d86211a449c3610d052236781858e911706ac818417b803200a411f823902f60c421a7c23b047a45c217ac2f51efe07641a74889840a0ee41d78f1480ff01dc03f8f56910f0b3c19082c890ff0b3c91e833a81eb006c00980f490cf151c2088e3490af2e7c111482d85be0d5418a481185a63d3468e480b87421f243e787d10d9e1bbc3938213175a04bc1e74559896615623d8c4b11cc91ea60c684f323ad1d8e08b90808ec3218c25281850c222b723abc4bd035e139a011c023003a180a3a7c4f3174d1cde1d19177079d1cb620881c48df70a5406c811f23611bce1b781f88d930e843708f908d8f17e477046c59dd23b5a361c39f25111af6052809900551ac677e8ff68d1719940d5913884cb167402f911f04c9012e05c804b014d19e6777858586fa0872122c58506ae0b7c2c3857d048919ae14a8b7d1e490196032900480b7016c35e45f18be2174c02c41359d3a384409a8dc68cc7140c33f416997b605a439a46398d3e18aa31bc42d2259029e0538ef08c37029c6b4460f814e4c72301c0a726090cce05383328b07029c2c145e9814e18da2dfc0a725c5169605392fc8b47029c7c64595814e48c22c8c0a72399162605387a88ae3029c9594569814e46aa28dc0a7245d136605392368993029c5df44c7814e458a247c0a7196d103e0538be687e3029c87c43ef814e44a21ccc0a71fc90e4e0538fe08677029c6be429d814e0a7219cc0a71f6d0cde0538602866b029c5e64321814e484a157c0a70bd1094e0539198848b029c665422b814e186a0bcc0a70cc5038e05391f281a7029c8fd40d1814e4622047c0a70b21022e0538fbe80b3029c2ca402b814e00aa005c00b0c8d00fe09f8568800f14dc3ab40038006202c001806d051a022c02c8caf00063284003803f07320e34039808f03d602a4069825304560342047c08b00b232bc0018ca1000e00fc04780d300da325463d8ca7193231242cf806b18b5034e1c6851b00e6016465780031942001c01f85250732128c06981450455034e053806d072e0e14657868b0c460a9c3448fb10116000c6508007007e144c8328ad501a62ec2047c0a7007e01b434583970a4a1a241c2851b0a260fbc0478fb10b2e188c15384a301c6419456a888d1112034c5da8bc517aa2f245f086c30b8217ec3c1872f0ca24022069c06d01a6392c6b18d87221a17047a8900a81a701b41c2839308ea11dc2d18d35199a0c4c6d382f71571023e039803f0476023c06985e70f06222c7a580e3070a144c37d8bbd1efe2eac022821d1ef1038e02190ee81a701b46b98cd11a6e167c7f387831e9644347bf8bd9187e010c19c408f994e179c64a87811f160cd45f4408b995e000c6508007007e32542158c9880b3188465780031942001c992803f871a0e4c2ed879b041e136419e8f370c4219dc1c9879b09b20e342ed820f067a3cdc040823b0c7201642d7806d072e0e3414682cf023240d40718c1f193232a46478437007d01660368397071a16e46ba828d059e012408c80b0800f023c247823b0006016431c85b30d06000c047848f0476016431c85b300da0e4c1c283130b5e1e6c00382af047618e42d9824511150166053833b011e001c247823b1942000c036868b0a4a1a2428d85130a42034c84285c102f20c8417683f10bb216543b1859701c63f9c02987811f16412c045840f189a2e1402c80671f960cdc0aa81e317da35f479f43f18d1218ec3414321891e0cec06985210a4a01b428d8513210a05e4001808f000e0e141c983210c9e138c59685890d050c86053848f0676034c290852500da146c289908502f23284003823b0d161a2466c85d90b2a0c262cb900882f301b426084c7099233641908c4c81a7029c0018ca1091e023c003823b00da1a2c34483850a360e4c290859f02f216cc87d8595062216ec2ec85e509c61e0c7a580d3165a091c139803d162e196462140d3814e32842cf8003091e001c344868b0476023c0bc85b30b2a43ec2ec833b01a647ac69582f51861034e0698d3a82f3029c001848f011e08ec345868902f216bc2ca85d90d0505e60018ca10b3e123c19d800702f234d46b78da70b823f9c17b87830f023d2c7c58683048e412c0008c6b081e1304190417980da0e4c1c28003062632842cf848f0676023c00383f10612038c2e08fe700a61e0c3c087871e963e2c360907b20963224053823b05ee20b45ee8c73174601f40aa81e3005605e405843f180da0e4c1c280030626001c42b8ab88677023c0038ca1000601b46628d310b3e0fc46b38fe70f063d2c7bf8c3721f60cec12143f180da3314001808f000e123c11d8385072618e43cd85af0b660c4c19d8683055f199479b8c7d1571023e0038ca1011e) (ReplayFast.packedGroup 6 0x16a42ea8e928b533aac753849d0dfd0bd62cf85af1d3a31442758e9280733a9c2e48e4f0b3e00e417a8dc7089a3a4c74e83ef200e314217ac039083e17247278ea71c5200f488d805a810f411475740398b92393c0348e5d1d4e38a401e870105620ae475780391d561b5c7a5878305ea371c099808685eb38a401e8ea704fe32ec73e831d0baa3a4c17a906f1c6e3acc0e585a88bab167c60842f59cfa3a9c7148c0105ea3a8a043cea70b92393c714803d0dae1be436080691cba016c0438b87088e38dc7498c011d4500e62e48e4f00d239747538e29007a1c0415c8eaf0baa0ac42cf85af1e0e37bc09780b3221a00e437c846b0d82100400980491e82371c1468087065a38da380c80d1bde3c1c75586d70dee1c3c16b81371d391bfe2ad8eae8b933a9c71485c90062371c13e86fe8b9317246e3827d0b92371c75386ff9cba4124380873b22d63a4c1f78e9c8b9316dc02a8ea71c5204cc2d581d51cfa09ec72e90490e021b045c1841f080516ae87e841f007e3a72120c78f0f4507a673780698fd63a4c2d58dc71d4e0ad4708849d1d5e0adc034812b028a2e346f7406983d23a1c2d58dc70fd63a4c15a8e11093a3abc74e8ea70092113403a824104be1cc403484411d450ad67538e9d056a412409b8fa283d33a7437f8e110fd63a4c41385c903d210dc7534827893a3aba37fce9d189e3a9a2d5cea70dfe3a1c2d58033087e1f8e2d38e9c8dff017c3f58e931d4e170c37f900520923abc24e8e108dff00cc37f8ef71e961f8c88686d7083e37bc7838eaa8fff04fc80e47eb9d4e2e54753842b1d391f8e2cf87810bc512468508c5083d3431c753406980ea090412f844d1d4e02c42cf8779050a07a40348e3683af16f411d813f088a223c7ec85e31d2601743c38e370d82012c0468e29038e075c24884db1d45019613e82a31cde39747ff80651c211d5e71483430f051c8e32f82e70679161611482270a1a16120e0c01700260702335c1530646072c0cc4383841203441c1466389e63622307c87b1855180629b928e8bef0e847b84583826e3d62262c4c50e0d07361d0871f0e423ba43678ed7039a084228dc7bd22650e5e1df8396872b0d5c1ca44ff8d3e198a26cc3ab18b1131e02f8d9489070d8c44543f38a921d5a011c01700450fbe21583f282f70e240bd439d8c0a33ca1cbd23d0a350e561df84d8869f151c26343399bc617da193c3b30c1d0b062478582853b0e7c391423f86ae0ce20c0c23f07dd05ee1cb829c820f0b9c31f409b8a8e4922014c29519cd00967728554803f03a487a4019913200a400c83ad058217e411e8239054a026c07280f122a200944448513003e22943f188b1074e1a4c3e0871d229a30ec45b401f804a0ee400f40258bf208ec01288a511520e9c34987bb1dd21f143508e5f255a2164193924a804b08ec00f83bd004a041c3118cf71201041e72f82b51c25026e04d83ad06e20da40bd409b847a08e41d682a5018a0b042fc877f10660e9c34987bb1dd20eb41b886a1120a1ffc8a58395109e20dc5d488268033226411e823900320b0477083b50302236a00cc0190bf20e8c5c540198bf200a444c8107018a2e4c3bf84ff107623540728018803f17e404d8f15047631fc65782b70c462ef200cc019003e1fac4568ba5016208ec7f688e50962395c15b878c820f17e444c823d04720a941da83b1107622f45d087c10dca30ac40a860b11aa0e7446f87ea805322641a780290906041c11d8019047a08e4462866b05820aa41be83b5018a0b247e0883b0e6a1b7c0938461093e1274300885e918b1fac11d823d047217e430588d5073a0a9492b88c50f763ba43e28b811e7a217a462c23f04721a4c34683a70c82356c45e439d873a0ed43498f23107513fe06280f10efe20ea241c8990476343c4658bc519b900a61a78899047608f411c8029020e343c46583ad182a3374152862309fd041e11c823d17562cb441d885f047608e494f87c90dd62e02014c34f113200a4106810711b507c611e82390e6a30ac0628f0d1179041e158823b003208f411c8d0f11960eb460a8cdd00060a947e0841f08d6120c24e823b047223140838cb303e23382462ccc103e234fa014c899047600a43108d0e80530d3c44c823b003208f400f883b076a0b045d280b120d6188c16682cb252a03fc1e188c510be458461988e10c9e151c014434f913223a45e0834f06fa0b042fc85d6978b188c6574bc1908e2efe1da82c10bf2319a5d5c3b518a529865d583cc8fbb2eb415c91b289ff08ec72f82391ca2051474f8dc91d5200cc2cf85a7088a3a7a01cc0390fba3e22014c01f005210445ad851f09da3fdc27f81ba921333dc69489019c1e0adc70048f3907622f400c80291c362052477c3a10a7232741e781311e5d232e1dd8a6091830e8481046f5874a1bd2358c4110d61229e1d083cf0e421b3c109487b8d9e1da43a7486d8996305a40ec4f1174d060642388a7118200a400c818110da1b0c40e486d847608fc1bb88f324c20d1c37587691196222c43d890110da2e9c2788ed709de37cc47748f387420f341d0823911e61c82453c8a712112ef611e823f194a329c1cd4bb58f3e3a225ccc3a119dd2e161a98cce914f211c5c28345078e229c5cc823f04722ec6189879106212e161e388a706da0f1c45388470742)) (q (ReplayFast.packedGroup 6 0x641c9413980320cea09ac019047d042600c833481e7006412940e3803208aa069c01902f1034600c80e281670064069408f80320342046c019011d016600c80588057006401540898bf21ada043c21704320df403ec50d07b9006600c921112b20d1446d8bbf11310066938884700fa0e8411c8019079e1c8494f889880fb2e4c40a883b047a08e444181f10dce1f0c00c8ba10d8e23ca034c3b30e790196073852f0a96045c33c406181ce265202fc61122e50176258893c80b714e440840418a8a1fe201ecee90f8a492c8bc8c168077074c0e78dc2806b09b496440338242046c015859517ad00c61458047050900be03180b302110006753802f1d0e000421b8e9c800339bc0008dc7005e3a1c01a803b0f0e1b0402d8e110f063cd40198e5d047600c4753859d1d3a115409f8fdf093a02240468def1d5e01740eb8e371cfa012c01e403f97ea0f72019c02f1d0e00046e380351d4e16743f140019d3a00047558e6f007e39740348e4f008e08e475385c3005e3a1c9048033189e37bc7498e11028a02e428e82a300ea3ffc7f18485064d0006753803f1cba170c737802f1d0e16742f180f30f061e047088f35213e3a4c74e90a700021de4413403f9d4e00bc74385e70f063d2c13e832f1c9d00c675385e700823a4c01f802f1d0e00c46e380351d4e16743c386c100be37bc74e874d1c2212747578e6f0b4e075c72e405f9d4e00bc74387831e6a3f7c74e4041805e3a1c0188dc7081a3a9a01fc0311b8e3a9c0178e87008200fc2068e928083425c753403f9d3a39f40178e870062371c01a8ea70b3a1d343548e111c6e127475785bd0bca1dc43c18def1e6a00fc751905518c638a472e823b009500fe0188dc71d4e00bc74384db041e1e6c2c58e5d0096099401ec1d51c5100c6753803d1d2617040188e5d005e3a1c13e827f1c9e39f401f894521a61d5a01fce3700d63a9c0178c4b1d0d00f601e80311cba1e6c7538cab195a09f413f8e4f1cfa00fc6f7805f1d5e124c26b9099005e3a1c0208ea70b3a3d2c7bf82471c520bb40f7821502f9017e753802f11023a1a01fc02f1d0e058474e403d805e3a1c0188e5d04fa393c13f8e7d21b238a475391030f3600f41a19098807b00bc743827d1c9e09fc73e912f1d663a9c020859d09ce12ec01d87831e961b5c1238eab05da4b0a01dc5e71d4d00e617291b8806300c47498e9d00673a9c0178e870b3a1242018ce6f056a38440188e4f00663aac7378ea70b8600bc743859d093a3abc3bc904700021e048788ef708d601946f792091d3900ce0188e4f008e08e475385c3005e3a1c2ce85e30f061e0479a8ef7007637bc1408e6f1cfa41248148e111c6e051402590f31c520fd475140319d4e00cc3c1803080673a9c0178e8700824462018c02f21723a1a017cea7007a393c0178dc700663a742288ea3083e00e474985c1006200fc3c08f8b20960fbc71b8e1103d2397411d804b0f4e37ba01fc03d1c9e167c019841f00723f9c749403d806600bc6e38031007a3acc1338231061e3b6c057817c807b00cc20f80391d2617040178dc708a23a8c01e8e370ede412a01ec02f1b8e00f413e8e5c807b00bc6e38033006205540f18f471d66166c038841f007209a47494039805e371c22680331d4d00be753803d1cba00e47498033083e020c74e803f1c9e00bc13d807900fa39f470881351c6e0fbc7cf8bb6807f00f472e80391d262ff4737403d806600fc235803d0d7e1d2c20f8e9d0b9e39ba01fc03d0d821e1c019841f0062099c5f28eb2807b00f40f48e4e807b00f4019841f006216dc1828e6f098e37bc8858c711d3a071c896403d9cde39f4041803d1bde0a2c019841f00723a4c03091251c9e00bc03e8e37039e16aa01ec03f007a00e60408038807f020c145403d9d2639f41f5802f00fa00fa017ce6f00723a4c2e0823b0066107c13d8e7d007a37bc01781391f4100f6749803d007f38dc0e785c10066107c6858e9d1d562e2431b403d8062014c0aa802b007a3a8c0f3805f221500f6041803309de116201cce6f00663a7401c844b1d46176c20f803f047600c402981db03a239f471b815518120cb401582791e820cec8f6403980663a742258ea30bb6107c01880391cfa39bc01f81d11c6e3024196849904f2449c777403980663a742258ea3083e076c01f8e6e806700c487d8eb30066166c0298f6d21fa45f42358e4f1d560bdc12186f71e961e3c3c185ff0ade1782019c0391cfa00c487d8eb30b36014c01e81e91cba09fc6e380331eda45f42358eab0dae1bdc7a5878f0f0617fc2b785e280bf20147bc403d807a07a472e403d84fe16a46e34039a1fa393a018ce6f00723a4c7538e9d08563a9c01880871f2a3acc2cd80391d2617042f18781006200f4727803900be3a4a043c03100723a4c01e8e4f1d4e3a8c21785e70f02017e13e909f1cb900e6018803d22d6393a018c03d1c9e00e47088e291b8e00c404381c91d260c7c6e38e5d00be3a9c74e813f01121aec77b838b104d07266e380871cba3a9c714803108661ffc74e40879d4e021c3608787222e3a72043cea7007a393c7148e9d088a04fc04681d504f639f201ec0391c223a9c714803d05ea2fac6e38ea7010e072474940879b8e3a9c2d4849d010d16a62228e9c839310cc0e442f59d4e1d7c7a5878305ea) (q (ReplayFast.packedGroup 6 0xf4447c43df8962317a1e8c53712060e4c1e884f109de23c443783df06e2317c46e43df89621fec055876312f206840cd826687a313cc40f439387ca0f8c1019143091d0e0e34980890d350dd620980b2830702e40fb8183008600aa193c173126a46bc13381a9012207da17dc2fb0a6e0f941f18375064e23745f9886f04061c6c38387670f921bac2ab869b175a12b430880ff21a223e2193c1c7098214dc007800907ca0f8c1d1832710de080c1ca83790e361c1c3d9871f0f9240e41e6869906460662193c53723d20c9c46688c3068e0f34392871d0aae4b7425987fa86eb0dd4088437987ca0f8c101870707050bee08884ef103e13dc17d88f086eb23c427782fb8a6e0f941f182fb0e0e1f241a7c6990d36193c308839285f70f842088c9084434ad4229819787ee075a053c11d014d044608882210ade240c0cb881f0a6e0f941f190830a02326a132c3b522bd065e481853707be0f941f083e3032e0d3c841855506f21da43de869106ea3cc46458c9b1922112c85b8f4f18ee3db41328c1d05f6216a1bac5550eda1cfc1ef83e11916326c648844b0ff60f44478434f91ba0f941f1853721060de42aa87690f7a1a443b98727126e15dc2b9856d0b2231742e6864684cb15241ef83e1185a0ef480880b907ba09940278e8309b639fa19ecdfd02a90c9e0d2850102e61bca116c4bd035e05bc84542218676214429b83e507c608b419382210b3e20a2110c22109310c9e116883d0676214429b8111109a0f7c1f283e107c6420c2aa82030eda3624414873f0c222fcc40083d1107e0d3c82e8d5f0962210a116c33b10a214dc2d18829022221341f283e3126e420c2ca8345045a20042c8834b106a0fc441c422d8a92069477d8c45064620e20cbc5390b45044608881971052158c1f592011071065e0888197107a0cec42885350ac6080c264832706ea06140ca864f10720ee419e837f234d065e088833b10a214d42d1833b022221440cb87250e3a2eea0cbc11110520cec428856309ae0fac327883903460d8c1e08717106a0e7c0cb87d5079e0b4c47a8830832f20a441c81a3025615a2088c5630b5604442de822d0ade14d40cb85a30fb248041f587e8832f14d40e383df07c6065c46b84b10aa21da44428745076a46ec23d41978a6a003c00483e50ae615b42ba83e10746168c2aa85950ece1da43b987530f7a1c9c97084d30d2633ec19181970da61b5425487970bfe12c430b878c87d714ec1f283e109a108b62de833b20220fac44f80eb01b2170c2f9853b10ea08b446743eb8b7a404406283df07c614d41f587f30ae212b42a287ee87d716241f584b311d6151626b864f06ea141c5c743eb8a6a0f941f183eb0aa621a21f5d0910a1a40441ef8545077a3bbc7298185033602e41f5802b009e35022c4c535202203142c445bd8676242c0b883df07ca0f841f185352106326c64585bf1921154e1018552834f06740d382668223158c08885c902d605c42de4585821616122dec33b121621bc2de88cd0cb2135a2e4c5c9042e0ed444d45c981be0354072885504561d8a2e1c22b0a8916fe22583fe822314f42d1856e8217044408545bda3ce1694085c10b005516ae76d889a8b530ef40bc422d87ca0f8411645a7878604e411345a5822247822d1c3e507c6167e10190828b370ebc8d344d78a6a0f941f084d725c116561d180248ac713042b7853507ca0f8c2b190828b230e7c2c5c34d004916261ef83e3096215c62aa874708f515be19d890a872301d41c884ea8ad320a43ea88390a96045c355456386760f7c1f08c9b1922208464545618d4213622a2c3bd00fa4242268c65909a2135e35a91c0864f0f941f08326899314ec1f544c789f63faa24cc7d5107a4b6441443eb87ca0f841f5422d832a337c11684d288cf119c3e4433b867623e4248c69f1da9123e436839486770cec7f544858e4e33ea193c32722210cee19d869f1fda0f7c437846b0a8a3a7c2b18e8908fe443c75684771be10cee19d8505103d0cee27d84ef0676240a228c35723050cee29e833b045a2dea207c16b046110361f283e30a76450c5e743f5819a49a43bf43f185be22e21f7c411038a149c43184bb097a4b2c0eb83f902a90fae193875509a50fa63528e6a87331514486439584060f941f1850b0de2088a1c9c411205a2d6a1c5c52d0abd0e161698efe870715dc2b987c90dd61c8460b822320560f321a7c41110990d0e208876086770f941f0818d09a50cd6126828c86670b7c1ab922501a61c5a026c29506fe0b941538f13009a00aa165c3bf04d60b2c530838f068a0f4a197cee90f8a1f72196cc3b1e661bd2193c3e307ca1c1a18fc3bf238505661da80e51e25029e2a584610a5e05540ac838d070a0f74053821a82b308140ac8528860b0b4c7b9421d876a087217ac659126d0b06282856080672cac4f681651499006600c8032856b00641c1404b8032012a151c0190d790a0600c85f0848b0064122420b8032082a134c0190e65099e00c83e8814f006405342658032186a129c019064d091e00c833284870064160423f803216fa11ec0190b4908ee00c85a2847300642ca423180321642115c0190b11085600c8570841f00642b441f180320e520f4c0190991079e00c834e83af006424741c98032103a0bcc01907e1058600c839882ab) (ReplayFast.packedGroup 6 0x39ac07c817d1bca059459a44ff824e13fc50b85c98d4a4a2a27fca530b9213fc2e7c6210c7113fe50b8a2712fa281483186ef0f9e1bac3de853f0d4a0eb48a586390c221a7432785cf09fe18b432085ab0bf21a5451945cf940a28fc0c581bf144e25f40828a4f010a12bc6db91671bfd172635283bd1cd6285a2d5c6490c96075a2bcc2950b550bf68d0812796ea27cc2e7857912fa0bf409384b10b9221dc4128ada8b9325f425885c905a62ac476d8b0a8b93091c2dfcedb15bd091e00284b1161623f467d853722fe1cdc38f85a10f8a1a6c34c86150c2640943178ede824f16fc1e18127178620943108185175e47b412f826d04d62b240e0834b173a0a743208abf048e09ec30145bf874625f42df85c9156116fe4be8edb197e0b4c2df45c985a624f217ec5c916c50b3e0af8f8905f9046e14a83b50786081c3478d2516c2038c167887f0242046c2ea8f048bb311a48e445d58a26094a2e7c9f30b9225f42bc8a551e722d8c2e68d47075214dc8bf93091eb2408439b8eff0e3e07642d087c5247e098e812826312a517361698b0e8b9315e493f8ade8b871d9c3b487c50f7a488434d42d185a2176413586688af325f4938857913ee2a9c5b380fd16720d341d1853f05121f7c91f858f16a62c4c308871f1dd22eb407f91d08b470d2c68945798b8649c429b897d0af2168c2e486211372173425890c113e117364dc85570ece1dcc393929925de2f2c4ee45c992fa49c42bc85a30b8614dc56f829512fa172425885cd01fe04dc68d87371eb217e438f8ee90f8a4a345c0837d04fa0a9a2e6cbad18661bac77486ef0f7a1c7c3e791332572163c8d9862f0b42090681282410c8d17261d18289052a155c3b387690ee64a343de8727077e44cc95c858f0c8217e440c8b1c8b071d9c3b98ee90e4e160c5d645c3a4e22d8a2d5cee9251a448c1df8b408b472a4c4d38a670b46281476d8a9f187612c43b9878d0e4e184462e92951515168e1d186c314fe3ebc1248a8b069622ea2bcc97d1546168c2bc85aa8b47279c4e3805b8746016a2bcc5a31db615e458085bf96160e8c61d87690ee61ef439391330d26163c32085f910322bb22bccb790fbe3ba42bc8b5e8b47168c5808a270b7b1f9c47785ad825e04f497445a3820a1f7c2d145ab92fa16262c48aa28b4737b4607459f948e016c513458995621f7c56845798ece30ea2bbcf210ed10e4e16f8bde86a30d441c94575a0c6448c57b45738d420dcc31386810bf24c7a2b8c795215515be079804c80fb37f478091af02e6143c06c822b00fa0e1c0ae82308adb0dbc6b845698762092416f8bb08ac71a8c76a42c18d3e0b022a9c249253d15161de83e88a67001c0448d888a171a6c26bc6112181134e07182ce864b080c77487c5064a1c621c9c3ab05be2f7c1c9440d868a404a1f2c64f07c7190434143d385be0d4c1e94337800a14fc1cf83cf0e3e1f1434d86990b8a45fc39b86430c8a1dda190c3b5049231f414a8b611e1e05cc1b5831706220e1c17082e30b5a44241908336872b0df450c43938dd61f2460b924b0c9e0614609437984ce4b3a088c6df0ece1eec39a907f0aad002e124919a801313bc076400587ca0f8c2b7811123e21f2429b86990c9e080438887c1232e15bc08883e507c6080429b9083000a13bc350867e800b15bc29b811107ca0f8c8f887690402420c27787c90012001440b874f09ee142a002c56f0a6e04441f283e323e21da42ab82010e221f0426986e70e4215e42bb80050ae615b42ba83a1079a3b6497b83cf027a41e483f82f9001500262b7853702220f941f191f10ed2155c26986e70e42071c1ca84d707424bdc1e78009027a10343ec40098ade0f941f1811123e21f244a982010a6e420c1d0839300121b641bc440d881a0f941f1856f022247c439083a1079a21741a3885b2336092442a44d78ade14dc08883e507c647c4100908309de1bac3e4886123660e4c5d6924b182e184447180ff030a193c076440d8ade14dc08883e507c647c410090830e221f0439086eb0f920e844a983cd0c9e0d14206818503563b5c43984f110ca41e43208d6c881b0f941f1856f022247c429b84d30dce3b640af872107420f341a28201210613bc0fc4395872a4b6c1ca83c1034623742b7853702220f941f191f10ed2155c10087110f82134c37387210f920e844a983cd1db24bdc1e7864f068a04f438b87e505f244ca1cac4d70ade14dc08883e507c647c43b485570402420c27784d30dce1c843e485450742254c97b83cf0d36193c09e86110fd210343fe81a51fea0fcc29983948a8b15bc29b811107ca0f8c8f887690aae080484184ef0f92231c3f6840d0966142e471834f11a5135e2b7853702220f941f191f109a61b9c3e4854b0ec6045c34d8611094e11a4115809d12f2031407092f71109134e088856f04020f941f185370a151346330865d00b1132614d82388933152c08b9026891f104423088d0867705ac107411186760444485447b897a00aa1fbc53b247d0fae05185f5012e00aa1cbc621072d0f862a480d1045d0f4644692b8872b0554859411182222122191c41b01b503b68ed8c8681b7036c076802a85f7074c97741998a720e8c2ab83cf026e0892007c5df1c4d0026007800907ca0f8c101871b072a1c7c0cc83230799044608882fb0b56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14043538edb02722de45d680ff15fe0a542ec81e10cca0d8c96a86bd0055078609c8bad02022de45ae84b118761e343b387690f8a1ef460b85c516460e9c348869311b22cfc32286430bf60a4a09ccee90ece1b1a016c13904da00b476d89a5153a3b6c0f0820518761dcc39386ab0d2a30ea355ca7d18ba04d454446958ee61c9c3b487bd257244cc67d85f90c82206453541e18b1e1c9438e83de827309b4548802d805a47a476d83b5027203ac6fe821700a2078479c805c83c33b6c1da8563052a0a9209cc02d02721a5409c8edb03c20176575805d165d1a568f48edb0ac70e7c29b82cf11ee2d2458489ef068e2e7c1e8923f0c8a190c34a42cf873e12c461d893d0ee60b4c393858f138900b601682cf1bfa2c8a167c02d164607862a4822d067a083c35583891ca6022a09cc54907863bbc1ee81af027100b676d86c70ed21ef438987670f8a14dc8f483b5074e1a4434989e5167e2d7446c86450c8617ec1a482db0d32195c2b186b303c200b407582cf042d07860f086c798762d720f0c53723d215243b3876b0f8a1b744f28b3f06921b041868b57010a3b1c0f0818502be0f74107838723711b0627e834e87bf30ec54e426d9db61ae435283df0a021a9c1bb86bd04da1bec01543df8a020f7c53b8a6b14f601761d182d300b90f7e54886c105a60f7c53746c18a6e0e9c7b984b115391afe20d84e8833f067c01546bd833e05ac0fc46b99bfa1ae235dc08b07351ae60b98935235e036401581a90a021bca35ac0d10d5f022c2ec46ab8bb2034219ec22d06791aa628086a723ca069489c83f31fea01ec287802b01720872352c6a7067706941bb833b22091a8e1da908c8d3b14e435c8b7880270074009817e86bf09ac1af929a8ba311a411d45a789b21e0228cc39d00b10c6e139824285fb062c5a542d181d600aa008c31b0021091e1ab90e4806b091c17e897d006a14643df85a70a0a1a7c1bb82d11f4e1a1c32585cd81c618aa168c3771f4e1a1c16886848b5b202c60b426d84da025c950457f86ee4a1a28cc2fd006a0ddc282869f0d0a3e9c31c85d101e617ca01ac2fd06e200d2097c5390afe1cd409e812f0dd100d6123897d0a3200d42e68ad1142e299c2d68ae28bdf0e8c93083cc8b9b091c28c80350b9a25f42f78b750c4214dc34e857f252a1a8c258813d21821cd452946a38afe0e8c9748557025e1d9c3b987350e4e28fc5e583cc8d3b1884502861b21822a7a2f7c2470a3200d42e6897d16ce291c310861b21822d7a2e6c97d16c60b4c5138b1314e616b62d687e6864304f42ab40358a32173401a862115a20e8c53382cb1592418416ad2b90bf241b201acb7512fa0b542e6851905fa1bec310853707460ed40148377006a4a54943802b02d646341908557096241b454f8b4b0bf2418495c432187461d9c3b98727079a0c841a38b4e864329fc5e58b1c85ab17340148519048e0bf44be8b6715262d7c29c84b10aae1d9c14a928d077e2d043e291b3182e17147748bad05620b54190870b164a1e4c1d390ab0bde0c922e6c24712fa169c123897d0b9a14644be8b6716022a4c5bc8ee90ece2d9c549853912fa3b6c97285568c8f168434446278ed21dcc9308b988b4f2ac41698ad08a333ce4313403f87860a541da86a7007e169c09c822b0a323bba01fc19b02d600fa313c24712fa17345b1459f877a1a848d14589874a084a2bdc37703f1091e123918f05f9091e3238b750c4e0e8c12382b10af614dc39b917f079e1c7c3e285a112a61a6c31785c50bd6185c3ca87990aea1d7411a8871064a196a2bdcf39048d145e2d3851702d61b2a123cb750c4e0bf44be857b0b120e8c1e7871f1dd214dc7b982471db62a8c112859f02621f9a2bdc97d15be3d64351857b0e421ef495c91330d4a1a72351c3a31db61a8a353c3b525a115ee0e383a3079e1c9438e871f0f8a1cdc8bf85a1197e2c3c47f8b35096614dc5dd869b0c8613e430a86130eb615ea352c7370bf20e8c1e787212042057c352917f0c820ec43678735018a0dbc2b68fd717be0b84171906503ae055483846a587461a8e123893c8d3b1c9438e871f0f8a1684513884b0a6e30ec34c869b0c5e1a5630a86130d1300bc81241ff8cee07fa0aec0d90a1e08c4115815c8cff1c142bd43f587ea15ea334c6cf0f09191e1b882fc86670ec410382df03460f048f3909d047a0cca31bd0250bd600ba149c32505261722313c2fd06e22d8a30dc7030d9e1da461d45f38d3e18b22f8c53f07461cdc8bf83cf0bfa17ec38f87c50d3246cc2e2862f0bcf185c3cb85c88bcb16842a2c6470f4a15122f1c6891ebd173e12685b885fb049c2e782fc8923196c3ae854485fb0bf424881268bc317fc017c78f0b910016002802e82d300140b44011800a00422eac0050d4d0036002800c8b9300143a0457b800a1d422bac0050e5d158e002857a8a8b00143a144d9800a1dd21fac0050d5d0bf609382fd09b20fd44be44ff852e08e21facb710d3e0fd226cc4d912fa2a8c3ef8b0e89b31a7c1cc8a5487d3190481b42fd89b20bf44f3812707760fa44dc44d985fa279c09384d90b9226e226cc97d138e455c4c989f109fe13644d344ffa3f21c0a26cc54513710bf617e8b63024e158c09384ff0b9e2dc44be8703019a1b7c77484d9154615d48d690631561136635283bd09b2) (ReplayFast.packedGroup 6 0x12ec07980f5a0da0b3a007c6d903c600cc000817d0a8e130407a840b09c638840ad85cb03763e3c18e87390e761d743c38f830ad6003a205c4df0815078e27b81e31349102e0be80330d56388c2588a96859f0c340be82cf00660e8c29b8e2309622c144088a96859f13dc4e882cf13dd09660be8547104a47a43a082150cba198412185c7081609641ee8229070e048c8dc80dd01de4a9212cc4610cba19841218547035e06d427080dd094209641fd90b08e8320941f987410e8e083c3a5c1b501b91d1e30580ef09161d1687e82a88b8f05f42e34743896600ca3a0d1e902fa102c2e3ce25006612cc74b440b80ba0c32033c40b1f723e3c0338e5f0b8e384c8938eb08e7f319439f842518c11cfe747843f1b7d03760aa80dc8c0b1814077849d09160e741fd80588e6701246818e9e8e27082491541f78092014c0fb422f83fa1f6c0fc412d8a6e155c3b387690d9e2fbc54e8a91113a280a035c4c11f1e102c2e5806b045d03d607a807700e204b236cc17d0db116e612c85b88db324fc3858e2481bb1b6406e802a817b02f4251470b926224840b28964825b37ec6d9812d1bc91bd6124921c8d73247c62e896a8d4b03ac10b44dd876a086a241c36d0d050f8e77e84ec867b06e40d8802a845f000426e8e38836f0924770402187c608bc0108edb067a06dc26082e50a021a9433281ab0d16120c380808118721c2a352c94112f625b41d185370ada155c25689768adb1d9c820877285cb14dc49f8bbb126e36243b387690ee617143de87271eb20e8c2b68007226625041978025063a17ac2d0862f068a196c93587ab0fc215d20dbc549067a0f8c1178021076a0e8c17286a50cca2e4477d91f7036e40bc1f9893f0a1e01ec00382570bf21bd41548051043d1a9601083e3067a08bc352856d874614dc49f8bbb004a25b43b987270a4d0b961d18537076a13bc2808bbb126e001c01287730c9e17e41a287270a4e25b45c881b711720cfc03c838f05ca095c155452798ba0d1c48c43f1895a317a1f1c22f00420cf435c893f17761c4c3b4433d804225ca168c35707e108be010833d045e25cc14c84fd07c6250214cc64f0cca254c3e8872707460f344b2834712d908be11784fd0a4e0b440b9856d06de13f432784d112a60a643e487bd126a05cc1da9133257219042fc8fd7055603640cf82a303f5149e11784fd0a4d1ad6208868a8a4f008449d85270c9e0b467a192c505a1149e61980ff06850cf6352822f89fa008435a8973045e250419e864f07c731e429b83a32496215c37583450f7a0f8c899433d8746305c7fc87d10e4e0f340e98920845f08bc27e8527045e00844b9853709fa0ed432786990f921ef495c85f907de03ac0d78217055201440bf422f804225cc19e822f0e6314dc32786990e5f1f24389c7bd0e234ae41f491328e1f190440c46b5804225cc20bc3a30a6508be27e822f01d60ed435a92c5043d08be1f98549076a08bc27491db0e020e2420b8257043e030c11d45278a4e3fda385c25704390b461da8173126a0b42380c50f21c518363088d888c0b183430280588db31b6401546ff80da456a37cc2a5071e4c1c22b46b582ee1ad2075c0d901d51ad60da81af0d691bde0aa84bd2076071237ac50f097a20ba379c4190cc213a2378c4bb09cd1ba603682ac8db3022c84340eb81d6034236bc52117e2000a36ac4bb2522139a369c4b325fd158e28880c280bb158c02e46cb897618fa363c64f126d1ace81d84ec8d2b0ed44e4447988221162224c44903890f9e0d583e683331eec3e087c31dd21c743938198860b0e7c1824307873e11e20cfc1a9033d0b4610f825781b20b4209cc547038a474c2714103a26e00b4330861d0f8d00b6079825704850086010802d0a72130409c84ef181e155449b8d89020a1da43de81031a9e0bee2e29133257218bc18341038a7213bc2aa87730e4e1da43de8d890ece303c08184c1001904e6016813900421acc76d82050d2a0bec3ef83a305122d2409a8b0885f712c461d87670ee63ba43938ed705f63a5a34ac3b509821a543ef8293138612cc14a89eb0d1e10445dc84528d673b6c29c84c10fbe149c35584ef0aaa1dcc39386b31a9e163c575929916351ace29c85550ee61c9c3b487bd0ece303c081800d1b111aae2a381e317de1c7c3b3858f18762cba293c3b50a1e12f410e821b01d605fa0f1c7df03c612c401789ce83c713041494021827200b476d86c70ece3ba43e28b79175a492c60b91b301fe193c30881e3004212cc25884a508222d520f1c6c70ece1f148d98c170b8a3ba492587690f7a13040f18b228043061409c802d040a37f489b86ab09fa149c0c5905f083602c4359808500423722359cafb026a2cea355c4e91d2e1044186452793821f1c347824283c70e9c348869313ca2d7446c85a10c8617ec0c58490827300b40f1813884db1d9c3b4826d0ee5078e76d83b50d721aac3ef8501038e130414984b3005e2ca457484110c423f2422c852703c6086a017c02f026e23dc19b402f975a30cc37586ef0f7a1f3c89992b9236618bc32285eb204a23dc2e2802e852714e43c682930aad1aae0e38695898212c461d878d05274ba43b387690ee6040c136c7bd0e4e00363e28c171dd23b5c89992b925de18bc2d08bcb001904e609c802c83c3106c89c41398d72)) (q (ReplayFast.packedGroup 6 0xc661d8824906a63f1217fc00f00ba01ae89b850109fa019c01685bb0c3a198420c85dd05fe3a247548e950b3a10942ef900700d50bfe33b867d017609f40398d8111ce02c2172c547048603be0eb841920b50176007805d06de03bc0cbc197226e0bfc34241978c961a1a077c00f032e0174077822f8c160dbc11080c121fa3be43b2405d832e003c02e82e5063202ec1178ea4863308843059167103216ac86842e5844247a449f8ea501763fa465d90c0845f24fc29b872f069d065e0cb800f226e0dbc11782e519861a1432582ff8cc2090a172c36f226e4c3c5cd8661005908be0078197004208bc149c20b063908be007819706de4c3c060d1370a8e00b4379861d083206940d480c0832f003c3988197001e44dc010805d045e151c20886b108a6005405e422f927e04b61b68fe9025a4c3c139802c832f003c0cb85370e5e1b02105c411017603d67de80f4832f003c02e91e9127e04b6176836d04923fa49878e4d1e6e3a847418c571d1903be1d8825501de05d437c406787fa16cc19c405d80ba04b4033800f076244dc34780e3218215dc2de83de825b209402ec00f00ce01743058221025a1b9c3e1870f226504b61d892f71db203140af848b21fa1be466382ff06321ccc77c405d825a14dc5dd8c3b0aae13bc584819700b904b62a9876880cf019c010812d041608bc3b3854705260a6631090c085271f1477481e313f5082e105800f0a9244dc3b387c50a6e1a6c4a986110c9e182c813905b024610643028487016202ec312412d825a019c105c7670f8a14dc360412d8042019c007812d041508be24287728417000c3b987270ece3ba41d88a0316f20e8c9778a250ada0d141058a3c825b019c3b98727001e00841688cfb104a017450e8c5f18ba14044c2406780ce0884010812c832f0d3c76e8cfa825b30ec5284067804214dc2ab84b3149901760cb8258801f003c2a3802100ba019c1108e9f07e212cc1f78b5680cf0084007806709ae1404096841108b208bc14c8972845f14043e99138825b003c01082e500cf0084096800f098208bc2808293083e10442298e950d163aa488580670b82394439d878721850a4e007802100ba08bc2808197037614dc1f784b305250c263209132845f003c260822f083e104427e845908a63a54754804906121012117c021001e08ba02ec00f0042017425484e10c2225cc29b869b12624a144b244a9801e0174110882509c218442548b5709661e32254c021045e071c23584c10f1a12a46c444e18c161892117c17d1d3e1d0c715422189fa088202ec021045e0174096422f801e008426b8501034a08bc010800f05cb135c28082e489af05f43858e2a80bb2094007805d0a02069411785010a6e20940cb81bb04b20a4e2ab87670f8a49944a9405da3d20172117c4110e5a491422c84bd014a0552017c4b10d39003e2a38021001e0a4c017822f07e325cc4a0893112ca4a140f186eb1dd21c7c2f7422f8a0208842a3822f0a6e2d5c25985570ece0a0c54842218a8e1044110848e845f08bc25983ef949a16f454c422f8a02317a017c0210526003c280831d05ca00bc096cb5d0c362912017c1970376140401784b3025a1b42017c197037614dc28083a3079e0f34169802f0aae04b43b3868b0db62a141a38a78805f12c454b802f165104b629b85010a8e155c3b387c512a6193c61c822f09be04b218ec5010a8e104422c8453014a02f2149c00f0a0200840d2829307e2106c243864f063a14dc4b9893112ca4a1434c431d801e0a4c28081a507e2106c243864f07de14dc18e8b5709662322243c60b034a140461c870101ba03bc832431d801e0a4c29b8501034a0fc420d860b08c21bcc41283a309ae121c332831c890f06942808ff50e021a0c25d863b090d135e20d8501034a1bcc1a28673247e3fd461c8611097642cc30280dc895312cc5958a4d160e13e4169875922fe18043228737081712a481243f18c16151c71a81c50246047425e928100550c7632e8fcd2546090a149c00f0a0206941f7829305cb25cc4bb83f112f50a4e0078501034a0fbc379853705261b4c2ab87670f1a1f1430886990c9e3fd425d80f30c510a4e0cb8501104a317c12cccfb160906ee1a292ee832f14dc392871d0aae30ec019c4b316d1003e00784ef0066135c6c44033832e003c27e867d0cee0084277817d098200cc14984b303760962149c17d0e16388c17284ad12e106ee26d84c10966388c74d8e751c660be40e58b230526266a019c17d12ee00cc29b8e230aaa12c43698583152d065e007867109fa00840be8547032e182c0dd8e350246047494080d1231600aa0ddc6710a8e136c20c841b07ba08a41c3811d0daa46e4302802a832f00842a691e9104a000c298819703760b3c12cce8b1d32096421283ff1d010b3e25984ad12f509667458e99084a10cc74080491b8106ee0be8977006601743698e22832f081c2a384db09aa1acc114400f8a8e00840078411256a1164229804901ea02f40cb848e817b442c202860920da0aa48ee80bc81eb10442a383ef01a2047428a400f8042151c26086d904b2003c2e3830d037600cc54c80f505073ba43e281e3975a0a0c8d941bb896613dc14989a481eb1b7c76c8a4c801f008436c82590b8e003c10a80f4801f008436c82590a8e0c3400786f309ce) (ReplayFast.packedGroup 6 0x104422c80ad1281154e36083430f9e03fc97344b98e3e3172204c0ad01750fd605e894e87c70f8c97743f187462f1c0e683cd0dd60f8e0e98ed6876f0e84012406f80de319a004c5390f921bac3b48c172366492c5d685550c9e18440c280ff0011061e5ae800f030e12b45ab4187801e061c167c4b116b9061e27e841108b202b44b9410389fa1044081899f08b21d8409c8339028a143c25e877a8207278c258891a81933a346f584091d410146101912303160b6c1a486eb0dda2b741bd8715059d00462a383e2801f014426084b902060044064800f1612352c3c685c50a72155c3b38ee90446061c3b987270b1e3ddc3b487bd040613041d192b9226617ec2fe862f0cb61eac16e8575046a1c6211fd05f230e106c11f41898c820d14611400f8a6e155c3b4877314b21ef4393800f01ca4ae42c785f921fe29aa064c9990a6e1e3497485570ece1da43b98ee90f7a1c9c111803780c60032008c011006e14e42ab87670ed21dcc77486cf0f7a1c9c111858f0ac6286c1db913306ae0b7c80b8a08806f27ec29b86c30aae296453587690ee61c9c1f84011933214e44e18809130a352c2ab92e90ece1da43b98ee90d9e1c9c1118ed925ee3e440a980630cd600dc0648010820712e402884c10a6e2bf445589c114da1e346a585570b8a1d9c3b48ee90d9e1ef47bb822315e206240c380cf143e040c57383a70d261a442fd858282072ab42ab87671dd2088c0c292e901fe0d5c16f909b2292101408140cfa0f218bc39a8ba1019e03242fd85fd07e912e62a984b889c3184427043f187620fc47c8456387423b640e583cc897314dc2b184c10aae1d9c3b48ee90f1a352c30886150ade080c974924b1eee03fc0c38c8708ba1c1c318865b09721eaa2c1c5fd0c8612422b7c051152115ae05e894a8ac727942a9c5370f1a155c30887690a471ef4270ce6d25710af61d187690ee61ef439392b90d22163c62e85f90c82206453a42b78a72155c3b38ee913623ddc56142ad93c63ddc59e412993fe30ac53b4067835e06d41334051a3d204a415e81171722019c15b80510a462aaa028c2bd022e2e4403382b700a20ab497583b6855b0af408b8b9100ce0adc57a8117069633f41814051822e2e442a483b501ca037c05f821709c225743b180d100a21c841c482ad0f7a2e5a291c537112a317215bc117172226fc29b85570ee626ac3938307004226f2033c2bd022e2e441d182b68043045c89b8021094a439c20c8066804344dc30e8021005a0ffc07ac4fd01e90af615e8afe8a2b02f455642bd857a13e605e8ace857b045c5c887631c1206d4019878d057a395a033c06700590ade3c6893d0c220adc15c84a51e6e3852272cc2b156d13862c78c5d15c912861d882ea87e30d1417543b798ba2872194c0d107b90c76047814c81bf1524116831d01be035408580d104510c762a4822d02ee1614068810b017d0b3e15d832882ef0ecc0bb821681eb104407a4129802a487c3c640bf9dde0e242b1867880df022491f40339e6e3d0430e84a4802b005401984fd0822114c03784f90de6442c90e406f8822145489b9219017e439c12881d6806700542a3803300de02ec7c391671dfa0302037c0151e6e106c1b68046802b02f4167801509fa116428a845317f202fc90c806f09f20c7414240bf89fa151c25186b109ca41d200ac003059e151c05e84e100663eb4013801524320f1406084f90a1e148c31e877b076e0e6c05f83f1025100ce270812300660b3c2a380bd094213943149319008d00ce2708123224e00cc33e8046806713848938123008e0d1401944e1859e154c2a384a51dfa18440608f871a3613822a9d081036a151c77782cf09461294272861d04f2011a28ac4fd01eb03d422c44f98ce619f427444e58ce619f48164033806624fc270895b1cd20adc72c403380661392167c41b08223cdc0238411068a19f427282cf006625da272ce97061a0e8c97583cc808f0a1414580470161138649f8d88895719cc33e84e6806712c40194057852a015a13acf3704ea0712175c7bd05d512a61248c9f1c0e0a14039860301b20fba175d16d0cd10b9e17586ba84eb3cdc82b405784ea0b9c02b839a85cf0b9c13b856e890f073c72041339c2e3ad40998dcc889f305c4cc41078976041a143c44f245900e60d88038820f199c083424d849a0a1a242c68707fb114c22c83f980923f1a1f8c07900de0a2a0e1c1c31b6636ec0ec8dc287df09246c08f0e863b3cdc7e684e885cb151c27e84110c5618b495a861d01e502f600786a1017a0f6a152d17d1e8901de7e880770d7d0a4e2878701229e138a117c2ab0b620a92105c275037240c20cbc52516b6000a061c02b04ae030a096c2970bb10306276867109c902f61b9800e80d70ddc951405d888e10ec6e840218c3a075c01683f900cd003e05e800f00d60084007836d032d008618e800f00ba008405d850101820124117850106de0a4c987405d80ba02f6007860b226e0b94325881880bb0084007805d09fa151c05d84110416114c02480bc80bb0174007830d226e01ac096433988a6012422c405d8672017400791370d1e173219cc05d063b003c010868f226e038c14a854d0a8e02ec17282430a62239c035866108321b5c81684ab0e26058217fc50f19b5017617f800f00ba4a2c30586771031))) (q (q (ReplayFast.packedGroup 6 0x1c3416b4103801a03b423d80cf817a265a01bc4ad0a3a2682006c0ed056e003405e84c1006e12c448a40378a72155c3c692e913621d9c3b487731dd21ef439380372495003615b80ed001e00342568191001e03b400684ad052a033c072815905aa17e40dd87bb2572040c4f041bb9dd21f149468b81058a09f40a540cf8b6214e406781110a3a2632067c2950a72130477487c5251a2e049258bad2366305c162818500c6193c0a6814f019e038406b80730aaa00ac27784bd09d22fbc0569102832314744d9400d801e14e426085570f1a4ba43b387690ee63ba43de87272496018c0dd8191001a26c20c8c4c10a72155c3c68d4b25d21d9c774924b00c6033c3b487bd01fe193c308881b02b208bc1c385f901fe1a3432086cb03cd033e3b38ee924961da43de86cf0b8a09b44c5881313ae064406741bb969a49ac0dd89b0856f03b400783bb08f643743509273017a003c48a89ad135e30ec1d392330ecd0aae350906a847f187c91d410d85562972076c0ed056e04343d084b11281043615b823f01da02f4007872b0ee61c9c52f83430cca043215bc0ed017a14e415b85570962254215bc539047e03b405e800f056213043b387690ee63ba43e287bd0e4e3ddc3958485096212e415b895305f61e3225cc6650b96492a242c5391dd23ddc4a583a3079a0d14935894887e30efc7d9423f847e03b405e8a64847f03b40078539047e15542ab84b107e225cc0e6893087e3437435084d6847f003c07680bd047e1d9c3b987270ed21b3c29c8ee91eee02f492584f90746158c1e6834505cb49ac506423f8a724374350848505c903b600780ed047e1e8425685c686871dcc3938342845f0ed414a80e5045d0b5614a8baa847f1da43de823f05aa003a1a1cc5d14b908fe23d80ed152104362c782ab14b503b61f8847b001e08fc086853901da155427b84ef0232151c31090b306862fbc25c8b4681db1d9c3e28c170c9e46cc30885391dd2089407f8ed7030a03b42778416821b14e433285cd0aaa13bc27b810d02320d0c56b410d877e0ed414a85c122122eac08685d980da015a2e6c7671dd23b5c2e5c18511e908fe29c823f0b96155211fc5390ece1da477487c50f7a3ddc2e68ac324962eb48d98c17052a03940ac818501fe184432785f90d260e9c58a8b61047d17363b387c51dd249ac9258bad2366061407f86110a8e42cc255862a8b830efc10283b5052a03940ac85e3045e221a1f8c00f08f60fc453285390b8215542e581cd0b620e8c2d18a3c8b97046431090e70619170629c87670ed21dcc77486cf0e4e3ddc2e08ed70ac616c450645c18a721d9c7748f770b622b0a0e6c3a10b8207341e686df03a61b121f8c00f08f60fc42dd82bd0a6e155427b85c7823218848738a98857b1da415e86cf13fe42b409443f18a7216c40c485550aae13dc2e383f1023218848738a4c8b8f29145e38008831314e414a87670ed21dcc77486cf0f7a1c9c7bb85c71dae163c2b18a2b251a0e1c1d1869103124bba2e3c295146e4a341be8f208b833b641d081cd03b20f32021c14d029e11a402145bb801e16c608c927488f7003c395847a8a9f30ac52d451d8232188487341118752044223dc6a108f6003a172c6a10a72147417285568a3b1d9c7748f77030e2832242c7670ed23ba43678f771856061c55a447ba2ca0eec08c862123da03ee0a6814f0087010c07d4453815a0542205c4ad096225321f1cc2b15750ce61ae8b8e85cb12b40048bc7142a1a848d682e5147226340c5921f15b9096628e8628801f49c4007418787720d748a5837f143104e63048d168043024c0a74015938a13dc583400f830e008400785b10b6613045dd8d89126e1da43b985c50f7a1c9c89992b918ba1684317865b08161eaa007c00f030e008427e80150a6e0d3c3e787d10dde1c743938bbb07c62a7200ac021001e13f420881871386268c02d8459068604e448f8339012a043c23d400f804216c407a85b3001e008400a80f50b62061c5dd87730e4e163c12c91e90d72037c62e8b18802b061c01083a3001e16c42dd80c9068a005429b845309ee07640e98a4b19d62a5a229cbbb0ed21b3c20f8a230912280220fc2110396475c54e43fd8396303200ac41109fa11641fe8683090a1994056801481930f3438f87250f8a1c7406485b317750326260841f082213f42298339080a165c064854f069d16ee0c380210b6247a407a85bb06962d1427b84168b7703d40c380210b620e8c1e687250e3a16ec52584f7177516ee0c3802101ea16c462a85b389ee2da22d8c02113dd030e04580c2841308249574379802e0de2207c171081d008623580208b071824314430b86161bfa1afc3bf06bd15be1b586a28aa71a8494540418a560102273c0bd00690e46226839085570efc5c24245877e0912154c12b0179008600781870aa600842c184ad096215bc5838537095a151c20b84ef1532080c00483a317c62f1c95c85a315ae29342fc846d168e0ed407282a905561c1c33284b70272139c20d81b10496022a2cec3a3091105b630e8661083205b2010c553001e12c425681870b0600842b7c0bd129900862568ad7022e2e4429b80210b3a1c7c3e2869b0c2215bc8388c048b3b163c62e8b168b0712b44f6456f96561b0c5264553801e12c427e80f50ade14e42a9456f89fa) (ReplayFast.packedGroup 6 0x1d3c3b486cf18561ef42798535126e36243288655030e032405882bc81931ef46c481870192362400386910bd622442f24187917e001c34885eb0bc903b632986570a89033e0c3874f0ed21ef43b387c501da003c067856114862f3c83c8b3d0c82023456640cf830e1d3c3b487bd0d9e1d9c3e284f3001e06b435080cf14622f3c1d38a3b0d220d7432086c70d01033e6158bcf163246b406741ad84da290a0c3c0ed001e00345af800d001e294c0c38c2b0ac22cc20c3c6a10dce1f0c0bbd16d0c5903b60bb800f0e9e061c3b387691dd21f1436780ed0f522a3c1d5829b179e2a1a076cb7b01d9061e3d48a0082ef003429b800f14a62d7c006800f153e1a840bb8b3107aa0eac1b48bf716960e1c7d28ba882ef30ac0b286df19d6061c17e4129869a0e7c1e441218476087a02fc3b501ca022c0bb8217180a05bc286810b00bd02361d8820707820d5c16f9183249e0c4c84e909b0616034c046408b81ca0ed46fe821d042e1694289816f01161fd2016c0e506a609247878457052e08ec04982712309003e007804d0059046e1c78381062900b6016800d15bd023627f8cb4805b00b40078537001a02342798bbb0ed202c63de83a322661a4c2068024811b023429b80b10e3e1c843e287bd09c21a6a058d2ef06962d3a046c08d05be0ec429b87c90d36184412483530b060c4c7f48649063502363de82df076209241a98309062502265159295143500b6007800d005a01362798416805b2cd429b834d073e48fc3088e6d07a1003e0dd800f159d00661b0826b0062006445784c924ed003e00781bb0a6e04a400680350f5225cc61d87670f8a2f3c026802d1506046c3d6861106da3fa464f84a91e6e38341fc80730162325c315402d809a0d5c16f91492136101416f83571fd2308c139864900590136006803512e630ec3b387c5179e013458a8c3b074e0222026c00d02420ed410283c1011a0a5402685e30c1203cc07190bc811b00344b9812107820ed42a58eef07ba394c08e81ad011a095c10b80451a5904860c4803480af0d5c16f83c10e2e45240d981ad04720554357404d852a0f041da82051e260a9c66e80d900ae0e6c1648121009904a6006800f037600d429b812909e615543b487670f8a2f3c15682b7058a186c51b42c58762081c1e0835705be426c84e80d31eba0c6461182730c9203ca15bc2b709e60e9c0448554856f186c51642ad8d9e24b44b48c2b0192258a14dc357072504a601a87a90252186c49d41bb801e003401a84f30a6e15543b487bd0ece1f1449b869b0c9e18442b9405f845208cc0a3400f801e0034938853700be2d8c27985550ece1f140dd8bcf25b62b0a0ddc4f3180a14342888d890c22045c253405f80be06263d48a9080bf2b446f6805e81131d9c3b487c50f7a0e0a02fc533074e0abc592400f801a003c02f82ab02522094507405fa4e2017c0448ad10e9e1d9c3b487c50d9e13945e78ac306ae0b7c9378bde8113209402fc05f15a21d3c3b38ee916f6297a02fc0890e9e1d9c3b48189169a017a044c537152615e4088400f801a003c04492d9148e13cc49b865925b628da044c0890253291c3d489fe811314dc52a84f30aaa1d9c3e28bcf0f5227f48d689f8801f003c2798d8907520224003400f801a003c96c8b62801f14dc007874f0ece1da477487c50d9e2dec5e78c2b00be29d452e8a8307620d941b4838717bd017e367805f14be0324094405f8d4246b41ea854e801f003c02f8a9316823b9c088405f8d42044402f862a801f003c2ab8555095a13bc0dd8a9316022d64088879f1dd21f14197924b175a46cc73181d101fe18446dc822f889a12920ddc6a106ba2f1c3e4925b0d09003e3b387690d9e30ac0078ad1164a03261ab84a0801f1a848d6818714cd0036007800d13dd003e006822f017a0ab41d180c9001e0a6c84985b30a6e06ea14dc00d055a0e8c06482d683770adc01240c9855a003400781bb041614dc11780bd058a199431080c904b70d1418f40c9879a032444a422f84b6003c00682ad037608bc89b81190a8e18840f384a7239e174487b422f8a6e0e8c037834d045d096e007800d055a06ec10583a30232188487385b30a6e162c597420b8cca0efc10283b306ae091416f9137048e082c80c8059036207c4912825b00560c4c14d830a85af2d241448a9c858b0e7c55d42ad801a49c45ae41bb8376003415680bd14250ab600681bb055a003c0e68f39017a298a156d271037602f40068acc839b0e8429c81cd0aaa00941fe91d684db30ac59041bb801e003493881bb022a2e4429b8b5d074609b41568a3a84db14dc1e18115242e06d40d78b910d8609b415e8bbb058a0d2c91f83030c2203148f6814b07c202842d942c5822a2e445a442bd8ee61c9c7c882b786962b12136c2951036023c3088f0f247e08be1a58b18837716ec006826d074606ec29b822f039a2a1c156c34b00dd08be1178bba84db14dc2dd800d24e2290c54782ad167a1bac0c587bd15ba02245d0422f8ed21dcc36787271db23e440ec841e837728041448a3a8313062415e41918742284a081c6cf001103b65008c2b14f5033e1f18a12806f12dc38d400d801e3ce4076800d019e03b40068103001e267c01b83a30a6e04ac40182b11a961e3465f85570b8a1da43de86910d2618bc2fe85fb0aea)) (q (ReplayFast.packedGroup 6 0x80401a83a903362e9c6c48937000e1da430986150ca205ba0cdc54d0ac206f20a4c08b017a11ac1688221158e0ea429b82010292362449b8555000e184c30a86530ed205be3de88fb0d2216842f041498ac20c32046c1170a9625743b1837d033606841338379017e08c2045c08d063a022c046814902de01444c38117191a26b20b7c149011602340b78065022e152c813898714661844331416f8a92019408b8867204e261c517861109ee36220a4c08b011a05240068051139e274c08b854b0a6e080417541498116023408b854b204e18441d081d913a104e627b8554803f03a4305891d003d04264e284f3161d034e0848fa901a5042e04f8150811f03a430590fe81170a84046808b07622574047838702ea09542c940df8742229c39b84771ee5022e150808d05ea04e404580df04ca03946fe816f0b0a042c8a28148827304e40288990827303a408b854b1c6a182c245813909d6052a17ac2a1011a25741c482c48543023418e808d05420ecc39e8051136d0a8604682a105ea01444c142f5822e481430889831b1213dc2798a110442285a150c1170a960804150800d00a226e44da853505d704443e287ad12a61844253845d05531c6c2618416854326dc08b92050c220e8c0ecc5371b1248fc3d681d905410a061b790711f923ffc7e78f371dd90606617921b03010236046828105522baa120c241197d0aa6557833306de01f41d884e705d6249c4ab82a9179d0bae557833300fa139c1b78ca305d6287451086590966352a175c3b105d61f243b48bcf103a2bca154c2eb0f910a0614084e705ea0aa44b242418962090217ac2f507c60a021f7c2eb0ed10f8e046836f00fa0ec4273893105d6328c3b4881d12ed0c8e5e787c5022109061d18535079e45fc39b82410e3d0bd614084e705530b4c29a8cfb1eea45fc39b871f096209063e285a11b0a1a6c32882408503254455e808d050200d41b783a31dea1c7c3e28bcf12a6193c6498ac6850314dc16981a50a020e8c77a871f0e4a1f1438e869b12a630ec308864f1fea1c042908f7309661b0456a91370a0206941b782070de64814059823d0dee49ec832426382aa0c8c8138e350c0e0a02046c263011a271449082d319f61c7c39287c50e3a27448bf86410a9a0b44093853507c61552046c2a904c6014423583a3011a228c17a874f09e61da400389371b121ef432a86510bd6191c89942f589ce2aa2046c05108d6153416881270e9e13cc3b487bd257244cc32085a1011a24dc6c488790caa194431b42a984c6014415482f5128e139c30584f30d6e362217ac54d05a2013409342a98a9a33ec392871d0e9e47a4093426385ea276c17a82a904c601342738aaa84c70e8c13185350e9e13cc3b48f710f7a0b4c95c913307d22522131c05109ce252423582d319f645fc131873685eb0aa417a89c507460d2c62e8b9d0e3e19043e28f5307c70fbc4a942f585520f8c1fc834505ea10348bf93090c8213bc1fe440d85a6245217ac4e7179e19643e487d11b0a1ef439382d305e90ff648a8cfb0e3e1f14669895287f30e8c1e68b9d0e3e1c9432087c50e3a254c5dd83ef8c9e13bc24143e380a20d2c62e846b18ce2e74131c71f0f8a098a1eac4f70ab10c8e297854908c2055483283230945098e2d0853704c61a6a154c54d0552258457289cb05a633ec02887250e3a1d3c0938221162e13dc98442a98a9a0f541a589bd123233ec38f87c5179e26b4154812687ab0e8c1e6871f0f8a0f521f0c4f704422caa1eacbcf09ce2af20cec19d24f90f268c3822b845605221ddcee90f8a031482681e281430174050407980f2129202ec3bb00ba05a21ddc4350882110c6ea43939bbe3b342178dd68143374c6ee40958142025401542398472163a1c7d2d300b10e0e3e486eb0fb90d9631088ec8687116c198cbf905190ca608c831f815a053a16cc36305b244d218ec0a902750c6e05492a08457044c015408f92ba1d8c1c4819b034208ac047918686330d8c0d381fc828f023c0a340d5834a451a048d1af00460cc490d80d5012200aa14bc1851fdd08de14b9186846b08d411b8718862b41fc237917a80ff1d8c08b807f20e240047ab430b8a920ca2184c1af06390086089802085af0b5c8a989f485fb0efc8e340378a7e080c01b8bee858b0b143c481b685f7182431642d785ae279217ac3a30d261a441e685f90c82206429342d793ea1a7c2f986390bf218441d192b90f761f0c3e287270d361a5c1e6853b0c9e0d1434284fb13e50b2663792b8858b43fc15e85f9068a175a15ec2491e1e0fbc3c88456856f1b7c367832f121d0ab66f1862c84e74b6c4d7405f81be017a136c08d213a426c32480d310a6016211cc32f0e3d06ee87686988367165c2ba41ad868e26220c3c117029905a67648ed3087a377a0a9c15302d1033e94291b3074617bc1e786eb082903261b6825120e902c627982f480a30144007800d009a2dc2028c0b100a2003c00680c90e9e1ea43b387c5179e033c2b08b5c819f2a3c54391ad14c503268a88b5e80a3003c00680510e9e1d9c3e28bcf0f52032459e8841150d03262cd8b5c80a32d7c59883af074e1cac35091a716164ab45a58051153d02c6067800f001a0e8c0588a530a6a13cc3a780070ed200942fc87bd069a1a4451886411032284a058cb710746) (q (ReplayFast.packedGroup 6 0x13bc176803d07460bac29c81cd0b4628f41238a5485d70524279886b05da00f407682bf89de2a241238aa281db14dc1a58c5d173a319c91f871f0b4217ac3e280ed0d31095608682a50a9a0952123c35703e241ca086c10d040614e412383a30aaa353c3d487690f7a23ec95c91330b4224dc6c485c50c5e17ac2484247821a14e42aa87671dd2353c15282ed007a24dc92581850c9e091c561410d854a0524176803d0a6e15543b9872714be24dc62e864f02190a9617690dd00790646028800d0322028a0c4c18913cd091608c886683e30914325864903e205ec05980e308c50a5e92c8768850310b4768426589e60992138d01903e109b604f90e084cb13c44f6414985da3ce401ed271007901360a489a4807b00f4026800f02ea099402d859d09de13c40a4892113da2f8c1ab91330c8210243434265809a098600e89a4807b05d4026801d133e003c260854d037a00f205dd1ff00c500f629a84c10aaa475c60782c70ece065407f891b13ae0d5c6c4803d0c2212943cd80ad017618aa0c4d16113ad0136007801d009a06220c8d16113b105268b089da82131ef4004409188c2151c82d86330832023e0599064801f49c4007403784420842007c175003a023c01b803502120644130800f0122002c29c8149142d0246007836f07462f8c244913309de1904048400f8a72003c13281491325099615789b884c309840058a6684c3003c4d34191811e00dc01a80a300162b6a084cb5f021200d40058ad08213003c4f340a380a227c201bc08f02ea007401b819104c2028c0848539142a0526088832f01bd0426017800d021205244a8426194ca028e13280bc806f00342808191014600bc130856b006e0996005800c806f14dc2a380090d9e1ef450783a904262e840888471006d0986017800d021215aa051c00d0146002c52f419196ba003454e819100162b620c8c1910a7200340848149074620444a741918a7202f40c8881107e9083e1d48539181e475c2aa8f3300c505265d984e681930edc1a28148814702f452f408f82ea023c0648b63006a16fc1308265041e028c94542658a7216fc2ce826106de13bc50b80a90176069c911913284c329540e689f2845b14bc03080e7054903260ba808f045a167427783a30a8e44dc00487bd05061c7c1e683450d261a442fc86410c521a0c06481d6845b08841078ace81931994064408f803a08b4047803482a7054c00f422d803a08841078a6484232a6427b89a4841f007c273408f811e299a0ffc5f713f107a602889a6834f1eec3e08ee90dca088c14b8bda82df14040b7419b8a8e46d20c0c4cb0aa905d604a8aea82df02ac23c41538156054204ac09506e202545578aff02a6002c0b78a250b7a256a0b7c3b102e605bc416895b0c820664899416f89ce458457a4153803a29c20a4c3b107de1552093c173235e069c63441098a020c9a051c0ab0175018e0318153042102565758095003a028c4cc86a1075604244e39161229626fa084c6a106d20eac00681091e6226145fb838717be0022084c0bd1355028e00e809514e2028c08485390aaa353c3b381271dd22dec57b40a394e201440518056824f1d9c1b483b905be286204ac01d012a27040b781491382049c0b7c3a3133214e44048555181e3fc43b387690f8a1ef495c91330b42113c6c4862f0b8a17ac2ba8570829300340844095803a02545388aff039a289204ac051012a049e08480a38442005204ac0511db629c429c80510aaa1da43de83b315fe475c0c28c0f01fe1ea42978fbb01460b7c1ab92b9226617e432080230626049c0738e19091a052c2db840308ca0252093c3570a5e00d4402903104e2094a051cd4f1555015e02b8d88811717e40304057a44e303a00ec08b003a015c051837115cd028e0518afe80af015c96c801d01162bfa02bc01d00ae15845754057803a022c57389c1040e153428a812701622bc41e082df06ae2ab41d8826c803b015c96c801d01162c8a06ec261057d015e02b801d01160dc459140a58a960ebc39480a72419015e045801d00ae0dcc045801d0f6e015a04cc2850062490a02bc963139a014455b84e709e605bc76d8a2c803b007418e801d0146022c00e8057029202f401a897306660dbc0ba80bb0c3605bc27883b116ba2cfc5ab8bcf013202943e480dd05c22f7a0bac36f0c3605bc2788b571986066c5ae414981162b3a02bc05701470ef41eb83670b5205d437e80a303fd017e320818080af2914864836f00fa05cc658850d1df606048d785ab050100760458149003a4b6402b898b00be26c202bc05100d2291200ec08b02921584175898b0a6e246c2a6822d006a00744f184b11362015c34c87cf0e3a099202bc64f0cb2015c4eb401d9f7607a400e854b041e029c914422d801a44dc1168fbb04c50bae2b08051148a3eec175803509e601446c486111f76029c90242eba26e08b4131c54904c509960de8550829305240458265001a014496c89e70752257496d838913ae2f3c3e487bd0d2626c4150c5f9036d09960a4808b0ac2153424c86111b1209560de81a184420c320cdc6490b5641741ba86248293022c0a480510336158448d419b8c3615844f1416f9b1224dc30986150ca214dc2aa87690d9e1c0c29b85550ed21ef46c482010752001c34888fb0c8d0526045814908d6) (ReplayFast.packedGroup 6 0x69e286829281f312c48ef8702815f03fc898402586e20092055c539052e1552012cacf004a095429c822307462b6407c80af006a14040d380ab0aae12c420586b5129102ae12a80250746088c56c80f9015e00d428081a70a7202aa0d3c539068e0c1c42b871f0e4a0614774871d044a155c07f9245081502be12a8025001e088c56c8539034e155c057840a834f0e8c12a8539004a088c56c80f901a602ae3b387731dd21c9c76b8225079a061407f8345158e069c05540f9801e0e8c29c8947096200bc2ab92e902ea03fc31091d10ada2ad2055d277155d0096012816f05460094280825515ae14e425685570ece3ba476b81850541009656f83a304aa14e407c829b01a600940558507158e0c64229402595be0954151829b074614e456b84ad09e200941a283a30a72034c56385570ece08fc9358aae8547088c56c42a181524b1a138c20b0e3d088e1118ace84b717b430b87050f390966327861104b5088e043822304e2299429c83a31022155c25982a10dd63ba43de871f257217e412c8307158e2abc4508ad6854314e42ab83a31022080c1128137079e1c7c11a83370537003c55e42718446021c3b387690ee61ef43938a6507461a4495c85f91dd214e4112800f07460f3c09b83cd16f203e4297919f17f2392c17b8259a0da05d2111c22312a102be1bb80af06623fea116c64106c61a0a111c0f90e7a0e04636816b2576039c8c383c9054608b207ccacf044609542de8951044603e412a853901fe08943758c0f1dd21c7c2f7800f015213bc8cd8bf91ff6017455c4255810e2992111c0f901fe003c11182550a72089477486ef0e3e1f3c4928a0b073e0c1c1e78a0d03224c4a111c0f904aa14e407f82250dde1f3c774871f0dd61ef4101800f0232282c504839f079a46cc1e782b306f60bc43484191a366184416541498322464207ccacf01f2052404385bd14c90526733895081f3399c043822304b203e44fc800f1416284c1cf84b1005e1ec461d878d25d228246d68611059a09fc0a442599cce2492111c2550a72088c733800f14160e7c4088a090c42026c01a815923a2283212ac08713f1088e733893083031f243758769182e0604111423fa5d2399415c878c800b08d4002420b9dd21f14436924a81a70d1c069419184b2466a0c1c0a90295049e43b801c811b0e7c09340878322167c0c1808d0322082c043803484173ce4557801d24022b3c56383a305a6049a0c1c08d12a1021e8f281a50a020cec00bc01702e2060c04341b79df6068c1b181b70a1a05c495f8218836f3bec0d18516811b02340c8ca1503222fcc79c801d074a06dc56781fb8a6e2abc77a82d30e3e12547b887c5096613bc0f8c34f15ad064650a831d03223ce400e8acf006a0ef42a583dd030a480456382db179e0cac93087c88323285418e83a1006a14d40c8801d036e05645578ac71dea0b4c0d183c106c61c7c46084951ee2089c3e2815f096613bc08e895303f62b5c327819d054506de18e89508323003c55e81591ec62b1a0accbcf1dba0c1a093c3471de5018e79c801c801f003c1768063003a2992007c19105da018c00780c9036e049c0ac41b785da018c0f88095159e1f7c4a8419184160bb403180c906de003c29a823f04aa13c413883a309de071c56b81b7142a225c0c880ba84e3082c11f8ace84ab082c11f82ed00c60254064836f001e14d42aa859d0ed21d9c16f8a0f048f0e5414d423f86a22852105c2ed00c6056400741f186e203220f4d161167d06de56789510b7a28520d3cad9005e2542031cf3900c629920bdcd430055018e064806302f6472c780417b80c603240bd8035031205620bdc063226e0324280817306e22b3c29c90f701c605ec07f82250a461baa0bdc0c900c605cc87b836f076608fc0ca817b03f6134c0c283871dae30bc37586410a35065687b823f02f6038c26982cd070e09f4188418982e60ecc10282df077e09c4416412786aa049a0acd161158d018e79c8a6500c628520a4c7670ada0b92031c53905da03240e383a9032a018c2778149112e02ec327836f03122b5c2788adf02b22b1c8309022829305244a8419581923c6456741918c9e0622031c3a90a72080c2aa8c0f23ae1da436788fb00c506260558d6d034e465a05dcff9186602ec60b4149829228542de90dd159d056633283e682933ce45324005a49600145d640d3832a215a064c0d305da00f47d7804d01da034c1d882ed007a0a540a482a522aa003429b80c902b217e44d2818918ce0e8c34987bb0f823ba43e2871d1dae15548518c168193013406982ed007a052414a83b122aa003415280ed036e06240649161058a264a064c0ed009a034c176803d052a0ec48aa800d029206dc1528189032214dc4ee89890222499c06441b7801a14dc4d181e9133a0c8c4c0404d81a60bb401e8faf0292034c27380ed0099043615092b881db014406982ed007a0a5430581b681a70bb401e80d3029201444d283d3001a01344dc40d381a626da05bc2030aaa1d9c77487691b1224dc5d6924b11f617ac2e28651099a172484180b708bd034e176803d021a13bc27984f704aa091c07685390746168c10583b3040a2d3c01a8b6d077e0b7c1ab81f101ce406406986828417082c1108b4681db13cc0a482ed007a21ac15f83a301d9091e12a810d09e6))))) (q (q (q (ReplayFast.packedGroup 6 0x33ac05580090316074c0de8b4f06ba387200fc22700e2002c4f98221003e26da048c02f001600f4048807102061ea429c8a550a8e08841418a4d0ece04e2081c071017e018476d85f9020639dc3498be31645040e3d483a707a21a4c0848b628123089c048800b007a08cc4c3409180160e9c4c88071001602fc03085f90d261ef45f1800913cd00be048802f14e102469388090817726943078a7c812302ec01e8091005e07fc29b820f01f2040c273803525f600dc0cc41038c3602f4081420f922624e4361893a83ff02440178a02833307fc52f4103933e183c53b40f980a2268c196899a81770244017802509ce250405d846b0aa6280c54880bd840214d41698cfb1b0a17dc12087210ca21954261860123e2184c08140bb8a6a0f7c3b387730f8a1c9c5e78cfb152246b454380f913f9024601782050332083c05d80bd0a5e08b401a802f04420244108860c847f0e9c2e1422d805e066410789a501621d3c3b9872719f62a441d786a1005e452c54440bd80a202f205dc4e701763b6c4d184b11876352c3b986590e4e267467d91ad133d083e0cc802f004a139c76d8025153a12c461d8d4b0ee619643938a8919f646b45484199805e25020c0c5911259040e3de86cf07521cd483c8ba111f6040a067c539030102ee76d8050812b0e9c29c82030ece1da43e2820b046a1ef434d8699000e1a4432a865100b717ac32285e6805f066405d802f02ea025451285bd15fe016c012817d138a05943508e2a80b7139c1d69161234e2bd2017c0bb033214e45bc82c70d3a1bbc27784b30f9e00bc14e803500b649c4159402f858e2de437787cf0a721a6c308802f09de0094273860b10fa033a081c0c70b4219fa067c05b22c20414619864f16f21bac3de8a45167e08b483c40bb92b6066449880bb007a24844b2860f1856040c4be40bb92621fdc0e3802509ce45844b68363235a25cc067820f17c644cc05d89770c82491a0ccc23f03320ae476d8aae857308fc0cc852f040a14e45bc86ef0f9e1a6c30882a1053a00d4048c4610a8e065c95b8090856b123c4f642b3869e2d5a14ec1051866193c5bc86ef0f9e2f3c02d82c70f522794277833913b50666028802f138a0dc40ba8b0911662bfc2588199257244cc3c68d4b0bfa17ec32185c50bcd00be006803522c214e45bc802f05663ba4012871f0ece2d2467d91ad053908fe11f82a11db60ad44be8057044224fa15ac0250f52248211fc95b056a0dc411f42b580a2248211fc00d006a458429c820312f625cc4b68be307464ae4899823f06c6122432084ad08da082c4bb871f1ada0f3c3278383098a3fe2159c051005e27ba154c39f1de90a9632886550c261a4434986450d110a8e00d802485433b6c012429d8aae0b3c4b940bd804a265a006c00d017a00920bcc08b07a105762738024817f3cc4038404d809a246200dc15d02d6103c05f801b04ad05763538179070e0ed410b815d043502fe2a5817102d6103c0aa80be802f479419d81a5002d0a6e36785888137046404d42978c420d9408c8300844f089c14b829b01da1ea453e429b80e2049c14bc3a7044e13cc03885350aaa1da43de86930bf201841d3822709e614d42aa87690f7a1a4c2fc82971fa613cc29a85550ee61c9c30787a90b1e27fa14bd2d9044e13cc29a85550ee61c9c30782738b1e2912113d271044d099601489ac846701c400580c91db626b2113c00b046601c4113825f81d2114c00f423380162794119825f04ca05640388029001603244d7802904d60d84142809917f23862132c071001609844e28be301164ae2130c00b1349097e00589b7001601c426090c10c22097c6f68d8884bf1804005899084ab18044c242338466002c4d8815904e508ce119807084970194038423381d2061a038d271052e002c02889e5001601444f7800b001a01444f9800b00a203244e8800b00a201c411980c9073e08fc24484ad09de082c38f83cd068a092c4d980ad0685092e277800b04ca02b41254233801601444e240cf8746033a113c0c9135901c6938800b00a22694119800b00a201c44cf82271332002c028800d134e265c14a800b0192266c0ac82fd1339089e00580511302268c00689a70192266c1cf8535022b037c31382550aad01c600580c900a201c408a88251359045641281150786002c0068051137226c41b286210a96089c12f919d030a117414e8261053647444ec429b840214d4942811105521a62130c019131101c6005805100e2098212acbc704aa441a038c3a70016003402881170ec64b6c09d814d00e20314019829b1212184400680510f5a1f2436782131326262c0ac89888537271c4e08159137d0a5e005800d02320d9431084a506521e6a119c00b001a045c3b1895d02764b6c1be823304360c7c03f4271a2c22cf2107c4f1103a189c10740cf891209c406742939e820c6a125c335051a116c125840482a703a40a942558742080412a8b7d0dbe1eec92f8ed884ab0bbc1788fdc8293184430040bb875202ea005c025232600942a680d70152002c18d857f06ee0cd401091751cce052415a802b093e075c89384970a62197c31a82e8846f0e7c1e540a3801a028a02ec4ef00b9066e089819a844b05d457740ed838e03b201ec2ed00790256176809481af035c11b4051838e0142111c2070ded) (ReplayFast.packedGroup 6 0x9200ec03d014a002400f80510052016c0768a5b0012007c02887a90039016e02d839f003e0d3429b806e803b00d4102801c80b7025402d4087825613cc01a8051038e068202dc01f001201440148ace803f002404580c900b6099404580c900b6007c0958009001a273c01a84b10f1a352c4d686110cb24a544e5405b803e04ac102800900b6021c01a801d8c420072043c08b010e02f40ac89da80b702f41cf80870116007c09580090562003401a8159101e27642588c3b0f1a352c3b486550ca21ef4348805b0d2502f6004808b05562792043c08b010e26da05dcf391335029679c8008812b1cac004408b803e0254150808b0012009401f8015017a029405d84b1096629ec6518a96817714d400482951a96155c32c876914ea1ef408640a5817a0024012803f052a0ed40528a7b096202ea052c205014902f604580150012009401f8159010e2a2205dd25d0f19022e0128edb011502960b98355104601b41f8408b8012009401f801501163434051ca8f1c063d9c61d40958542007c10180150a6a00241589161014602943c68d4b25d2155c04a85c50ca204043b38ee92496064c266871b0bda185c3ca82dd0d5a0e8c38c40a5811600548b084b11691025600a853500120ac404a85568147022c0128009002a34340f4408b804a021e00483b5040a1bec3108295077e178c79282770bb203cc153401f803e00f603880090a5e039c08c8f450136188414b822f0295007e00f8920805f3d4c49b82591b11007e0048025007e250400a9161001208140128d0d003e259409a896c803f0024012803f12e6250400a8159004a002494c896c803b151c868812501150056012800b09cd002600f8009003a00bc0e3803d010e4b6401a8537014630ac36787690aaa03d400a40a3814a007c5124087805e029400f8009003a2bfc3618a24807b00bc05280bc805f007c004802f007a4b64043403d803e002401e812b010f139c043403d814a007c00480a3007900be01780bb06e2029401285350012152c00f801d144a0cb457f8b0902b218049428af50c221a641e081a306c6416c1ce864f0e460cfc2ed858300b1029600480bf00a20294151824b003e007457f839f069a3d4c279801501ea00d205fc009054602ea05ec01f001200743078a248177007c4e24087810e26aa051c01d001601c424c89c10c22095201ec01f02ba245a017c01f044e256a00fc03d003e014400480a5005e04ac29b801d017613bc27984f709ce00d40518c2b0dbe1f140f840a389ee028c02840bb807a002429b801d0aaa36243b486110f7a0e9c34980918bf221f201ec01f005e04ac01e8051001200741d3806507aa1d3c01a84e7012207ec051c221149901963b480650ee500f600f803d005e0f540958051001200743a78035011e18443d687d10e4e163c048c0f516ad023e2a5820720ba106c045403d803e014476d803c8117416c2978461032e1c4c20c852901b612ec047403d803e002400e87730e4e163c567402f803e01440e3853700120074230802f014a4b6401e897d126230ac36f86cf0f8a1da434d85550c222d6c49f403d8012007c0178537003a1d3c350823e805f007c0288009003a00f401784990c221eb43e487d100cb1b3c3938c2b04e500be01e801f038e14dc004801d005e183c2798180807b007c02881c70a6e002400e8065007a00be01a802f01ea24fa01ec009003e014400e853700ca13cc017c59112e5007e01e808b005e002400e801f065a26dc2a989ee803f00f400f8990811700bc00492d9124200f601280091a2200be00f853700120074017803d01160aa438f87250f8a1c7434d8c3b0c2202441698cbf096604ac4c882b5017a00d2048c009003a00bc04582a90e4a1c7461d803d003e028c05e898e8117279401ec02f0256007c29b8009003a0094273803d05a60aa4182917f0e6e361438f84b10c86191432a87c5017a1a6c30990250f16211426c403d803e00bc045846b00120074095802509ce0e9c29b8a4511b2080401e85570a161f243e687c50d9e1ef438482f30e6a2f6c348869306f6032c063813d0262058c3218645052217fc3c584d90baa185406e408b801200dc00e403d874e1d9c3b487c50f7a1a6c1528698806f2d741968a44805f007c004801d005e00dc01e84990c2227943008990807b007c0178920806f0e9c29b8071123e244408a891a805f00dc017800b004a139c004801d02b214dc235854b0fee24c44b68601250a189c1e081a306c6184430a86130d32155c40e872320b60e7432884b512ee104c3a481b300b100de005802509ce002400e83a70a6e00bc4bd893102b2044406f8201250a25b45be86990782068c16c402f801625ca00fc0091082007c09585370012007415183a7005e00d44f28ef505a60c1438f930909661f14277834f13d900be004801d003e0a8c4f2815905a6276c6c2930922fe193c27786411125007e00482a304962482004c01f001200bc005803d00e2022c53e8537140630ac05d86cf15461da401b8554811729f405f807102f22a4200fc00904c200ba004c02f003e01c404887a902ea0e9c58780090d9e1ef4615869301162892048c00b1389007e017800b007a024400f80710a721ea40818b350a8e0a0c3b383e10aa9040e106800b02fa14e43d481cd0752153461581650d9e)) (q (ReplayFast.packedGroup 6 0x340c48173076647d47ff8194807b0dbc17190da800f00748d78dfd01b2001a00ecf81000a00740068f39150200f401fd161163d00f600281b715024a64560401d801a30d40068009003a00f401f8f39009b0014534403f800a0e9c29e80d3159500f6002803f154a001429e83a701a62d42018c00515c1007600e800c804b4a54135806b01c500761b185f504d600c41cb400d9f020014006801d044a257c00fc00501f900761b8801f003a00941b7807d006e017c1d180291a7a1a4201bc00515a500be0028954804b001400e800d00362b0200ec005003e003400e80fd000a250c8b0896e803f166c9008005001a00741d98173105a190407e8005128625d41d18c74803b00144b38a810fbe2c9a006c00d003a14b4160401d800a2c4400e801f004a003c169808d005300145654025800a00342cf801b15a5007e900800c803b006c006d1a1001a00560028aa4801b46840028b11001a1f7c7c0800f800a25fa006d1a1001749c4004c00516c9001e1b782490ade45642f4400580123ce400280c9002a003c00483b1000e002c0068f210f922f3c544400d80ae002e002800f0192002478c801d000e00541d89161019e1ef47908711146d001e002800f1f5e0022002c00505560022002c0070012002c1f68007044e001459a400b8012001c038800500160034113809b14fe274c0e68b24801b001400e8009000e01c4113809b1465001e00380051579001e0038025000a00a400f89d0800f0094002802f000e00344d68051007a001455b400d805e00940064007805e0ea41008025000a139c026803700b613cc3a781d9126e001c3b387690bd6195432882350f7a179483c405b8b7a001405d8008809b139c01783a9004a0014004804d12c602c40ec925d12c100f62de812714b500be002801d141600a600e8005004a261c00482b109ce13cc0588d890c220222012c009004a34340148009004a00bc41283a9002a14d40128005001200dc2de8241007a1f243e786cf0e3a0c84109403d979e1eb492e8a74806f0014591402f800a2592014c005003a24a40048025005212c431090c1146100a600e8005002a009400482b10f1a352c30886590111007e27384f300510036002804d12c607340318938800b0034004801f00e2001404d8227001615344f98c2b0d861b9c0de87c30d4205da00fc005001a00bc27b807100160074004801f007900be006800b00b50036002802f001a00dc032806f09ce26dc3619271010d01be27989b7098215342a990c1029206f2032c037005e248461586c30dce1f0c5d085f91fa625ca01bc00d005e001400e8037006a088402d84f71499016e00e8990806f007401b400d805e00142778051001a00d402d8065065a26d4028800900de278c1d691ad1e4245a44ec406f801216f441280f880cb00bc00284ef001a00d402d80510a6e002448f8111122a082c412894080b7003401a8051003a24444c784b11876260c3b387c5179e317c4c491ad131500be03280250012343402d806f065a0024012802f0b7a209454e402f804a002402d806f104a0cb400a802f151e0d8c067812f24f101be01280091a1a0024002805b074a080400a853509de0ac4037860118be4a1434c86110b8a130c31485f917421dfc3dd83150e3602d412d406f800a005402d8025001214d44b881110416209449d405b80b6019601282990011016e002801509e2016c1d380250012005400e882520da17e434987bb0f82082c38e8c3b1401016e012801d001224bc02d8d0d1259016e00e801500120564450892a807b295401bc4f3132100be017832d04e2028a017c96922c224ea00fc24514990016004801f005e001429b803704020e942aa87670ed21b3c615803d05b6362438c8611051e1604130403d8016267411383ed13b900de01b83a7000e36242fc861110f900de00f800b005e14dc01b801d00ca155201bc01d131600f42ca4005805e007c095800500b600746a787a9006e28fa02dc12b000a14e4005801d001226242aa8d89181e0e9c3b3856d0c2203fc192898b051e44fa002c5390406002415883a5015615540b381630ece1da4002829a805f007c0958009056214dc0178201074a15543b387690d9e30ac2c48c4702ce058c002805b25b2098202dc009056204ac10083a50ece1da43678589188e059c0b180051856002c02d82270fae189c4f3405b8c4e267a002cee90009015e00e8a02806f015c03840298012016c273401f8012007c29b85550ece1da43b987c50d9e1c9c01483a5006e30ac2c48bcf018a276c012800724c217e47c88f2d167d00a600e85370aaa1dcc39387670f8a007c51e8307179e362400a861100520e9c048800680530074032898a803f002429b85550ed21dcc3678727005e0e946158589018a007c00392610bf23e444db8f2d13c9007e29b8555005e007c31385370aaa1da40178037074a1ef4004802908d6001c83c85a1016e3d8c548402f803a00bc1ac8a4480b70eb42bb8ba6807b0d340d6403789ce00542aa87690d9e30ac4db402f873e00bc0044029803a002400680350a6a15543b387c5179e00dc01280291b12184494a8627147900a6004801d001a00d429a85550ed200dc01287670f8a2f3c014801f075a3c8451e403780a200744c88921065a27ba014c01d006e25ca00fc00906b6) (ReplayFast.packedGroup 6 0x4c2a486a50c32071427686750cca13449518cbb06690116017861d002e011407a801300e2019c0958549040e017401883b500b2087c1ff80eb008e013c02f85290976075c07985ce80bf186428f8493038a13b439f867509a2460403992a2809f01c400983b5043e03ac2a4804f0a3e124c0e2866d09d9013e023807100260ed410f80d900b2152438981550056106c251404780e2004c1da821f071a1494027402f81ea00bc0018046809f004c038854900b203ac10481c8805f00bc04880450192005c081806701ea0174027834d010a12bc05f82d3028603fc838404f80e221040044047802601c402380770432011410385490a5211a4047804f002e03d4033812b256201c400987f11dde40ec02f408f802601c4033812b01ee034410f837f06fa46e40e440778026137403840478a3e1524468841909aa137c023862880b30ed49544047820a00c2022c0710a5e118407a8549040e000c04787130a52186430e84bb016601640698262802700c402283c100e200bc00b80470786026479b841900ce04ac00980f520660e241c380770d2a12ec32e817f01ce0fca023c04507860f0404c8f37002e019c095802f002603d402340a7869600a204cc01700ce00bc07a804506fa01c42a480990452030439480a6818304ac00990331eda017a04cc12b035e201c7ad805e808b03d402e80c10132014c0228056818313f404c8053008a15241ee84db00bd026600b802f25560c2a038d1e900f201c406480d5002e040c0618067069203041de809901ea017204cc0cd18561b8c36684af010a050467f81dc80e3026406083bd0a92182c9408070813302647e980c0813303040178877077a152406f8f3706e6026206fc0df0976416c31183d907b60dfc32e84e301cf19ec31f40df8c0e03bc05940d5805e0242060c02f0122005c06380790d860022038c3dd035e1d2a033c00f00ce003c96c80c1005e005c04880c70d8601e2033c1170ec6019c0a6402f805e04d4018406f860601ba017c561003e037c1d1801700e20b440738c5d0e421ef434985f906962e743208819005d034e1fd82fe80ef093412140178a023fac8f28377034a14040fe81f9008a047411884bd038a127411e8123002e4b7437991e304f247a486b8bf301aa01f403b806f00f6034c1698347073e08dc6428e551cf61c7c15d913a81ab47941bb81a50a0207e411e815f23d2435c5f980d500d603f436440d5a5ba003c1bb81a50a0207e40af80d5074204da06acbf301aa00da09bc6e11de9035628081a50af6069428086f323ca048c8f1827907120df42a4810501aa07b495182690486197461c40d5a3ca152428081a50de6041406a8137093a03548f280f523c60e3428081a50a921894255805d0a1e015c0fb8222826f478c1c691e50a9214040d286f3020a44e40e292b50cde143c121822303ee16e2060c0df006e04e430c81170a9204dc20d81b500223bf406082fb09a104de08b81368273045c8e78037026f15241848228826b035c08b895d0ec60e240d781b501a2239c0a341339c7a37340e88ec082630ec41718649062504be096842b1bc104b60928127088210a46ed4127888a110c140412587263b3422384311d9d046675f8ec508ea37e208acde30e8904461ab82df0e3e091c390410d942a04343619153159d043650a810d0ace00dc3618a14821b1a843618036804b009432f835e821316bc316409d80c602a41bb914701ae067c04e80e102a1041610a86f101e5001600292bc8207001416b4101800a2a3207ec00515f103e600289a881db00144dd40e7800a25ba071c0051565037e002897481bb001448340db800a2dd2069c0051481033e0028b1e819700145a140c9800a2dca063c00513e9030e0028b50817f001458840bd800a2b8a05dc005154d02de0028b66816b001450340b1800a2a82055c005150102960028a94814700144f440a1800a2b0204bc0051665025600289d48123001459b408b800a2ce2044c005164d021e00289de80fb0014524407b800a28d203cc00514ad01de002893280e30014491406f800a28a2035c0051605019630492a6801b01d420e400782560034003836b0ade05cc01a82e1235e1a9c06c8257033e025c0fa4063800a463c0318b7302a62b82031d18f08d602a48cd831b22163fec3cd805f8e7e01760028b6e807f001459c803f1501016e02d801d800e00d4280801c80b7003401840578142017402b816908723b2a02bc44519c5014601780051aad009e0998137027e36c200dcf3700f23d02006c371001a001c01a801b042a1a9c28086fb004e19cc94b4027800e00d40cf86bd03fa058401580750c42112200dc007006a003435386fb1872067c0f0802a801b006c006401d8a820e2a006c007006a003433283c5042a1a9c1da8501040a0074013805b2581009e0138f7b00bd00761bb86a7000e00d4096819f001a199428081f903fa025c00e400d800e00d428083b5040a1aa4006802700ee014410e82171ef6144c38081ab03ca0f1402b400d800e00d43538501076a04b40cf913923b61c0410d841b0019017e7e886e905cd016e339862c80af0e6c889868280a306a403d9138807b001408288b50be22c3200ec3b5040a05c40b5800d0a4a0b9a006c17102d6030a003c00d1e72001c00e91af21920b0c926803d06de))) (q (q (ReplayFast.packedGroup 6 0x37c0684037807e3702002c2ad038e1a7c0024023806e008c74280b51d1d008e07b80eb1cfd00461d982df06ae44dc04780110626493c011807704fa021420d80950c05004689b864b0b56473c0f3810f002208ec01c4011a26e192c2d581e7021e0d5c16f8011083605ea008c665012e06e40898010812f0d5c16f817a811f19942a384111b2213f40dc81b10d62138c133810f0a1e023a04ac26704a20e3c14f9186810b0ecc16f80990626493c011807704fa033203bc665206241dc0dc833d04ce461a016c01f005a02f2021c079003a025402183a1009a02f407182b717c62f6c39a90790d26057c06286410bf2007c1a98451062e046c1be8077012e03b40c68084812f060c057819c8087007c03c8095003a010c36f871f0f762f6c39a8f9120f2057c06283450c8200e408d831700ef461c073824f0455010e0268547003e3ba43e28bad236603fc30890d10086129a00ec0770039025696d801e80f74b6c0074077a5b601e4007920102061b0c04a401d80f601dc00e8097001e02740749069017e01e41d082b701a5025e03b801d0c1602cc1698096816701e41d083cf0e3e1c8436783bb0e69007600e802e80f701ec04bd29d017d01de03b807880f701e403d80b1070a003c04e8077005d01ee03c87df001e0e8403d809d02060adc5f18bdb0d26072c2fc80858d6e2b7203dc07b0fbe003a03dc07907420f342eb8303013a040c361807b0222025a03dc47706c239d2038c31b2336001e027800700ad00ae0158025014501462c68157213900de7458e8101aa3a62012c02b01960d24044400186e200240598001006e042c095801f009601c401280a1142a01349428190806f000401280368003000408580090256007c0258071002a014403d80cf0b5a0ddc830808480a301e406185ad173e193c5d140018a0e0dc42828000807f3a640208e80806b0a2c14680278f36009a000c03500020ddc9508501066a15fc3cd840301c236f46e280d51b7d00d6095801f000201440508377254214043cd826b01c200a401a8dba800304ac28285010216000400f81f303d6047408683eb007d04760598008821b04ac085801f023e49dc01fc0c3007e00d61a38008800307cc00083411ce639e40758e74800304ac01a81eb03e638bc00084cf021a0e4408ace791ce203dc73a410d8a0a04ac74a801f03e607bc33b8e211ce63a4417c80908217463c1b8810b05a60022085cf39017d03c620180b881c3020c14690fd01e23a140708e8e81e303c40208e7e81e709fc02740c180fa49c4548407d94ca01f42fc801d134a03cc4a083d10e6e29f4169836d1fd20924538826f018101f62f98014803b03cc4a08015003a280c03e8a6481e7299400a916f140601f48a98a90818304c4079407d802a01f453e86c3021501f606087c300f9030639386e71f22030439a410ba31e2692082c5d30ef903be0c780f503bd02e60778e8f1d4202e474240ef821603bc0828e7e82173a3406a8e82808310fc02041058876010207ec439008103de21b804081eb13d402040f188660102077c42f008103ae215804081c3109c02040d5884a010205cc423008102d62108040810f11140204081886e4222036d10f0229016e056828a80ab0384085401d82560072025c12b00b500ee3ef85f0805f02ac07c86c3016900ae0178086804f43f4066401f803e003a003c027000e16dc275802b029e003a015c5b700aa43f42a187b50896157a013c4071a1643f422990fd000e442c013849b0896157c00740278a561204229800e800f16dc2758d2d004e04ac02a8bd30bb602042db806d007602e401580070902012c6a9903b097e127428c404b80aa009c01d80070902020405c80f104a62fe2003c12b02063f3c0038fc0807716dc2758d1a804f43f4225827b0b6e13ac075803b01aa012c0138e6081ab00ec87e844b04f616dc275813301de04fc75b81d11c75012e02581c2807703ac87e844b0b6e13ac07a80d51a3600ec02581db03aa38b207ac5b709d6346c87e844b007604fc0ed8e68807700ec075c5b709d634b201dd0fd089609ec2db84eb038600ec07540ef84f616dc2758dba81d7012c6da40e7813e024c01540d581aa076c243405780ae116c02040df88ee435206cce791ce638143dc8e7481ab37740e98db681a700145ed4095803e0242043c087068e0252027c459009e0102068c1191bea11cc6fb40cd88aa1cfc020408f87660482020c04124e22d5a03bc3530ad1017603b871e80830104263805c8083017434f862d0c7217e430882c900ba1a7c0478a9b00820e645b582ad149a2ed474f408f80ba18e4308869f0c5a17e429d808e818303141a282bc800b031c0028090807b00f400f80c10c420e8c14482cb019d030601e839f0a7e168c2c7871f0f8a0644061403d807a02ce16980be807b02cc1a6839f025604a4415871f006a3ba43e28547175a078c01e40b3803e1f7c1124099a1fa36ba047c4670d3502161f2907880fb44cc1f48ba080ef1f145e7801680e70e8c01b407180e202241d0807a80e30e7c1d2807c802f005c01a4067802600d202fc0ad0275016608680a0809f04940968127025e3762023c09f224101162cc85a70ab5004e79c8012805f0d2c1a680ce8027152401780450062011c24e822900e200c41da80130d49011e03883b50a1e) (ReplayFast.packedGroup 5 0xa200dc0ad011e36745bb867d1e6e03ca009c03100f2001c00d80c50efe17e483686290c3a004c01580208037001c000800f04be015403c806520d20534229840100463cdc2038fe90bf200ac2eb8008802f01cc144401580120e8c316862b0bf2184468080030181004e1b686f4800f004c000800f002a4a848cd80070a0e009a00ac0010152003a009c001001e14040b680130136066c14940138002003c280816d0a8e004c00a801b1e6e449c77e8274802b000418d800e802705bc280862101524be402b40038002003c00b8003027607ac3b140038006005c009850880070004007800322a2005c00a8025006601e4010811719f900ce79c806906da09b4056828719ae101406640258002003c00a8f39068a02b4229805b050e053c89385b5019900861818008802f005c1b68002802f000c000800f002a3ce413680171e6e013c04980ad1e8215f407840178002003c0018ee3002a0a1414582490152005c00480a701d9005e0098003050a092405e8001001e000c7718015050a0924039828b0152020c02d80290a7619645e781bb0f96028c36e80ee8007004c000800f00be000c000800f24e200540128017006600ac01081868067005c000800f015200d2010ce791cea021c07b80eb1b7639c4739809f028a174c2a590270801005e1bb8345004a0004007801524e23ce408b895d0ec61874010807f006605341be8f171212031410d8016804b000c000800f002a00941bb81170ec6152c3be81c1004638d420040258002003c79c8015243a000c023825d24e2027408b876300561df406c40038002003c00a8f390afa000c90e85b7022e1d8c18f802480070004007805f06ee15f4000800f000619f40848763004b1df401140038002003c00a857d040e000c01285b70b5e045c4ae87630a9601fc01087af029a0df45bf8f171a0e056c23e821b01f5009605c800d00ad007e02c80ec800349c409580008033071c012834d002a02aa00bc06f00d5005603d812b06b2000600f80910012005c0008015001e031c033834d01ba0e7c29d83f700320d840dd85c5017e194416986131d7201141e84017802a002406183070e3e1f145e78066800300ec0078001003e005400b8089019e01747ac4017801200ec0078001002a030c04680168077007c007804b012e002200ac01f001e00f400a807901ba002404886c3018e000401d8737019217e4059403d8012003c02580c1001e00f40814097803a00c204ac0f501b5023e056828c810b36f407b8dc480ef388c71380871b650106020807701fa03dc6e740419d7637340208ec280ef372c0438ebc807f03f474240398232)) (q (ReplayFast.packedGroup 4 0x2c00485f9017e000c5f192b88007000c03e400780160f1c00340098c5a1a840048001001e004c001801701f2005431686a1000e0d84314862100360044030801901620134072805508a60ffc01c401b8d42001c0018043005d005e000800f0c5a004c3508007002a19941b086290c2246cc3e486cf15ba06148e2801700f2010c06940178002003c31480130c5a1a843088007002a19941b091b315ba06143e487bd2266190408381d70fa21c9c7ac91c5002202fc08182390142039403240158002003c31680130d4218a43088015000e000c3108017017614ec000800f0c5a004c35086290c22000c07c83a3000e48fc00c804d055e010a00bd1b30f9e1f443778727002e010c00e801e802f040c5bd858f005a022a00ac003014a028c05b818d15b9004e05480630a0201c2003c001001e004c00b80e5000e0b541b2827d16ed001e000800f002a004c00b801b000e040c157802b01ca01941da820500060f140138029004a085c010805109a100a6000800f01ca019406b86770ce219f402080e705d2301428481d7048610647e44027815a033402b867d050d006e0728edb00da442c00d4025876a000400780e50006015c0568c05042e069c010c003000204040df80950a1239047228de7010238fa00bc0070206000c00480c1002e) (q (ReplayFast.packedGroup 3 0x433e80068003000c00480150016040c00b879b00020074009800f003e419c00686810b0e15f43268023022a072c0108e1e80470c3c14240219d5203dc74f401f8082073c0428dc08027004c00340018012005c00a81050001007600e80090026390c07b8e46803b000c71840178006001600480228007004c00180130016002400e804900a6005c002401d8026002400b83fe800b040c987800500ed006e01b8087007d0066800862a8023004c00840018c72000200bced50001005627d800080271a7c00040118aca0002007c55d0001002e28280008013140c00040079fe60002001d1a50003000400780070b62) (ReplayFast.packedGroup 1 0x4400a80090006000433e8005000e01d400c4005800a000e000867d0c5a002423f8002800f00dc00d80848007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31548 : (runProg 6 (evenMask 217) (s31548,get4 s31548 0) p31548).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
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
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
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
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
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
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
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
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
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
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h16 h22 h31 h42 h46 h56 h62 h63 h64 h80 h84 h88 h103 h104 h106 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u84 Z2672 84) 120) 124)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s31548 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4051,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z5064,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1761,(R Z6138 u104 104),Z1761,Z1761⟩,⟨(R u120 Z2763 120),(R (R Z7069 u16 16) u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u65 Z130 65),(R Z4324 u22 22),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1029 84),Z5242,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1968,(R (R (R Z6302 u16 16) u80 80) u88 88),Z1968,Z1968⟩,⟨(R u124 (R Z3100 u116 116) 124),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u124 (R Z3100 u116 116) 124),(R u124 (R Z3100 u116 116) 124)⟩⟩,⟨⟨Z302,(R (R Z4650 u42 42) u106 106),Z302,Z302⟩,⟨Z1341,Z5536,Z1341,Z1341⟩,⟨(R u124 Z2278 124),(R Z6452 u88 88),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3505⟩,⟨⟨(R Z510 u106 106),Z4904,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u93 Z1486 93),(R (R Z5972 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2509 113),(R (R Z6606 u104 104) u116 116),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4097,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z724,Z5105,Z724,Z724⟩,⟨Z1819,Z6180,Z1819,Z1819⟩,⟨(R u120 (R u103 Z2823 103) 120),(R (R Z7193 u16 16) u80 80),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨Z180,(R Z4352 u22 22),Z180,Z180⟩,⟨Z1091,Z5280,Z1091,Z1091⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R (R Z6328 u16 16) u80 80) u116 116),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u124 (R u120 Z3308 120) 124),(R (R (R Z7468 u16 16) u80 80) u116 116),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨Z343,(R (R Z4744 u42 42) u106 106),Z343,Z343⟩,⟨Z1369,Z5599,Z1369,Z1369⟩,⟨(R u109 Z2323 109),(R Z6486 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3615⟩,⟨⟨Z543,Z4927,Z543,Z543⟩,⟨(R u29 Z1503 29),Z6018,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2527 49),(R Z6660 u116 116),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4152,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z883,Z5133,Z883,Z883⟩,⟨Z1835,Z6224,Z1835,Z1835⟩,⟨Z2946,(R Z7370 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4442 u42 42) u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1186,(R Z5438 u22 22),Z1186,Z1186⟩,⟨Z2189,Z6368,Z2189,Z2189⟩,⟨Z3357,(R Z7705 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4777 u42 42) u106 106),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1411,Z5657,Z1411,Z1411⟩,⟨(R u109 Z2409 109),(R Z6537 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3665⟩,⟨⟨Z562,Z4968,Z562,Z562⟩,⟨(R u93 Z1591 93),Z6064,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2578 49),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4211,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z955,(R Z5212 u22 22),Z955,Z955⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6264 u104 104),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u124 Z3033 124),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z285,Z4530,Z285,Z285⟩,⟨(R u93 Z1286 93),(R (R (R Z5489 u22 22) u42 42) u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2235,Z6412,Z2235,Z2235⟩,Z3452⟩,⟨⟨Z460,Z4826,Z460,Z460⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5720,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R Z2484 u80 80),(R Z6570 u104 104),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3739⟩,⟨⟨(R Z591 u16 16),Z5002,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6096,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z6863 u116 116),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4065,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z5088 u22 22),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1786 u39 39),(R Z6146 u116 116),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u120 Z2773 120),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z164 u20 20),(R Z4329 u22 22),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R u84 Z1039 84) u116 116),(R (R Z5251 u42 42) u106 106),(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,⟨(R Z1972 u104 104),(R (R Z6308 u16 16) u80 80),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4654 u42 42) u106 106),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1349,(R (R Z5552 u42 42) u106 106),Z1349,Z1349⟩,⟨(R Z2290 u106 106),(R Z6460 u88 88),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3540⟩,⟨⟨Z517,Z4909,Z517,Z517⟩,⟨(R u93 Z1490 93),Z5986,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2513 113),(R Z6614 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4123,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z772 u80 80),Z5110,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1823,Z6192,Z1823,Z1823⟩,⟨(R u120 (R (R (R Z2889 u88 88) u104 104) u116 116) 120),(R (R Z7200 u16 16) u80 80),(R u120 (R (R (R Z2889 u88 88) u104 104) u116 116) 120),(R u120 (R (R (R Z2889 u88 88) u104 104) u116 116) 120)⟩⟩,⟨⟨(R u84 Z184 84),Z4374,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1144 u88 88),(R Z5418 u22 22),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z6340 u16 16) u80 80),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z3318,(R (R (R (R Z7478 u16 16) u64 64) u80 80) u116 116),Z3318,Z3318⟩⟩,⟨⟨Z347,Z4755,Z347,Z347⟩,⟨(R Z1381 u31 31),Z5608,(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u109 Z2328 109),Z6498,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3620⟩,⟨⟨Z547,Z4932,Z547,Z547⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6034,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2531 49),Z6692,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3850⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4163 u42 42) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z920 84),Z5143,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1840,(R (R Z6236 u16 16) u80 80),Z1840,Z1840⟩,⟨(R u124 Z2976 124),(R (R Z7400 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z256,Z4474,Z256,Z256⟩,⟨(R Z1195 u88 88),(R Z5448 u22 22),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2198,(R Z6380 u116 116),Z2198,Z2198⟩,⟨Z3382,(R (R Z7742 u104 104) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4801 u22 22),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1416,(R (R Z5673 u42 42) u106 106),Z1416,Z1416⟩,⟨(R u109 Z2421 109),Z6544,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3690⟩,⟨⟨Z567,Z4974,Z567,Z567⟩,⟨(R (R Z1627 u16 16) u31 31),(R Z6072 u104 104),(R (R Z1627 u16 16) u31 31),(R (R Z1627 u16 16) u31 31)⟩,⟨(R u49 Z2588 49),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4219,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z960 u20 20),(R Z5217 u22 22),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6272 u116 116),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z3051 u127 127),(R (R (R Z7427 u16 16) u80 80) u88 88),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z289,Z4554,Z289,Z289⟩,⟨(R u93 Z1299 93),Z5512,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2239,(R Z6420 u104 104),Z2239,Z2239⟩,Z3460⟩,⟨⟨(R Z483 u42 42),Z4838,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u124 Z1452 124),(R (R Z5754 u42 42) u106 106),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u49 Z2490 49),(R Z6578 u116 116),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3759⟩,⟨⟨Z599,Z5007,Z599,Z599⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6112 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z6934 u16 16) u80 80) u88 88),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4076,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z694 u16 16) u46 46),(R Z5092 u22 22),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u103 Z1796 103),Z6156,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2787,(R (R Z7080 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z172,(R Z4333 u22 22),Z172,Z172⟩,⟨(R u29 Z1057 29),(R (R Z5261 u42 42) u106 106),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1976 u104 104),(R (R Z6313 u16 16) u80 80),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R Z7458 u16 16) u80 80),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z331,Z4733,Z331,Z331⟩,⟨Z1354,(R (R Z5567 u42 42) u106 106),Z1354,Z1354⟩,⟨(R u109 Z2315 109),(R Z6468 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3555⟩,⟨⟨Z524,(R (R Z4914 u42 42) u106 106),Z524,Z524⟩,⟨(R u93 Z1494 93),Z5994,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2517 113),(R Z6630 u116 116),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3814⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4135,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5118,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1827,Z6200,Z1827,Z1827⟩,⟨(R u49 Z2907 49),(R (R Z7297 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z189,Z4386,Z189,Z189⟩,⟨Z1148,(R Z5425 u22 22),Z1148,Z1148⟩,⟨Z2045,Z6350,Z2045,Z2045⟩,⟨Z3326,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3326,Z3326⟩⟩,⟨⟨Z357,(R (R Z4761 u42 42) u106 106),Z357,Z357⟩,⟨Z1401,Z5619,Z1401,Z1401⟩,⟨(R (R Z2381 u106 106) u126 126),Z6508,(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩,Z3641⟩,⟨⟨Z554,(R Z4955 u22 22),Z554,Z554⟩,⟨(R u93 Z1531 93),(R (R Z6044 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2555 113),Z6737,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3855⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4171,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z924 84),(R (R Z5158 u42 42) u106 106),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1859,(R Z6246 u88 88),Z1859,Z1859⟩,⟨(R u63 Z3011 63),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R Z270 u22 22),Z4496,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1199 u88 88),(R Z5458 u22 22),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2210,Z6388,Z2210,Z2210⟩,⟨Z3417,(R Z7776 u116 116),Z3417,Z3417⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z4806 u22 22) u42 42) u106 106),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1440,(R (R Z5688 u42 42) u106 106),Z1440,Z1440⟩,⟨(R (R Z2456 u46 46) u64 64),Z6552,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,Z3699⟩,⟨⟨Z574,(R (R Z4984 u42 42) u106 106),Z574,Z574⟩,⟨(R (R (R Z1631 u16 16) u31 31) u64 64),(R Z6080 u116 116),(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R (R Z1631 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2612 113),(R Z6840 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4229,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z970 84),(R (R Z5228 u42 42) u106 106),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1934,Z6282,Z1934,Z1934⟩,⟨(R u124 Z3084 124),(R (R Z7434 u16 16) u80 80),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z293,(R (R Z4563 u42 42) u106 106),Z293,Z293⟩,⟨Z1311,Z5521,Z1311,Z1311⟩,⟨Z2247,(R Z6428 u116 116),Z2247,Z2247⟩,Z3467⟩,⟨⟨Z496,Z4850,Z496,Z496⟩,⟨(R u84 Z1456 84),(R (R Z5796 u42 42) u106 106),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u49 Z2496 49),Z6586,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3763⟩,⟨⟨Z607,Z5023,Z607,Z607⟩,⟨(R Z1733 u42 42),Z6120,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2708 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4082,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z719 u80 80),(R Z5097 u22 22),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u103 Z1808 103),Z6164,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u120 (R u103 Z2816 103) 120),(R (R Z7173 u16 16) u80 80),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨Z176,(R (R (R Z4342 u22 22) u42 42) u106 106),Z176,Z176⟩,⟨(R u93 Z1077 93),(R (R Z5270 u42 42) u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2020 103),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R (R (R Z7462 u16 16) u80 80) u104 104) u116 116),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u103 Z336 103),Z4738,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1358,Z5589,Z1358,Z1358⟩,⟨(R u109 Z2319 109),(R Z6476 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3589⟩,⟨⟨Z536,Z4923,Z536,Z536⟩,⟨(R u93 Z1498 93),Z6004,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2523 49),Z6644,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3822⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4143,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5128,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1831,(R Z6210 u116 116),Z1831,Z1831⟩,⟨(R u113 Z2933 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4404,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1158,(R Z5433 u22 22),Z1158,Z1158⟩,⟨(R Z2107 u42 42),Z6360,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3339,(R (R Z7637 u88 88) u116 116),Z3339,Z3339⟩⟩,⟨⟨Z365,Z4771,Z365,Z365⟩,⟨Z1407,Z5638,Z1407,Z1407⟩,⟨(R u45 Z2386 45),Z6524,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3647⟩,⟨⟨Z558,(R Z4960 u22 22),Z558,Z558⟩,⟨(R u93 Z1580 93),(R Z6054 u88 88),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2574 u116 116),(R (R (R Z6781 u16 16) u80 80) u88 88),(R Z2574 u116 116),(R Z2574 u116 116)⟩,Z3868⟩⟩,⟨⟨⟨Z88,Z4198,Z88,Z88⟩,⟨Z928,(R Z5208 u22 22),Z928,Z928⟩,⟨(R (R Z1869 u104 104) u116 116),Z6256,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u63 Z3018 63),(R (R Z7416 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z281,(R (R Z4525 u42 42) u106 106),Z281,Z281⟩,⟨Z1254,(R (R (R Z5474 u22 22) u42 42) u106 106),Z1254,Z1254⟩,⟨Z2223,Z6396,Z2223,Z2223⟩,Z3430⟩,⟨⟨(R u65 Z441 65),Z4816,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u84 Z1444 84),Z5711,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6560,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,Z3726⟩,⟨⟨Z581,Z4993,Z581,Z581⟩,⟨(R (R Z1656 u80 80) u88 88),Z6088,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2616 113),Z6849,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3983⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4313 u22 22),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z988,Z5237,Z988,Z988⟩,⟨Z1943,(R (R Z6294 u16 16) u80 80),Z1943,Z1943⟩,⟨(R u124 Z3091 124),(R (R (R Z7438 u16 16) u80 80) u116 116),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z297,(R (R Z4595 u42 42) u106 106),Z297,Z297⟩,⟨Z1323,Z5527,Z1323,Z1323⟩,⟨(R (R Z2266 u42 42) u60 60),Z6436,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,Z3495⟩,⟨⟨Z506,Z4862,Z506,Z506⟩,⟨(R u29 Z1471 29),Z5956,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u49 Z2504 49),Z6596,(R u49 Z2504 49),(R u49 Z2504 49)⟩,Z3769⟩,⟨⟨(R Z614 u80 80),(R Z5058 u22 22),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1754,Z6130,Z1754,Z1754⟩,⟨Z2734,Z6987,Z2734,Z2734⟩,(R (R Z4022 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4053,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z5066 u42 42) u106 106),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1762 u106 106),(R Z6140 u104 104),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u120 Z2764 120),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z141,(R Z4326 u22 22),Z141,Z141⟩,⟨(R (R u84 Z1036 84) u88 88),Z5247,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1969,(R (R (R Z6304 u16 16) u80 80) u88 88),Z1969,Z1969⟩,⟨(R u124 (R Z3102 u116 116) 124),(R (R Z7446 u16 16) u80 80),(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨Z305,(R (R Z4651 u42 42) u106 106),Z305,Z305⟩,⟨Z1342,Z5537,Z1342,Z1342⟩,⟨(R u124 Z2285 124),(R Z6454 u88 88),(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3506⟩,⟨⟨(R Z511 u106 106),(R Z4906 u22 22),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u93 Z1487 93),Z5974,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2510 113),(R (R Z6608 u104 104) u116 116),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4099,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z747 u16 16) u31 31),Z5106,(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨Z1820,Z6182,Z1820,Z1820⟩,⟨(R u120 Z2868 120),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u84 Z181 84),Z4369,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1140,(R (R Z5292 u42 42) u106 106),Z1140,Z1140⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z6330 u16 16) u80 80),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u124 Z3309 124),(R (R Z7472 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u103 Z344 103),Z4746,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1370,(R (R Z5601 u42 42) u106 106),Z1370,Z1370⟩,⟨(R u109 Z2324 109),(R Z6488 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3616⟩,⟨⟨Z544,Z4928,Z544,Z544⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6020,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2528 49),(R Z6668 u116 116),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3845⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4155,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z905 u20 20) u22 22),Z5139,(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨Z1836,Z6228,Z1836,Z1836⟩,⟨(R u62 Z2953 62),(R (R Z7376 u64 64) u104 104),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z244,(R (R Z4443 u42 42) u106 106),Z244,Z244⟩,⟨Z1190,(R Z5443 u22 22),Z1190,Z1190⟩,⟨Z2192,Z6374,Z2192,Z2192⟩,⟨Z3359,(R (R Z7706 u104 104) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R Z378 u16 16),Z4779,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1412,Z5658,Z1412,Z1412⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6538 u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3668⟩,⟨⟨Z563,Z4970,Z563,Z563⟩,⟨(R u93 Z1593 93),Z6066,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2579 49),(R (R Z6786 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4214,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z957 u20 20),(R Z5213 u22 22),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u109 Z1905 109),Z6266,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 Z3034 124),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z286,Z4531,Z286,Z286⟩,⟨(R u93 Z1287 93),(R Z5494 u22 22),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2236,Z6414,Z2236,Z2236⟩,Z3455⟩,⟨⟨Z465,Z4827,Z465,Z465⟩,⟨(R u124 Z1449 124),(R (R Z5732 u42 42) u106 106),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6572 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3741⟩,⟨⟨Z593,Z5003,Z593,Z593⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6106,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R Z6886 u16 16) u80 80),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4068,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z5089 u22 22),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1787 u39 39),(R Z6148 u116 116),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u120 Z2776 120),(R (R Z7075 u16 16) u80 80),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z165 u20 20),(R Z4330 u22 22),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R (R u84 Z1040 84) u88 88) u116 116),Z5252,(R (R (R u84 Z1040 84) u88 88) u116 116),(R (R (R u84 Z1040 84) u88 88) u116 116)⟩,⟨(R Z1973 u104 104),(R (R Z6309 u16 16) u80 80),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z328,(R (R Z4655 u42 42) u106 106),Z328,Z328⟩,⟨Z1350,Z5553,Z1350,Z1350⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R Z6462 u88 88) u104 104),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,Z3545⟩,⟨⟨Z518,Z4910,Z518,Z518⟩,⟨(R u93 Z1491 93),Z5988,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2514 113),(R Z6616 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4124,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z773 u80 80),Z5115,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1824,Z6194,Z1824,Z1824⟩,⟨(R u120 (R (R (R Z2891 u88 88) u104 104) u116 116) 120),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u120 (R (R (R Z2891 u88 88) u104 104) u116 116) 120),(R u120 (R (R (R Z2891 u88 88) u104 104) u116 116) 120)⟩⟩,⟨⟨Z185,Z4377,Z185,Z185⟩,⟨(R Z1145 u88 88),(R Z5419 u22 22),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2029 103),(R (R Z6342 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z3321,(R (R Z7481 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z353,Z4756,Z353,Z353⟩,⟨(R Z1383 u31 31),(R (R Z5610 u42 42) u106 106),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u109 Z2357 109),Z6500,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3633⟩,⟨⟨Z548,(R Z4952 u22 22),Z548,Z548⟩,⟨(R u93 Z1527 93),Z6036,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2532 49),Z6696,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3852⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4165,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z921 84),Z5148,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1846,Z6238,Z1846,Z1846⟩,⟨(R u124 Z2987 124),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z258,(R (R Z4486 u42 42) u106 106),Z258,Z258⟩,⟨(R Z1196 u88 88),(R Z5449 u22 22),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2199,Z6382,Z2199,Z2199⟩,⟨Z3385,(R Z7748 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4802 u22 22),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1419,Z5674,Z1419,Z1419⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6546 u116 116),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3691⟩,⟨⟨Z568,Z4979,Z568,Z568⟩,⟨(R (R Z1628 u31 31) u64 64),Z6074,(R (R Z1628 u31 31) u64 64),(R (R Z1628 u31 31) u64 64)⟩,⟨(R u49 Z2589 49),Z6829,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4225 u42 42) u106 106),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z967 84),Z5222,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1924,Z6276,Z1924,Z1924⟩,⟨(R u124 Z3079 124),(R (R (R (R Z7428 u16 16) u80 80) u88 88) u116 116),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z290,Z4555,Z290,Z290⟩,⟨Z1304,(R (R Z5514 u42 42) u106 106),Z1304,Z1304⟩,⟨Z2240,Z6422,Z2240,Z2240⟩,Z3462⟩,⟨⟨Z486,Z4840,Z486,Z486⟩,⟨(R u84 Z1453 84),Z5755,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u49 Z2492 49),(R Z6580 u116 116),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3760⟩,⟨⟨Z600,Z5012,Z600,Z600⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6114,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2682 49),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4077,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z695 u16 16) u46 46),(R Z5093 u22 22),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u103 Z1797 103),Z6158,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u63 Z2802 63),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u84 Z173 84),(R Z4334 u22 22),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z1065 u22 22),Z5262,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u103 Z2015 103),(R (R Z6314 u16 16) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R Z7459 u16 16) u80 80),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u103 Z333 103),Z4734,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1355,Z5572,Z1355,Z1355⟩,⟨(R u109 Z2316 109),(R (R Z6470 u88 88) u116 116),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3564⟩,⟨⟨Z525,Z4915,Z525,Z525⟩,⟨(R u93 Z1495 93),Z5996,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2519 113),Z6636,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4138,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5121,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1828,(R Z6202 u104 104),Z1828,Z1828⟩,⟨(R u113 Z2921 113),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4393 u42 42) u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1152,(R Z5426 u22 22),Z1152,Z1152⟩,⟨Z2048,Z6352,Z2048,Z2048⟩,⟨Z3328,(R (R Z7486 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z359,Z4763,Z359,Z359⟩,⟨Z1403,Z5620,Z1403,Z1403⟩,⟨Z2382,(R Z6512 u116 116),Z2382,Z2382⟩,Z3642⟩,⟨⟨Z555,(R Z4956 u22 22),Z555,Z555⟩,⟨(R u93 Z1532 93),Z6046,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2556 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3857⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4172,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z925 84),Z5159,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6248 u88 88),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u63 Z3012 63),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R Z272 u22 22),Z4515,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1209,(R Z5459 u22 22),Z1209,Z1209⟩,⟨Z2211,Z6390,Z2211,Z2211⟩,⟨Z3424,(R (R Z7797 u104 104) u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u1 Z408 1),(R Z4807 u22 22),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u84 Z1441 84),Z5693,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R (R Z2457 u16 16) u46 46),Z6554,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,Z3716⟩,⟨⟨Z575,Z4985,Z575,Z575⟩,⟨(R (R Z1653 u80 80) u88 88),Z6082,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2613 113),Z6841,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3976⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4231,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z971 84),Z5229,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1936,Z6284,Z1936,Z1936⟩,⟨(R u124 Z3085 124),(R (R Z7435 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z294,(R (R Z4564 u42 42) u106 106),Z294,Z294⟩,⟨Z1317,Z5522,Z1317,Z1317⟩,⟨Z2249,Z6430,Z2249,Z2249⟩,Z3488⟩,⟨⟨Z497,(R (R Z4852 u42 42) u106 106),Z497,Z497⟩,⟨(R u124 (R u84 Z1457 84) 124),(R (R Z5797 u42 42) u106 106),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u49 Z2497 49),Z6588,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3764⟩,⟨⟨Z611,(R (R Z5036 u42 42) u106 106),Z611,Z611⟩,⟨Z1735,(R Z6122 u88 88),Z1735,Z1735⟩,⟨(R u113 Z2714 113),(R Z6951 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4084,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z720 u80 80),Z5102,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u103 Z1809 103),(R Z6166 u64 64),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u120 Z2817 120),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u84 Z177 84),(R (R (R Z4343 u22 22) u42 42) u106 106),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u93 Z1082 93),Z5271,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2021 103),(R (R Z6321 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R (R Z7465 u16 16) u80 80) u104 104),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z340,Z4740,Z340,Z340⟩,⟨Z1359,(R (R Z5591 u42 42) u106 106),Z1359,Z1359⟩,⟨(R u109 Z2320 109),(R Z6478 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3591⟩,⟨⟨Z539,Z4924,Z539,Z539⟩,⟨(R u93 Z1499 93),(R Z6008 u116 116),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2524 49),Z6648,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4146,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5129,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1832,(R Z6212 u116 116),Z1832,Z1832⟩,⟨(R u113 Z2934 113),(R Z7332 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4424,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1161,(R Z5434 u22 22),Z1161,Z1161⟩,⟨(R u109 Z2121 109),Z6362,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3351,(R Z7689 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z366,Z4773,Z366,Z366⟩,⟨Z1408,Z5653,Z1408,Z1408⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6528,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3649⟩,⟨⟨Z559,(R Z4961 u22 22),Z559,Z559⟩,⟨(R u93 Z1581 93),Z6058,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2575,(R (R Z6782 u16 16) u80 80),Z2575,Z2575⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4203,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z929,(R Z5209 u22 22),Z929,Z929⟩,⟨(R (R Z1870 u104 104) u116 116),Z6258,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R Z3023 u60 60),(R (R Z7419 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z282,(R (R Z4526 u42 42) u106 106),Z282,Z282⟩,⟨(R u29 Z1255 29),(R Z5475 u22 22),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2224,(R Z6402 u88 88),Z2224,Z2224⟩,Z3433⟩,⟨⟨(R u65 Z447 65),(R (R Z4819 u42 42) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1445,Z5712,Z1445,Z1445⟩,⟨Z2467,Z6562,Z2467,Z2467⟩,Z3730⟩,⟨⟨Z585,(R (R Z4995 u42 42) u106 106),Z585,Z585⟩,⟨(R (R Z1657 u80 80) u88 88),Z6090,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2617 113),(R Z6850 u116 116),(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R Z3990 u22 22)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4314 u22 22),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1017 84),Z5238,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1946 u46 46),(R (R Z6296 u16 16) u80 80),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u124 Z3094 124),(R (R Z7440 u16 16) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z298,(R (R Z4596 u42 42) u106 106),Z298,Z298⟩,⟨Z1327,Z5532,Z1327,Z1327⟩,⟨(R u124 Z2274 124),Z6438,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3496⟩,⟨⟨(R Z507 u106 106),(R (R Z4869 u42 42) u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R (R (R u29 Z1483 29) u31 31) u61 61),Z5958,(R (R (R u29 Z1483 29) u31 31) u61 61),(R (R (R u29 Z1483 29) u31 31) u61 61)⟩,⟨(R u49 Z2505 49),(R Z6600 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3771⟩,⟨⟨Z615,Z5059,Z615,Z615⟩,⟨Z1757,Z6132,Z1757,Z1757⟩,⟨(R u62 Z2742 62),(R (R Z7038 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩,(R (R Z4023 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4056,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z5067,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1763 u106 106),Z6142,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2770,(R (R Z7071 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z159,(R Z4327 u22 22),Z159,Z159⟩,⟨(R (R (R u84 Z1037 84) u88 88) u116 116),Z5248,(R (R (R u84 Z1037 84) u88 88) u116 116),(R (R (R u84 Z1037 84) u88 88) u116 116)⟩,⟨Z1970,(R (R Z6305 u16 16) u80 80),Z1970,Z1970⟩,⟨(R u124 (R Z3103 u116 116) 124),(R (R (R Z7447 u16 16) u80 80) u116 116),(R u124 (R Z3103 u116 116) 124),(R u124 (R Z3103 u116 116) 124)⟩⟩,⟨⟨Z308,(R (R Z4652 u42 42) u106 106),Z308,Z308⟩,⟨Z1347,Z5542,Z1347,Z1347⟩,⟨(R u124 Z2287 124),(R Z6456 u88 88),(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3519⟩,⟨⟨Z512,Z4907,Z512,Z512⟩,⟨(R u93 Z1488 93),Z5976,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2511 113),(R Z6610 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4104,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z748 u16 16) u31 31),(R (R Z5108 u42 42) u106 106),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨Z1821,Z6184,Z1821,Z1821⟩,⟨(R u120 (R (R Z2887 u104 104) u116 116) 120),(R (R Z7195 u16 16) u80 80),(R u120 (R (R Z2887 u104 104) u116 116) 120),(R u120 (R (R Z2887 u104 104) u116 116) 120)⟩⟩,⟨⟨Z182,Z4370,Z182,Z182⟩,⟨(R Z1142 u88 88),(R (R Z5293 u42 42) u106 106),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z6334 u16 16) u80 80),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u120 Z3310 120),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4753 u22 22),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1376,Z5602,Z1376,Z1376⟩,⟨(R u109 Z2325 109),Z6494,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3618⟩,⟨⟨Z545,(R (R Z4930 u42 42) u106 106),Z545,Z545⟩,⟨(R u29 Z1506 29),Z6022,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2529 49),Z6676,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4161 u42 42) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z906 u20 20) u22 22),(R (R Z5141 u42 42) u106 106),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1837,(R (R Z6233 u16 16) u80 80),Z1837,Z1837⟩,⟨(R u62 Z2964 62),(R Z7377 u116 116),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z247,Z4470,Z247,Z247⟩,⟨Z1191,(R Z5445 u22 22),Z1191,Z1191⟩,⟨Z2193,Z6376,Z2193,Z2193⟩,⟨Z3373,(R Z7707 u104 104),Z3373,Z3373⟩⟩,⟨⟨Z380,(R Z4799 u22 22),Z380,Z380⟩,⟨Z1413,Z5663,Z1413,Z1413⟩,⟨(R u109 Z2412 109),(R Z6540 u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3672⟩,⟨⟨Z564,(R (R Z4972 u42 42) u106 106),Z564,Z564⟩,⟨(R Z1604 u127 127),Z6068,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2586 49),(R (R (R Z6787 u16 16) u80 80) u116 116),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4215,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z958 u20 20),(R (R (R Z5215 u22 22) u42 42) u106 106),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u109 Z1906 109),Z6268,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u124 Z3035 124),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z287,Z4534,Z287,Z287⟩,⟨(R u93 Z1292 93),Z5509,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2237,Z6416,Z2237,Z2237⟩,Z3456⟩,⟨⟨Z471,(R (R Z4831 u42 42) u106 106),Z471,Z471⟩,⟨(R u84 Z1450 84),(R (R Z5733 u42 42) u106 106),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6574,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3756⟩,⟨⟨Z594,(R (R Z5005 u42 42) u106 106),Z594,Z594⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6108,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z6902 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4072,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z671,(R Z5090 u22 22),Z671,Z671⟩,⟨(R Z1788 u39 39),Z6152,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2779,(R (R (R Z7076 u16 16) u80 80) u116 116),Z2779,Z2779⟩⟩,⟨⟨(R Z166 u20 20),(R Z4331 u22 22),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R (R u84 Z1041 84) u88 88) u116 116),Z5253,(R (R (R u84 Z1041 84) u88 88) u116 116),(R (R (R u84 Z1041 84) u88 88) u116 116)⟩,⟨(R Z1974 u104 104),(R (R Z6310 u16 16) u80 80),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R Z7454 u16 16) u80 80),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z329,(R (R Z4656 u42 42) u106 106),Z329,Z329⟩,⟨Z1351,Z5554,Z1351,Z1351⟩,⟨(R u109 Z2313 109),(R (R Z6464 u88 88) u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3546⟩,⟨⟨Z519,Z4911,Z519,Z519⟩,⟨(R u93 Z1492 93),Z5990,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2515 113),(R Z6620 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3811⟩⟩,⟨⟨⟨Z35,(R Z4130 u22 22),Z35,Z35⟩,⟨(R Z774 u80 80),Z5116,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1825,Z6196,Z1825,Z1825⟩,⟨(R u120 (R (R (R Z2892 u88 88) u104 104) u116 116) 120),(R Z7265 u104 104),(R u120 (R (R (R Z2892 u88 88) u104 104) u116 116) 120),(R u120 (R (R (R Z2892 u88 88) u104 104) u116 116) 120)⟩⟩,⟨⟨(R u84 Z186 84),Z4378,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1146,(R Z5420 u22 22),Z1146,Z1146⟩,⟨Z2041,(R (R Z6344 u16 16) u80 80),Z2041,Z2041⟩,⟨Z3323,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z354,Z4757,Z354,Z354⟩,⟨Z1394,Z5611,Z1394,Z1394⟩,⟨(R u109 Z2359 109),(R Z6502 u104 104),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3635⟩,⟨⟨Z550,(R Z4953 u22 22),Z550,Z550⟩,⟨(R u93 Z1528 93),Z6038,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2553 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3853⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4167,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z922 84),(R (R Z5150 u42 42) u106 106),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1848,Z6240,Z1848,Z1848⟩,⟨(R (R Z2997 u106 106) u126 126),(R (R Z7404 u16 16) u80 80),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨Z262,(R (R Z4487 u42 42) u106 106),Z262,Z262⟩,⟨(R Z1197 u88 88),(R Z5455 u22 22),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2205,Z6384,Z2205,Z2205⟩,⟨Z3395,(R Z7769 u104 104),Z3395,Z3395⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4803 u22 22),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1425,Z5675,Z1425,Z1425⟩,⟨Z2435,(R Z6548 u116 116),Z2435,Z2435⟩,Z3694⟩,⟨⟨Z569,Z4980,Z569,Z569⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z6076,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨(R u49 Z2590 49),(R Z6831 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4226 u42 42) u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z968 84),Z5224,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1927,Z6278,Z1927,Z1927⟩,⟨(R u124 Z3081 124),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z291,Z4556,Z291,Z291⟩,⟨Z1307,Z5515,Z1307,Z1307⟩,⟨Z2241,Z6424,Z2241,Z2241⟩,Z3463⟩,⟨⟨Z488,(R (R Z4842 u42 42) u106 106),Z488,Z488⟩,⟨(R u124 (R u84 Z1454 84) 124),(R (R Z5768 u42 42) u106 106),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u49 Z2493 49),Z6582,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3761⟩,⟨⟨Z605,(R (R Z5014 u42 42) u106 106),Z605,Z605⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6116,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2693 49),(R (R Z6939 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4078,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z715,(R (R (R Z5095 u22 22) u42 42) u106 106),Z715,Z715⟩,⟨(R u103 Z1798 103),Z6160,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u63 Z2805 63),(R Z7099 u104 104),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z174,(R Z4336 u22 22),Z174,Z174⟩,⟨(R u93 Z1070 93),Z5263,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2016 103),(R (R Z6316 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨Z334,(R Z4736 u22 22),Z334,Z334⟩,⟨Z1356,Z5587,Z1356,Z1356⟩,⟨(R u109 Z2317 109),(R (R Z6472 u88 88) u116 116),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3575⟩,⟨⟨Z531,Z4916,Z531,Z531⟩,⟨(R u93 Z1496 93),(R Z5998 u104 104),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2521 113),Z6638,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3820⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4139,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5122,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1829,(R Z6204 u104 104),Z1829,Z1829⟩,⟨(R u113 Z2927 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4401,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1154,(R Z5431 u22 22),Z1154,Z1154⟩,⟨(R (R Z2053 u39 39) u56 56),(R Z6354 u88 88),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z3333,(R (R Z7635 u88 88) u104 104),Z3333,Z3333⟩⟩,⟨⟨Z360,(R Z4769 u22 22),Z360,Z360⟩,⟨Z1404,(R (R Z5632 u42 42) u106 106),Z1404,Z1404⟩,⟨(R u45 Z2383 45),Z6516,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3644⟩,⟨⟨Z556,(R Z4957 u22 22),Z556,Z556⟩,⟨(R u93 Z1534 93),Z6048,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2557 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4195 u22 22),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z926,(R (R Z5172 u42 42) u106 106),Z926,Z926⟩,⟨(R (R Z1867 u104 104) u116 116),Z6252,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u63 Z3016 63),(R (R Z7412 u16 16) u80 80),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z275,Z4518,Z275,Z275⟩,⟨(R (R (R Z1223 u20 20) u22 22) u56 56),(R Z5464 u22 22),(R (R (R Z1223 u20 20) u22 22) u56 56),(R (R (R Z1223 u20 20) u22 22) u56 56)⟩,⟨Z2217,Z6392,Z2217,Z2217⟩,Z3425⟩,⟨⟨(R u65 Z434 65),(R Z4808 u22 22),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1442,Z5708,Z1442,Z1442⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z6556,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,Z3718⟩,⟨⟨Z579,Z4986,Z579,Z579⟩,⟨(R Z1654 u88 88),Z6084,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2614 113),(R Z6842 u116 116),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3979⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4235,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z979,Z5235,Z979,Z979⟩,⟨Z1937,Z6288,Z1937,Z1937⟩,⟨(R u124 Z3088 124),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z295,Z4568,Z295,Z295⟩,⟨Z1321,(R (R Z5525 u42 42) u106 106),Z1321,Z1321⟩,⟨Z2251,Z6432,Z2251,Z2251⟩,Z3489⟩,⟨⟨Z499,Z4854,Z499,Z499⟩,⟨(R u124 Z1458 124),(R (R Z5838 u42 42) u106 106),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u49 Z2500 49),Z6590,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3765⟩,⟨⟨(R Z612 u80 80),(R (R Z5037 u42 42) u106 106),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1736 u42 42),(R Z6124 u88 88),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2720 113),Z6982,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4094 u42 42) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z721 u80 80),Z5103,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1815,(R (R Z6173 u16 16) u80 80),Z1815,Z1815⟩,⟨(R u120 (R u103 Z2819 103) 120),(R (R Z7191 u16 16) u80 80),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨Z178,(R Z4350 u22 22),Z178,Z178⟩,⟨(R u93 Z1083 93),(R (R Z5278 u42 42) u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2022 103),(R (R Z6324 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u63 (R (R Z3237 u31 31) u61 61) 63),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u63 (R (R Z3237 u31 31) u61 61) 63),(R u63 (R (R Z3237 u31 31) u61 61) 63)⟩⟩,⟨⟨(R u103 Z341 103),Z4741,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1360,Z5592,Z1360,Z1360⟩,⟨(R u109 Z2321 109),(R Z6482 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3613⟩,⟨⟨Z541,Z4925,Z541,Z541⟩,⟨Z1500,Z6010,Z1500,Z1500⟩,⟨(R u49 Z2525 49),(R Z6654 u116 116),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4147,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5131 u42 42) u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1833,Z6216,Z1833,Z1833⟩,⟨(R u113 Z2939 113),(R Z7345 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4426,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1167,(R (R (R Z5436 u22 22) u42 42) u106 106),Z1167,Z1167⟩,⟨(R u109 Z2122 109),Z6364,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3352,(R Z7691 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z369,Z4774,Z369,Z369⟩,⟨Z1409,Z5654,Z1409,Z1409⟩,⟨(R u45 Z2395 45),Z6534,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3651⟩,⟨⟨Z560,Z4966,Z560,Z560⟩,⟨(R u93 Z1582 93),Z6060,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2576 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4207,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z934,(R Z5210 u22 22),Z934,Z934⟩,⟨Z1871,Z6260,Z1871,Z1871⟩,⟨(R u124 Z3028 124),(R (R Z7421 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z283,(R (R Z4527 u42 42) u106 106),Z283,Z283⟩,⟨Z1278,(R Z5476 u22 22),Z1278,Z1278⟩,⟨Z2225,(R Z6404 u88 88),Z2225,Z2225⟩,Z3434⟩,⟨⟨Z455,Z4820,Z455,Z455⟩,⟨(R u124 Z1446 124),(R (R Z5718 u42 42) u106 106),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2473,Z6564,Z2473,Z2473⟩,Z3733⟩,⟨⟨(R Z586 u16 16),Z4996,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6092,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R Z2626 u116 116),(R Z6856 u104 104),(R Z2626 u116 116),(R Z2626 u116 116)⟩,(R Z3991 u22 22)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4316 u22 22),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1018 84),(R (R Z5240 u42 42) u106 106),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1957,(R (R Z6298 u16 16) u80 80),Z1957,Z1957⟩,⟨(R u124 Z3097 124),(R (R Z7442 u16 16) u80 80),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z299,Z4597,Z299,Z299⟩,⟨Z1328,Z5533,Z1328,Z1328⟩,⟨(R u124 Z2276 124),Z6440,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3498⟩,⟨⟨(R Z508 u106 106),(R (R Z4883 u42 42) u106 106),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u93 Z1484 93),Z5962,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2506 113),(R Z6602 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3773⟩,⟨⟨(R Z616 u80 80),Z5061,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1759 u106 106),Z6134,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u62 Z2751 62),(R (R Z7053 u16 16) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩,Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4064 u22 22),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z5068,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1765,Z6144,Z1765,Z1765⟩,⟨(R u120 Z2772 120),(R (R Z7073 u16 16) u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z162 u20 20),(R Z4328 u22 22),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R (R u84 Z1038 84) u88 88) u116 116),Z5249,(R (R (R u84 Z1038 84) u88 88) u116 116),(R (R (R u84 Z1038 84) u88 88) u116 116)⟩,⟨(R Z1971 u104 104),(R (R Z6306 u16 16) u80 80),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u124 (R Z3104 u116 116) 124),(R (R Z7451 u16 16) u80 80),(R u124 (R Z3104 u116 116) 124),(R u124 (R Z3104 u116 116) 124)⟩⟩,⟨⟨Z321,(R (R Z4653 u42 42) u106 106),Z321,Z321⟩,⟨Z1348,(R (R Z5544 u42 42) u106 106),Z1348,Z1348⟩,⟨(R u124 Z2288 124),(R Z6458 u88 88),(R u124 Z2288 124),(R u124 Z2288 124)⟩,Z3521⟩,⟨⟨Z513,Z4908,Z513,Z513⟩,⟨(R u93 Z1489 93),Z5978,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2512 113),(R Z6612 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4122,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z771 u80 80),Z5109,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1822,(R Z6188 u88 88),Z1822,Z1822⟩,⟨(R u120 (R (R Z2888 u88 88) u116 116) 120),(R (R (R Z7196 u16 16) u80 80) u116 116),(R u120 (R (R Z2888 u88 88) u116 116) 120),(R u120 (R (R Z2888 u88 88) u116 116) 120)⟩⟩,⟨⟨(R u84 Z183 84),Z4372,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1143 u88 88),Z5298,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z6336 u16 16) u80 80),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z3317,(R (R (R Z7477 u16 16) u80 80) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u103 Z346 103),Z4754,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1380,Z5603,Z1380,Z1380⟩,⟨(R u109 Z2326 109),Z6496,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3619⟩,⟨⟨Z546,Z4931,Z546,Z546⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6030,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2530 49),Z6680,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4162 u42 42) u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z907 u20 20),Z5142,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1838,(R (R Z6234 u16 16) u80 80),Z1838,Z1838⟩,⟨(R (R Z2970 u42 42) u60 60),(R (R Z7387 u64 64) u116 116),(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨Z249,Z4471,Z249,Z249⟩,⟨Z1193,(R (R (R Z5447 u22 22) u42 42) u106 106),Z1193,Z1193⟩,⟨Z2197,(R Z6378 u116 116),Z2197,Z2197⟩,⟨Z3375,(R Z7741 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4800 u22 22),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1414,(R (R Z5665 u42 42) u106 106),Z1414,Z1414⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6542,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3675⟩,⟨⟨Z565,Z4973,Z565,Z565⟩,⟨Z1606,(R Z6070 u104 104),Z1606,Z1606⟩,⟨(R u49 Z2587 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4216,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z959 u20 20),(R Z5216 u22 22),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6270 u116 116),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z3041,(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),Z3041,Z3041⟩⟩,⟨⟨Z288,Z4536,Z288,Z288⟩,⟨(R u93 Z1293 93),Z5510,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2238,(R Z6418 u104 104),Z2238,Z2238⟩,Z3458⟩,⟨⟨Z476,Z4833,Z476,Z476⟩,⟨Z1451,Z5738,Z1451,Z1451⟩,⟨(R (R Z2487 u80 80) u104 104),Z6576,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3758⟩,⟨⟨Z595,Z5006,Z595,Z595⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6110 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6925,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4073,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z693 u16 16) u46 46),(R Z5091 u22 22),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨Z1789,Z6154,Z1789,Z1789⟩,⟨(R Z2785 u126 126),(R (R Z7078 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z167 u20 20),(R Z4332 u22 22),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1042,Z5259,Z1042,Z1042⟩,⟨Z1975,(R (R Z6312 u16 16) u80 80),Z1975,Z1975⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R (R Z7455 u16 16) u80 80) u116 116),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u103 Z330 103),Z4676,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1353,(R (R Z5566 u42 42) u106 106),Z1353,Z1353⟩,⟨(R u109 Z2314 109),(R Z6466 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3547⟩,⟨⟨Z522,Z4912,Z522,Z522⟩,⟨(R u93 Z1493 93),Z5992,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2516 113),(R Z6624 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4132 u22 22),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z776,Z5117,Z776,Z776⟩,⟨Z1826,Z6198,Z1826,Z1826⟩,⟨(R u49 Z2895 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u84 Z187 84),Z4382,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1147 u88 88),(R (R (R Z5424 u22 22) u42 42) u106 106),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2043,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2043,Z2043⟩,⟨Z3325,(R (R Z7484 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z356,Z4758,Z356,Z356⟩,⟨Z1395,(R (R Z5618 u42 42) u106 106),Z1395,Z1395⟩,⟨(R u109 Z2364 109),(R Z6504 u104 104),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3639⟩,⟨⟨Z551,(R Z4954 u22 22),Z551,Z551⟩,⟨(R u93 Z1529 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2554 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4170,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z923 84),Z5151,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1853,Z6242,Z1853,Z1853⟩,⟨Z2999,(R (R Z7409 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z265,Z4495,Z265,Z265⟩,⟨(R Z1198 u88 88),(R (R (R Z5457 u22 22) u42 42) u106 106),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2209,Z6386,Z2209,Z2209⟩,⟨Z3397,(R (R Z7770 u104 104) u116 116),Z3397,Z3397⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z4804 u22 22),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z5687 u42 42) u106 106),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2440,Z6550,Z2440,Z2440⟩,Z3696⟩,⟨⟨Z573,Z4982,Z573,Z573⟩,⟨(R (R (R Z1630 u16 16) u31 31) u64 64),(R Z6078 u116 116),(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R (R Z1630 u16 16) u31 31) u64 64)⟩,⟨(R u49 Z2591 49),(R Z6833 u116 116),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4227 u42 42) u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z969 84),Z5226,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1928,Z6280,Z1928,Z1928⟩,⟨(R u124 Z3082 124),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z292,(R (R Z4562 u42 42) u106 106),Z292,Z292⟩,⟨Z1310,Z5516,Z1310,Z1310⟩,⟨Z2242,(R Z6426 u116 116),Z2242,Z2242⟩,Z3465⟩,⟨⟨Z491,Z4844,Z491,Z491⟩,⟨(R u124 Z1455 124),(R (R Z5769 u42 42) u106 106),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u49 Z2495 49),Z6584,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3762⟩,⟨⟨Z606,(R (R Z5022 u42 42) u106 106),Z606,Z606⟩,⟨Z1712,Z6118,Z1712,Z1712⟩,⟨(R u49 Z2694 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4079,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z718 u80 80),(R Z5096 u22 22),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1800,Z6162,Z1800,Z1800⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z7120 u104 104),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u84 Z175 84),(R (R (R Z4341 u22 22) u42 42) u106 106),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u93 Z1076 93),Z5268,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2019 103),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R (R Z7461 u16 16) u80 80) u104 104),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u103 Z335 103),Z4737,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1357,Z5588,Z1357,Z1357⟩,⟨(R u109 Z2318 109),(R Z6474 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3582⟩,⟨⟨Z533,(R Z4922 u22 22),Z533,Z533⟩,⟨(R u93 Z1497 93),(R Z6000 u104 104),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2522,Z6640,Z2522,Z2522⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4142,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5127,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1830,Z6208,Z1830,Z1830⟩,⟨(R u113 Z2928 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u1 Z207 1),Z4402,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1155,(R Z5432 u22 22),Z1155,Z1155⟩,⟨Z2083,Z6358,Z2083,Z2083⟩,⟨Z3337,(R Z7636 u88 88),Z3337,Z3337⟩⟩,⟨⟨Z363,Z4770,Z363,Z363⟩,⟨Z1406,(R (R Z5633 u42 42) u106 106),Z1406,Z1406⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6520,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3645⟩,⟨⟨Z557,(R (R (R Z4959 u22 22) u42 42) u106 106),Z557,Z557⟩,⟨(R Z1552 u126 126),Z6050,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2558 113),(R Z6771 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3866⟩⟩,⟨⟨⟨Z87,(R Z4196 u22 22),Z87,Z87⟩,⟨Z927,(R (R Z5173 u42 42) u106 106),Z927,Z927⟩,⟨(R Z1868 u116 116),Z6254,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u63 Z3017 63),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨Z276,Z4519,Z276,Z276⟩,⟨(R (R (R Z1224 u20 20) u22 22) u56 56),(R (R (R Z5466 u22 22) u42 42) u106 106),(R (R (R Z1224 u20 20) u22 22) u56 56),(R (R (R Z1224 u20 20) u22 22) u56 56)⟩,⟨Z2220,Z6394,Z2220,Z2220⟩,Z3427⟩,⟨⟨(R u65 Z440 65),Z4814,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u124 Z1443 124),(R (R Z5710 u42 42) u106 106),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6558,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3719⟩,⟨⟨Z580,Z4991,Z580,Z580⟩,⟨(R Z1655 u80 80),Z6086,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2615 113),(R Z6848 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3980⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4236,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z980,Z5236,Z980,Z980⟩,⟨Z1940,(R (R Z6293 u16 16) u80 80),Z1940,Z1940⟩,⟨(R u124 Z3090 124),(R (R Z7437 u16 16) u80 80),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z296,(R (R Z4593 u42 42) u106 106),Z296,Z296⟩,⟨Z1322,Z5526,Z1322,Z1322⟩,⟨Z2260,Z6434,Z2260,Z2260⟩,Z3491⟩,⟨⟨Z502,(R (R Z4861 u42 42) u106 106),Z502,Z502⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5954,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u49 Z2502 49),Z6592,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3767⟩,⟨⟨(R Z613 u80 80),Z5042,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1750,Z6128,Z1750,Z1750⟩,⟨Z2731,(R Z6984 u104 104),Z2731,Z2731⟩,(R (R Z4021 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4095 u42 42) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z722,Z5104,Z722,Z722⟩,⟨Z1818,(R (R Z6176 u16 16) u80 80),Z1818,Z1818⟩,⟨(R u120 Z2820 120),(R (R Z7192 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u84 Z179 84),(R Z4351 u22 22),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u93 Z1088 93),Z5279,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u103 Z2023 103),(R (R (R Z6326 u16 16) u80 80) u116 116),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u124 (R u120 Z3307 120) 124),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨(R u103 Z342 103),Z4742,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1368,Z5593,Z1368,Z1368⟩,⟨(R u109 Z2322 109),(R Z6484 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3614⟩,⟨⟨Z542,Z4926,Z542,Z542⟩,⟨(R u29 Z1501 29),Z6014,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2526 49),(R Z6656 u116 116),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4151,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5132,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1834,Z6220,Z1834,Z1834⟩,⟨Z2942,Z7355,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z232 65),Z4433,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1173 u31 31),(R Z5437 u22 22),(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨(R u109 Z2128 109),Z6366,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3353,Z7692,Z3353,Z3353⟩⟩,⟨⟨Z372,Z4775,Z372,Z372⟩,⟨Z1410,(R (R Z5656 u42 42) u106 106),Z1410,Z1410⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6536,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3656⟩,⟨⟨Z561,Z4967,Z561,Z561⟩,⟨(R u93 Z1590 93),Z6062,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2577 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4210,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z936,(R Z5211 u22 22),Z936,Z936⟩,⟨(R Z1894 u39 39),(R Z6262 u104 104),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u124 Z3029 124),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z284,(R (R Z4528 u42 42) u106 106),Z284,Z284⟩,⟨(R u93 Z1281 93),(R (R (R Z5488 u22 22) u42 42) u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2230,Z6410,Z2230,Z2230⟩,Z3451⟩,⟨⟨Z459,Z4821,Z459,Z459⟩,⟨(R u84 Z1447 84),Z5719,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6569 u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3735⟩,⟨⟨(R Z590 u16 16),Z4997,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6094,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z6857 u104 104) u116 116),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,(R Z3992 u22 22)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4320 u22 22),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1023 84),Z5241,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1967,(R (R Z6300 u16 16) u80 80),Z1967,Z1967⟩,⟨(R u124 (R Z3099 u116 116) 124),(R (R Z7444 u16 16) u80 80),(R u124 (R Z3099 u116 116) 124),(R u124 (R Z3099 u116 116) 124)⟩⟩,⟨⟨Z300,(R (R Z4649 u42 42) u106 106),Z300,Z300⟩,⟨Z1335,(R (R Z5535 u42 42) u106 106),Z1335,Z1335⟩,⟨Z2277,Z6442,Z2277,Z2277⟩,Z3500⟩,⟨⟨(R Z509 u106 106),(R (R Z4884 u42 42) u106 106),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u93 Z1485 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2508 113),(R Z6604 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3774⟩,⟨⟨(R Z617 u80 80),Z5062,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1760 u106 106),Z6136,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2757 u22 22) u56 56),(R Z7060 u104 104),(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩,Z4050⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31548 ok31548)
