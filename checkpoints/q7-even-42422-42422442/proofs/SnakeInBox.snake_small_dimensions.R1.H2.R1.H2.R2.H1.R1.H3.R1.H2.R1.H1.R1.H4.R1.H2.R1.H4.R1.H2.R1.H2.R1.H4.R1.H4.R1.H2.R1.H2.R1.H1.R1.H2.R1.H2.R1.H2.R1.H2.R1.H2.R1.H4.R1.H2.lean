import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s26042 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008913530995081268) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288719405) (lf 8265096208204882935862) (lf 3288719405) (lf 3288719405)) (node (lf 53331750412365) (lf 9002803832771928522790) (lf 53331750412365) (lf 53331750412365)) (lf 16577650871)) (node (node (lf 774698310208405636) (lf 7822194185559232315408) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11437512784544570728486) (lf 8707601867903835865096) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 48934106603545) (lf 1044943977549709368) (lf 48934106603545) (lf 48934106603545)) (lf 3244321)) (node (node (lf 1677893641) (lf 8264925054926368129048) (lf 1677893641) (lf 1677893641)) (node (lf 8389107765) (lf 1044931879968833548) (lf 8389107765) (lf 8389107765)) (lf 843877) (lf 3408215)) (node (node (lf 3825508361) (lf 9298167914032467279916) (lf 3825508361) (lf 3825508361)) (node (lf 14027382921) (lf 1099005862360285204) (lf 14027382921) (lf 14027382921)) (lf 68726792233005) (lf 918841536031588368))) (node (node (node (lf 4630618117) (lf 1135012667535654947) (lf 4630618117) (lf 4630618117)) (node (lf 97318524526737) (lf 9298113881832055013440) (lf 97318524526737) (lf 97318524526737)) (node (lf 7718232147) (lf 1044949473899970598) (lf 7718232147) (lf 7718232147)) (lf 14020088513050675347516)) (node (node (lf 3288473609) (lf 7822230214356251344912) (lf 3288473609) (lf 3288473609)) (node (lf 4362543159) (lf 7674638242969750470664) (lf 4362543159) (lf 4362543159)) (node (lf 14564368537) (lf 8781713129760258621496) (lf 14564368537) (lf 14564368537)) (lf 3522863)) (node (node (lf 972878684850651272) (lf 7527136356769936703512) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362543153) (lf 7969930265536739541004) (lf 4362543153) (lf 4362543153)) (lf 1990819) (lf 3440993)) (node (node (lf 90671650296583557193433100) (lf 8265006131814288850990) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1044953874766020744) (lf 7305703376888051138596) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 7449731119) (lf 783715955561054232))) (node (node (node (lf 4765048839) (lf 123151745400899) (lf 4765048839) (lf 4765048839)) (node (lf 31339638464533) (lf 1008923970718318670) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704738771155) (lf 8781478938181588418608) (lf 134704738771155) (lf 134704738771155)) (lf 17181884654)) (node (node (lf 1466515) (lf 9298023783451228373008) (lf 1466515) (lf 1466515)) (node (lf 106115288719541) (lf 7305793433487435923464) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810525) (lf 1062977069367787600) (lf 1810525) (lf 1810525)) (lf 3473729)) (node (node (lf 1368227) (lf 8265096191712208519192) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 1044925283435839508) (lf 1614019) (lf 1614019)) (lf 16443547813) (lf 3252619)) (node (node (lf 130304812916909) (lf 7084369478396991160372) (lf 130304812916909) (lf 130304812916909)) (node (lf 100344827939109294114947140) (lf 7674728330355460833316) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16577896691) (lf 963853888912908312))) (node (node (node (lf 1400971) (lf 6420151563962208682000) (lf 1400971) (lf 1400971)) (node (lf 134702591025317) (lf 7674476113383164837896) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106587207) (lf 9076734929752535203888) (lf 48934106587207) (lf 48934106587207)) (lf 3547567)) (node (node (lf 810731505810817156) (lf 6420241640352802766872) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1007679) (lf 1153051256106614792) (lf 1007679) (lf 1007679)) (node (lf 16980353229) (lf 140753327947884) (lf 16980353229) (lf 16980353229)) (lf 3457357)) (node (node (lf 56628540203047) (lf 7527091331768779194412) (lf 56628540203047) (lf 56628540203047)) (node (lf 15369543813) (lf 7969822183543728963604) (lf 15369543813) (lf 15369543813)) (lf 16577781927) (lf 3539325)) (node (node (lf 11142328850567662002218) (lf 8265096207105371308084) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 130306960629901) (lf 140753058955300) (lf 130306960629901) (lf 130306960629901)) (lf 139104664330421) (lf 1008913530458210348)))) (node (node (node (node (lf 1597573) (lf 1008913531129298998) (lf 1597573) (lf 1597573)) (node (lf 4362477615) (lf 9298167919530025418806) (lf 4362477615) (lf 4362477615)) (node (lf 5436465169) (lf 7305739406784581795878) (lf 5436465169) (lf 5436465169)) (lf 7986683961)) (node (node (lf 918828891648401540) (lf 6641611572038928285712) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12416639143) (lf 6494001586253917896712) (lf 12416639143) (lf 12416639143)) (node (lf 6510288981) (lf 1044949475107930168) (lf 6510288981) (lf 6510288981)) (lf 3309863)) (node (node (lf 3825410057) (lf 7527082313574408159256) (lf 3825410057) (lf 3825410057)) (node (lf 12953559221) (lf 1153018271025725452) (lf 12953559221) (lf 12953559221)) (lf 1925349) (lf 3539287)) (node (node (lf 11745468587) (lf 810743595673223214) (lf 11745468587) (lf 11745468587)) (node (lf 15638077637) (lf 1153051256911921172) (lf 15638077637) (lf 15638077637)) (lf 139104127590605) (lf 954870333050617872))) (node (node (node (lf 10000343173) (lf 112155421147203) (lf 10000343173) (lf 10000343173)) (node (lf 97318457409680) (lf 954875276826361932) (lf 97318457409680) (lf 97318457409680)) (node (lf 14295916691) (lf 1099005863568244774) (lf 14295916691) (lf 14295916691)) (lf 141304224719085)) (node (node (lf 9731940489) (lf 7084369458605781860368) (lf 9731940489) (lf 9731940489)) (node (lf 466999) (lf 8781442887394336833544) (lf 466999) (lf 466999)) (node (lf 761931) (lf 1044943978355015748) (lf 761931) (lf 761931)) (lf 3359031)) (node (node (lf 204817) (lf 8265006119719660945432) (lf 204817) (lf 204817)) (node (lf 141300197728433) (lf 8707836057283482812428) (lf 141300197728433) (lf 141300197728433)) (lf 7315693637) (lf 3539297)) (node (node (lf 90673421238057828838834188) (lf 7896125293534955274286) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5302214667) (lf 8707655926492527198244) (lf 5302214667) (lf 5302214667)) (lf 131407344877742) (lf 864780748853870616))) (node (node (node (lf 1140924421) (lf 1008922871206674499) (lf 1140924421) (lf 1140924421)) (node (lf 93091568025198314593337380) (lf 9298167936022699835476) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510599237781) (lf 1044942877501194288) (lf 121510599237781) (lf 121510599237781)) (lf 17249050849)) (node (node (lf 5704425491) (lf 8265060158517142978576) (lf 5704425491) (lf 5704425491)) (node (lf 864792845495992472) (lf 8707800026287440527368) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 794717) (lf 140753059315792) (lf 794717) (lf 794717)) (lf 3195205)) (node (node (lf 3557138469) (lf 9298167903037351002136) (lf 3557138469) (lf 3557138469)) (node (lf 1613893) (lf 6789149498030877360148) (lf 1613893) (lf 1613893)) (lf 7449927719) (lf 3424633)) (node (node (lf 130304812884109) (lf 864790089736650804) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306155323595) (lf 1044943976207532068) (lf 130306155323595) (lf 130306155323595)) (lf 16577880243) (lf 1008913529116033048))) (node (node (node (lf 5167489035) (lf 7526956208386795044880) (lf 5167489035) (lf 5167489035)) (node (lf 134702322458773) (lf 6789068426640514777096) (lf 134702322458773) (lf 134702322458773)) (node (lf 12618104422856315822162) (lf 1062977067220303920) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3227913)) (node (node (lf 954862087049461892) (lf 774702704026288152) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11585104751533025017898) (lf 1044916486805815308) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 6376054863) (lf 1153055660864077932) (lf 6376054863) (lf 6376054863)) (lf 3408207)) (node (node (lf 1035927981531652258) (lf 7896071249239915102252) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1630279) (lf 9002839851673342902292) (lf 1630279) (lf 1630279)) (lf 7449976939) (lf 684626312694005776)) (node (node (lf 131403519221931) (lf 7527136373262611120182) (lf 131403519221931) (lf 131403519221931)) (node (lf 8707854109071898132620) (lf 1153051257985663012) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1135041812513849524) (lf 95662746656814)))) (node (node (node (node (lf 1335443) (lf 107215269249088) (lf 1335443) (lf 1335443)) (node (lf 401453) (lf 8265060184905422045248) (lf 401453) (lf 401453)) (node (lf 12396644407632502292496) (lf 8781478932684030279718) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1693418338862694456)) (node (node (lf 11678122122) (lf 7822203192758487072784) (lf 11678122122) (lf 11678122122)) (node (lf 16577388723) (lf 1044926382142177288) (lf 16577388723) (lf 16577388723)) (node (lf 12691792317210438565912) (lf 1044953873154506808) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3457325)) (node (node (lf 10268876937) (lf 8264952076524132401176) (lf 10268876937) (lf 10268876937)) (node (lf 16980091061) (lf 8781478918390379118604) (lf 16980091061) (lf 16980091061)) (lf 1925351) (lf 3391835)) (node (node (lf 15772016811) (lf 9297969756748374245422) (lf 15772016811) (lf 15772016811)) (node (lf 15637979273) (lf 7674593222366639472676) (lf 15637979273) (lf 15637979273)) (lf 1135037413930598604) (lf 1008895936393117712))) (node (node (node (lf 11074117765) (lf 963882476215304259) (lf 11074117765) (lf 11074117765)) (node (lf 1466419) (lf 7896161338824648720460) (lf 1466419) (lf 1466419)) (node (lf 64327403610181) (lf 1153052357631524902) (lf 64327403610181) (lf 64327403610181)) (lf 141304224653501)) (node (node (lf 14027202705) (lf 7896026197850478526480) (lf 14027202705) (lf 14027202705)) (node (lf 4362543157) (lf 7305739390291907379208) (lf 4362543157) (lf 4362543157)) (node (lf 680011) (lf 9076861041537218084932) (lf 680011) (lf 680011)) (lf 3522871)) (node (node (lf 794641) (lf 7896125281440327368728) (lf 794641) (lf 794641)) (node (lf 140750441906360) (lf 1108013061078171660) (lf 140750441906360) (lf 140750441906360)) (lf 15906709733) (lf 3285391)) (node (node (lf 130304007577771) (lf 1008901980485697582) (lf 130304007577771) (lf 130304007577771)) (node (lf 1053954476615417994) (lf 1153018272636338212) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 7315529777) (lf 918841536568459288))) (node (node (node (lf 84122371432581) (lf 1135023667417153620) (lf 84122371432581) (lf 84122371432581)) (node (lf 134702591025331) (lf 1071946879522947108) (lf 134702591025331) (lf 134702591025331)) (node (lf 134704470204565) (lf 1044943977012838448) (lf 134704470204565) (lf 134704470204565)) (lf 141304157438144)) (node (node (lf 5704687637) (lf 1008885487811280912) (lf 5704687637) (lf 5704687637)) (node (lf 105565532897432) (lf 8707836055084459556872) (lf 105565532897432) (lf 105565532897432)) (node (lf 8389369933) (lf 1099005866923688024) (lf 8389369933) (lf 8389369933)) (lf 3162439)) (node (node (lf 810742502000967812) (lf 7822203208151649861676) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 11953868503918561476612) (lf 7674638249566820237332) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 16040927463) (lf 3187075)) (node (node (lf 8707709976289488486540) (lf 9298023803242437673012) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306155323589) (lf 8781587017975575740452) (lf 130306155323589) (lf 130306155323589)) (lf 8389566517) (lf 783720904101576748))) (node (node (node (lf 3020005381) (lf 8264825971336519286800) (lf 3020005381) (lf 3020005381)) (node (lf 9002839869819446395028) (lf 8707529810309797806088) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564384979) (lf 140753059053616) (lf 14564384979) (lf 14564384979)) (lf 3391763)) (node (node (lf 1499289) (lf 9297933715856727310360) (lf 1499289) (lf 1499289)) (node (lf 12617924778) (lf 6789140486433576091660) (lf 12617924778) (lf 12617924778)) (lf 123709890961617) (lf 3539279)) (node (node (lf 3288653861) (lf 8265060173910305767468) (lf 3288653861) (lf 3288653861)) (node (lf 12027736546106338197510) (lf 1153029266679037972) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16040943819) (lf 878296495001272336)) (node (node (lf 11745452199) (lf 7822338321638029361206) (lf 11745452199) (lf 11745452199)) (node (lf 52232238784583) (lf 6789194543922755797030) (lf 52232238784583) (lf 52232238784583)) (lf 2023543) (lf 1008901980485607470)))) (node (node (node (node (lf 872488965) (lf 963877535526600768) (lf 872488965) (lf 872488965)) (node (lf 532529) (lf 1008911876090347584) (lf 532529) (lf 532529)) (node (lf 15101206673) (lf 1044942876830105638) (lf 15101206673) (lf 15101206673)) (lf 1007731)) (node (node (lf 44531361882121) (lf 6715425569931664982032) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737953558581) (lf 1153012773199069192) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101272279) (lf 1071984267011932216) (lf 15101272279) (lf 15101272279)) (lf 3408175)) (node (node (lf 14563877001) (lf 819738700300075032) (lf 14563877001) (lf 14563877001)) (node (lf 4362592303) (lf 8707745985290935238668) (lf 4362592303) (lf 4362592303)) (lf 1990891) (lf 3539291)) (node (node (lf 26941055082509) (lf 7527136368864564609070) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044953874766020804) (lf 9002758795676143108132) (lf 1044953874766020804) (lf 1044953874766020804)) (lf 9298226494919463764140) (lf 1134986279256612880))) (node (node (node (lf 13221798021) (lf 1135019264605519939) (lf 13221798021) (lf 13221798021)) (node (lf 16308936883) (lf 9298122895628379537484) (lf 16308936883) (lf 16308936883)) (node (lf 102762089264516544363790356) (lf 7674674293757002055728) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1153060609204125884)) (node (node (lf 1234031381231861779) (lf 864770298527350800) (lf 1234031381231861779) (lf 1234031381231861779)) (node (lf 4362543129) (lf 8707691939896383438856) (lf 4362543129) (lf 4362543129)) (node (lf 1810643) (lf 1044953874765119568) (lf 1810643) (lf 1810643)) (lf 3350935)) (node (node (lf 1297089473536000016) (lf 963853888912998424) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 565315) (lf 1153051256375050252) (lf 565315) (lf 565315)) (lf 16443613413) (lf 3457393)) (node (node (lf 103915728511141) (lf 9298113871936450363438) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388872717) (lf 8707691955289546227748) (lf 44535388872717) (lf 44535388872717)) (lf 202317522141232) (lf 954852741401444376))) (node (node (node (lf 83572548509828) (lf 1135030262339436640) (lf 83572548509828) (lf 83572548509828)) (node (lf 103916265447589) (lf 972891876976427088) (lf 103916265447589) (lf 103916265447589)) (node (lf 9002984002601856041108) (lf 1044949474571059248) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3416479)) (node (node (lf 99516071190661) (lf 9298113855443775946768) (lf 99516071190661) (lf 99516071190661)) (node (lf 499755) (lf 1099005861554978824) (lf 499755) (lf 499755)) (node (lf 15101305037) (lf 1153051261475323992) (lf 15101305037) (lf 15101305037)) (lf 3293511)) (node (node (lf 8412526040113556504708) (lf 810742496161595436) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14295867589) (lf 9002803822876323872788) (lf 14295867589) (lf 14295867589)) (lf 16577847527) (lf 3416479)) (node (node (lf 61026184060967) (lf 963869282075787316) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306155323533) (lf 1044953871812329508) (lf 130306155323533) (lf 130306155323533)) (lf 139104664576181) (lf 918828892922937388))) (node (node (node (lf 95117487743109) (lf 6715389541134645952528) (lf 95117487743109) (lf 95117487743109)) (node (lf 11437260579666835947558) (lf 6789140484234552836104) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 1108004270019068102) (lf 1153051258790969392) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3440925)) (node (node (lf 1761427) (lf 7527055291976643887128) (lf 1761427) (lf 1761427)) (node (lf 532541) (lf 1044926382410612748) (lf 532541) (lf 532541)) (lf 123709823844560) (lf 3391829)) (node (node (lf 3288653833) (lf 7896161321232462676012) (lf 3288653833) (lf 3288653833)) (node (lf 14564253893) (lf 8707800032884510294036) (lf 14564253893) (lf 14564253893)) (lf 1941613) (lf 864780748316999696)) (node (node (lf 1450033) (lf 954863182198456374) (lf 1450033) (lf 1450033)) (node (lf 12322920481182758551622) (lf 7969786164642314584102) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 16577880279) (lf 864790095440904244))))) (node (node (node (node (node (lf 1138821) (lf 1135006073083625524) (lf 1138821) (lf 1138821)) (node (lf 4362477615) (lf 9298113876334496874550) (lf 4362477615) (lf 4362477615)) (node (lf 5436465229) (lf 9076590809066900946982) (lf 5436465229) (lf 5436465229)) (lf 1112522164304265398)) (node (node (lf 918813498284261508) (lf 7895981161854204739600) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11437512784544503578662) (lf 8781388844198808289288) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510288983) (lf 8707755016679445807160) (lf 6510288983) (lf 6510288983)) (lf 3309861)) (node (node (lf 3825410069) (lf 9297942723055982067736) (lf 3825410069) (lf 3825410069)) (node (lf 499757) (lf 8707655913298387664908) (lf 499757) (lf 499757)) (lf 942181) (lf 3424599)) (node (node (lf 3825606665) (lf 6715425586424339398702) (lf 3825606665) (lf 3825606665)) (node (lf 15638143175) (lf 140753058824212) (lf 15638143175) (lf 15638143175)) (lf 139104127639757) (lf 79170072240144))) (node (node (node (lf 4630683653) (lf 1135012670153392192) (lf 4630683653) (lf 4630683653)) (node (lf 106114751783057) (lf 8265105220901695832128) (lf 106114751783057) (lf 106114751783057)) (node (lf 5839151123) (lf 1153035864956862502) (lf 5839151123) (lf 5839151123)) (lf 14020088513050675216444)) (node (node (lf 5435957257) (lf 7896017190651223769104) (lf 5435957257) (lf 5435957257)) (node (lf 35737953558553) (lf 7969786148149640167432) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101272217) (lf 9076861034940148318264) (lf 15101272217) (lf 15101272217)) (lf 3391797)) (node (node (lf 172045) (lf 864774696573861912) (lf 172045) (lf 172045)) (node (lf 11806208975238779568176) (lf 1044949472155140108) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 8929278100447367282850) (lf 3473761)) (node (node (lf 90673421238059478307651620) (lf 9298023799943902789678) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1044953874766004360) (lf 7674638258362913259556) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 61030076637231) (lf 783709902542848024))) (node (node (node (lf 1122313) (lf 123158389325902) (lf 1122313) (lf 1122313)) (node (lf 64325255864357) (lf 1135030259721961550) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311307530389) (lf 9002839867066505691184) (lf 119311307530389) (lf 119311307530389)) (lf 2097398)) (node (node (lf 1728659) (lf 918813494055895056) (lf 1728659) (lf 1728659)) (node (lf 101717107974297) (lf 7969876220142187741192) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510321749) (lf 1071984268622544976) (lf 6510321749) (lf 6510321749)) (lf 3522881)) (node (node (lf 1400995) (lf 9298113859841822457880) (lf 1400995) (lf 1400995)) (node (lf 1630403) (lf 8707601874500905631764) (lf 1630403) (lf 1630403)) (lf 15369543845) (lf 3309943)) (node (node (lf 130304007577741) (lf 8264961099116549947444) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344237589254090412032012) (lf 1044942876695887908) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16443662547) (lf 963877532842246168))) (node (node (node (lf 1663115) (lf 6641512492847125954576) (lf 1663115) (lf 1663115)) (node (lf 134702591025301) (lf 1044912088490803208) (lf 134702591025301) (lf 134702591025301)) (node (lf 52232775721031) (lf 1044953872617635888) (lf 52232775721031) (lf 52232775721031)) (lf 3383707)) (node (node (lf 954846693886673028) (lf 6641602569237720039448) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 417835) (lf 1153052355618258952) (lf 417835) (lf 417835)) (node (lf 1135030266232471756) (lf 1108019664321953908) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3490125)) (node (node (lf 88859811120685952352403462) (lf 8264961094718503436332) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377247941) (lf 1044936278552281108) (lf 125908377247941) (lf 125908377247941)) (lf 15503777959) (lf 3383707)) (node (node (lf 11142328850567662002214) (lf 8265105214304626065460) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 8707854109071898132676) (lf 8781713118765142343716) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 134705544077493) (lf 1135001675037114412)))) (node (node (node (node (lf 1204363) (lf 918839882200670272) (lf 1204363) (lf 1204363)) (node (lf 3288719377) (lf 918839882334961728) (lf 3288719377) (lf 3288719377)) (node (lf 6510223437) (lf 7674674288259443916838) (lf 6510223437) (lf 6510223437)) (lf 7852466233)) (node (node (lf 1187979) (lf 6715398548333900709904) (lf 1187979) (lf 1187979)) (node (lf 135802102669479) (lf 6789149491433807593480) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287332377) (lf 8781587028970692018232) (lf 53332287332377) (lf 53332287332377)) (lf 3326247)) (node (node (lf 5972893705) (lf 810731501045317656) (lf 5972893705) (lf 5972893705)) (node (lf 12953559213) (lf 7674674273965792755724) (lf 12953559213) (lf 12953559213)) (lf 1990885) (lf 3211609)) (node (node (lf 11611234443) (lf 7822230230848925761582) (lf 11611234443) (lf 11611234443)) (node (lf 14027366537) (lf 1153055654958497812) (lf 14027366537) (lf 14027366537)) (lf 139104127590573) (lf 963859940119330832))) (node (node (node (lf 11074084997) (lf 112163272900684) (lf 11074084997) (lf 11074084997)) (node (lf 864788446912544912) (lf 963882476215320652) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8929188018558074372242) (lf 140753058971686) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 141304224719069)) (node (node (lf 11879456909) (lf 7527091316375616405520) (lf 11879456909) (lf 11879456909)) (node (lf 3825655833) (lf 9002803816279254106120) (lf 3825655833) (lf 3825655833)) (node (lf 1007709) (lf 7969930296323065118788) (lf 1007709) (lf 1007709)) (lf 3424567)) (node (node (lf 532505) (lf 9298023787849274884120) (lf 532505) (lf 532505)) (node (lf 141300197695665) (lf 9002983962463372509196) (lf 141300197695665) (lf 141300197695665)) (lf 7852564549) (lf 3162467)) (node (node (lf 90673421238059478307602444) (lf 8265060175009817395246) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15772262603) (lf 8781442902787499622436) (lf 15772262603) (lf 15772262603)) (lf 7449976913) (lf 864774695835664408))) (node (node (node (lf 1677795333) (lf 1008922877850550356) (lf 1677795333) (lf 1677795333)) (node (lf 93091568025198314593337364) (lf 9298167937122211463254) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704738771141) (lf 8707746005082144538672) (lf 134704738771141) (lf 134704738771141)) (lf 17249050817)) (node (node (lf 3556974613) (lf 9298077826646756917264) (lf 3556974613) (lf 3556974613)) (node (lf 105565532897460) (lf 8781587002582412951560) (lf 105565532897460) (lf 105565532897460)) (node (lf 6241820749) (lf 9076861048134287851600) (lf 6241820749) (lf 6241820749)) (lf 3260741)) (node (node (lf 88255274414894044026257412) (lf 7084333445201925619756) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 55531042086981) (lf 7969741118750436147220) (lf 55531042086981) (lf 55531042086981)) (lf 7986798663) (lf 3449251)) (node (node (lf 6936768500368374268044) (lf 7822284277342989189172) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886871749) (lf 7969930278730879074340) (lf 130305886871749) (lf 130305886871749)) (lf 16309182643) (lf 1134996726496591896))) (node (node (node (lf 3020038157) (lf 684626313432203280) (lf 3020038157) (lf 3020038157)) (node (lf 6936804533563976614036) (lf 7674512142180183867400) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12618104419557713788998) (lf 1071984266475061296) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3260681)) (node (node (lf 954862087250813060) (lf 7822194189957278826520) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1548467) (lf 8707529812508821061644) (lf 1548467) (lf 1548467)) (lf 1843297) (lf 3440975)) (node (node (lf 126455515504802) (lf 8265006130714777223212) (lf 126455515504802) (lf 126455515504802)) (node (lf 56630687948871) (lf 9076626827968315326484) (lf 56630687948871) (lf 56630687948871)) (lf 16040960235) (lf 878285499884830736)) (node (node (lf 11879702695) (lf 864791189248278582) (lf 11879702695) (lf 11879702695)) (node (lf 8707854107422429315212) (lf 9003083054849314373668) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1103514964915290292) (lf 954858784151855150)))) (node (node (node (node (lf 1597587) (lf 954868679756505152) (lf 1597587) (lf 1597587)) (node (lf 4362477613) (lf 9298077853035035983936) (lf 4362477613) (lf 4362477613)) (node (lf 15101206733) (lf 9002839861568947552294) (lf 15101206733) (lf 15101206733)) (lf 206716105588792)) (node (node (lf 1187857) (lf 7895990169053459496976) (lf 1187857) (lf 1187857)) (node (lf 16577388711) (lf 8707610875103090622472) (lf 16577388711) (lf 16577388711)) (node (lf 123709622509781) (lf 9002983986652628320312) (lf 123709622509781) (lf 123709622509781)) (lf 3506477)) (node (node (lf 12416393365) (lf 9297969744653746339864) (lf 12416393365) (lf 12416393365)) (node (lf 16980091053) (lf 9076626823570268815372) (lf 16980091053) (lf 16980091053)) (lf 1990887) (lf 3440987)) (node (node (lf 15771984011) (lf 7084369475098456277038) (lf 15771984011) (lf 15771984011)) (node (lf 15638143185) (lf 7969741127546529169444) (lf 15638143185) (lf 15638143185)) (lf 1135037413930598572) (lf 1008885487811190800))) (node (node (node (lf 13221601413) (lf 1008918473160097859) (lf 13221601413) (lf 13221601413)) (node (lf 3691421747) (lf 8265096220299510841420) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 1153055656166457382) (lf 48933972254741) (lf 48933972254741)) (lf 139104664527037)) (node (node (lf 97316510998665) (lf 8264961079325340647440) (lf 97316510998665) (lf 97316510998665)) (node (lf 3825639449) (lf 7674674271766769500168) (lf 3825639449) (lf 3825639449)) (node (lf 1007699) (lf 1153051260133146692) (lf 1007699) (lf 1007699)) (lf 3359035)) (node (node (lf 794689) (lf 8265060162915189489688) (lf 794689) (lf 794689)) (node (lf 140750441906352) (lf 140753058758668) (lf 140750441906352) (lf 140750441906352)) (lf 16443580645) (lf 3375473)) (node (node (lf 95119232770189) (lf 1135002771931119662) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 7305739405685070168100) (lf 1679437) (lf 1679437)) (lf 202317522370640) (lf 89620398850072))) (node (node (node (lf 9731907717) (lf 1008923970718318659) (lf 9731907717) (lf 9731907717)) (node (lf 99517816152213) (lf 792724802137096230) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834406084) (lf 8707755012281399296048) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3195139)) (node (node (lf 99516071190675) (lf 1134986279256702992) (lf 99516071190675) (lf 99516071190675)) (node (lf 105565532881048) (lf 9002983960264349253640) (lf 105565532881048) (lf 105565532881048)) (node (lf 761933) (lf 1108013066178445400) (lf 761933) (lf 761933)) (lf 3211591)) (node (node (lf 1026919682631049378) (lf 8264925065921484406828) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 11953940561512599404548) (lf 1044931880505704468) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 16577798375) (lf 3219847)) (node (node (lf 8707709974640019669132) (lf 918833285265195060) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724033677) (lf 9002947946860493013028) (lf 114912724033677) (lf 114912724033677)) (lf 7852433461) (lf 810742501865848876))) (node (node (node (lf 5167751181) (lf 9297843639466133225488) (lf 5167751181) (lf 5167751181)) (node (lf 9002857884217955877012) (lf 8781316786604770230280) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16577667287) (lf 8781713125362212110384) (lf 16577667287) (lf 16577667287)) (lf 3424531)) (node (node (lf 1761433) (lf 6641611576436974796824) (lf 1761433) (lf 1761433)) (node (lf 1548349) (lf 7674584201973245181964) (lf 1548349) (lf 1548349)) (lf 141302345474265) (lf 3178833)) (node (node (lf 3825524773) (lf 9298077842039919706156) (lf 3825524773) (lf 3825524773)) (node (lf 12027736550504384708614) (lf 1153030366190682132) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16040943787) (lf 810737552788455440)) (node (node (lf 16040452267) (lf 7896125297933001785398) (lf 16040452267) (lf 16040452267)) (node (lf 61028331806791) (lf 7231916401692590342182) (lf 61028331806791) (lf 61028331806791)) (lf 7986896983) (lf 1008913530592428078)))) (node (node (node (node (lf 1409359877) (lf 1008911880586788928) (lf 1409359877) (lf 1409359877)) (node (lf 401425) (lf 1135012667535769664) (lf 401425) (lf 401425)) (node (lf 123159329734800) (lf 8781532975879558823974) (lf 123159329734800) (lf 123159329734800)) (lf 1007723)) (node (node (lf 3288473613) (lf 7084360451406527102992) (lf 3288473613) (lf 3288473613)) (node (lf 3825655861) (lf 6789194527430081380360) (lf 3825655861) (lf 3825655861)) (node (lf 123709622509721) (lf 1099005864776204344) (lf 123709622509721) (lf 123709622509721)) (lf 3440943)) (node (node (lf 14564139161) (lf 7896026202248525037592) (lf 14564139161) (lf 14564139161)) (node (lf 4228309039) (lf 9076680866765797359628) (lf 4228309039) (lf 4228309039)) (lf 1925315) (lf 3318163)) (node (node (lf 59926672416805) (lf 864786791201767470) (lf 59926672416805) (lf 59926672416805)) (node (lf 972891882010476680) (lf 1153012775078117412) (lf 972891882010476680) (lf 972891882010476680)) (lf 1135037413527748780) (lf 1135014318145765392))) (node (node (node (lf 7231862348606289805445) (lf 1135019269370642508) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8929043885775664726162) (lf 9298167931624653324364) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726248130400632852) (lf 7969822198936891752496) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1153060608667254972)) (node (node (lf 1220755) (lf 7822284257551779889168) (lf 1220755) (lf 1220755)) (node (lf 532537) (lf 8781478916191355863048) (lf 532537) (lf 532537)) (node (lf 1810635) (lf 8707836094666878156880) (lf 1810635) (lf 1810635)) (lf 3375425)) (node (node (lf 303139) (lf 1008889885857792024) (lf 303139) (lf 303139)) (node (lf 581699) (lf 9076897039547911536652) (lf 581699) (lf 581699)) (lf 15906676933) (lf 3482023)) (node (node (lf 97318390243469) (lf 8265105211006091182126) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928820162573) (lf 8781478931584518651940) (lf 59928820162573) (lf 59928820162573)) (lf 202317387923504) (lf 954846689523949592))) (node (node (node (lf 1155211) (lf 1135030259721961539) (lf 1155211) (lf 1155211)) (node (lf 103916265447573) (lf 140751984877656) (lf 103916265447573) (lf 103916265447573)) (node (lf 9003002017000365523092) (lf 8707800048277673082928) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3449251)) (node (node (lf 117108257235077) (lf 8265105194513416765456) (lf 117108257235077) (lf 117108257235077)) (node (lf 1007677) (lf 1108013060809736200) (lf 1007677) (lf 1007677)) (node (lf 16980386013) (lf 1071986469256413292) (lf 16980386013) (lf 16980386013)) (lf 3342663)) (node (node (lf 1368103) (lf 7896017206044386557996) (lf 1368103) (lf 1368103)) (node (lf 15369609413) (lf 1153018271562596372) (lf 15369609413) (lf 15369609413)) (lf 16040911047) (lf 3441021)) (node (node (lf 11142112670088899674150) (lf 1008905279020580916) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 130306960629957) (lf 8707836070477622345764) (lf 130306960629957) (lf 130306960629957)) (lf 134706483601589) (lf 918841537910636588))) (node (node (node (lf 112709673787525) (lf 7084324422609508073488) (lf 112709673787525) (lf 112709673787525)) (node (lf 93696104730989123407855654) (lf 7674584199774221926408) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777753) (lf 1153055656837546032) (lf 1777753) (lf 1777753)) (lf 3473693)) (node (node (lf 1761463) (lf 783709903281045528) (lf 1761463) (lf 1761463)) (node (lf 8389140541) (lf 6789194529629104635916) (lf 8389140541) (lf 8389140541)) (lf 140752589652184) (lf 3424597)) (node (node (lf 3825524745) (lf 8265096202707324796972) (lf 3825524745) (lf 3825524745)) (node (lf 15637995717) (lf 8781587009179482718228) (lf 15637995717) (lf 15637995717)) (lf 8389501005) (lf 864770297789153296)) (node (node (lf 3288719405) (lf 1008906378532208694) (lf 3288719405) (lf 3288719405)) (node (lf 12322920488879407095882) (lf 1044931881713664038) (lf 12322920488879407095882) (lf 12322920488879407095882)) (lf 16577880247) (lf 954862087988478004))))) (node (node (node (node (node (lf 1204357) (lf 864791194952532022) (lf 1204357) (lf 1204357)) (node (lf 3288719377) (lf 8265105215404137693238) (lf 3288719377) (lf 3288719377)) (node (lf 44535523155985) (lf 1153018272770555942) (lf 44535523155985) (lf 44535523155985)) (lf 7986913369)) (node (node (lf 918828891648401546) (lf 8264916043329066860560) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12416639155) (lf 9002749773083725561864) (lf 12416639155) (lf 12416639155)) (node (lf 53332287348761) (lf 8781541992974418231352) (lf 53332287348761) (lf 53332287348761)) (lf 3162407)) (node (node (lf 5972893717) (lf 6715425574329711493144) (lf 5972893717) (lf 5972893717)) (node (lf 8389107757) (lf 9002803818478277361676) (lf 8389107757) (lf 8389107757)) (lf 106994141370981130044981282) (lf 3473751)) (node (node (lf 1400875) (lf 7084360467899201519662) (lf 1400875) (lf 1400875)) (node (lf 14564253833) (lf 9003074038853966594068) (lf 14564253833) (lf 14564253833)) (lf 139104127639725) (lf 107212048023568))) (node (node (node (lf 4630814725) (lf 1135012667535679552) (lf 4630814725) (lf 4630814725)) (node (lf 106114751766673) (lf 9298122889031309770816) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430150867) (lf 1044953871946547238) (lf 14430150867) (lf 14430150867)) (lf 14020088513050138345532)) (node (node (lf 44533509398537) (lf 8264952072126085890064) (lf 44533509398537) (lf 44533509398537)) (node (lf 4362543159) (lf 1044931879700398088) (lf 4362543159) (lf 4362543159)) (node (lf 1008925627905638552) (lf 1153051259327840312) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3424565)) (node (node (lf 761877) (lf 7822284261949826400280) (lf 761877) (lf 761877)) (node (lf 106115557171377) (lf 8707800028486463782924) (lf 106115557171377) (lf 106115557171377)) (lf 1876069) (lf 3490145)) (node (node (lf 90673421184014633310388236) (lf 918829986730311726) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1663051) (lf 7969786163542802956324) (lf 1663051) (lf 1663051)) (lf 16040943791) (lf 810737553325326360))) (node (node (node (lf 1140924423) (lf 138546787237955) (lf 1140924423) (lf 1140924423)) (node (lf 64325255864341) (lf 8265105231896812109908) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470319301) (lf 9076626843361478115376) (lf 134704470319301) (lf 134704470319301)) (lf 2097390)) (node (node (lf 14161436819) (lf 7822338300747308433424) (lf 14161436819) (lf 14161436819)) (node (lf 106115288719513) (lf 9076680864566774104072) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510321741) (lf 1099005866386817104) (lf 6510321741) (lf 6510321741)) (lf 3547567)) (node (node (lf 1466531) (lf 8265105198911463276568) (lf 1466531) (lf 1466531)) (node (lf 1663171) (lf 8781388850795878055956) (lf 1663171) (lf 1663171)) (lf 1892455) (lf 3375481)) (node (node (lf 130304812884133) (lf 9297978767246163886132) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114947084) (lf 8781532974780047196196) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16443662515) (lf 1008895936929988632))) (node (node (node (lf 1155085) (lf 6715299469142098378768) (lf 1155085) (lf 1155085)) (node (lf 103915996881045) (lf 8707493781512778776584) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426915254343) (lf 8707836077074692112432) (lf 65426915254343) (lf 65426915254343)) (lf 3178761)) (node (node (lf 954862087250813074) (lf 7084324427007554584600) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1007667) (lf 6493920523659648335884) (lf 1007667) (lf 1007667)) (node (lf 6510338135) (lf 9076870070726705397868) (lf 6510338135) (lf 6510338135)) (lf 3539277)) (node (node (lf 127005875364007) (lf 7527136367765052981292) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111747289221) (lf 8707691946493453205524) (lf 117111747289221) (lf 117111747289221)) (lf 15638249700) (lf 123158389325859)) (node (node (lf 97318524510375) (lf 9298122882434240004148) (lf 97318524510375) (lf 97318524510375)) (node (lf 8117504253868195217548) (lf 9003074047650059616292) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1135041812513980628) (lf 1135014320024813612)))) (node (node (node (node (lf 1335435) (lf 918841539252813888) (lf 1335435) (lf 1335435)) (node (lf 4362477613) (lf 7822338327135587500096) (lf 4362477613) (lf 4362477613)) (node (lf 5436448785) (lf 1044936279760240678) (lf 5436448785) (lf 5436448785)) (lf 206716105818200)) (node (node (lf 1433745) (lf 7084333429808762830864) (lf 1433745) (lf 1433745)) (node (lf 16577405111) (lf 7674593206973476683784) (lf 16577405111) (lf 16577405111)) (node (lf 5973385241) (lf 9002947957855609290808) (lf 5973385241) (lf 5973385241)) (lf 3375405)) (node (node (lf 5973155865) (lf 7822230218754297856024) (lf 5973155865) (lf 5973155865)) (node (lf 16980123837) (lf 1044936278015410188) (lf 16980123837) (lf 16980123837)) (lf 1876163) (lf 3277145)) (node (node (lf 15772000427) (lf 7896017207143898185774) (lf 15772000427) (lf 15772000427)) (node (lf 15638143173) (lf 6494001601647080685604) (lf 15638143173) (lf 15638143173)) (lf 130307497500845) (lf 963849490866397200))) (node (node (node (lf 13221568645) (lf 954875276826345539) (lf 13221568645) (lf 13221568645)) (node (lf 105564995960976) (lf 1008918473160114252) (lf 105564995960976) (lf 105564995960976)) (node (lf 1744981) (lf 9076861025044543668262) (lf 1744981) (lf 1744981)) (lf 141304224719037)) (node (node (lf 11879456905) (lf 819734302253563920) (lf 11879456905) (lf 11879456905)) (node (lf 4362543157) (lf 9076590792574226530312) (lf 4362543157) (lf 4362543157)) (node (lf 778315) (lf 1153035866970128452) (lf 778315) (lf 778315)) (lf 3473719)) (node (node (lf 794649) (lf 918817892102406168) (lf 794649) (lf 794649)) (node (lf 106115490054320) (lf 9076770938758344933388) (lf 106115490054320) (lf 106115490054320)) (lf 7852564517) (lf 3195235)) (node (node (lf 97318390292645) (lf 9298077843139431333934) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980235) (lf 9002803831672416895012) (lf 13758980235) (lf 13758980235)) (lf 7449976881) (lf 878307490654584856))) (node (node (node (lf 1677860873) (lf 1135023665269669972) (lf 1677860873) (lf 1677860873)) (node (lf 101716973740197) (lf 1107962482402443276) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704738771093) (lf 8781532981377116962864) (lf 134704738771093) (lf 134704738771093)) (lf 17248821441)) (node (node (lf 5704458261) (lf 954842291477528592) (lf 5704458261) (lf 5704458261)) (node (lf 864792845495992472) (lf 1153035862943596552) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 8389369941) (lf 1153051260938453072) (lf 8389369941) (lf 8389369941)) (lf 3293509)) (node (node (lf 99517413499013) (lf 7527055302971760164908) (lf 99517413499013) (lf 99517413499013)) (node (lf 46734412128261) (lf 1044926382947483668) (lf 46734412128261) (lf 46734412128261)) (lf 7986798631) (lf 3506553)) (node (node (lf 8707709976289488486564) (lf 7896071253637961613364) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 112713566560397) (lf 1044949473765752868) (lf 112713566560397) (lf 112713566560397)) (lf 2007157) (lf 1134990677303123992))) (node (node (node (lf 5167521805) (lf 7822104113566684741648) (lf 5167521805) (lf 5167521805)) (node (lf 9002857885867424759972) (lf 7969660047360073564168) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104422856248672326) (lf 1099005864239333424) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3293449)) (node (node (lf 1253523) (lf 7895981166252251250712) (lf 1253523) (lf 1253523)) (node (lf 1548459) (lf 1153002877862707212) (lf 1548459) (lf 1548459)) (lf 6510288977) (lf 3457359)) (node (node (lf 126456052375714) (lf 7822338316140471222316) (lf 126456052375714) (lf 126456052375714)) (node (lf 47834057990151) (lf 1153022669609173012) (lf 47834057990151) (lf 47834057990151)) (lf 15906726091) (lf 774708755769425936)) (node (node (lf 131403519221927) (lf 8265006136212335362102) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854109071898083468) (lf 1153052357497307172) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 9298262528114529304756) (lf 963865983540813870)))) (node (node (node (node (lf 873787397950750852) (lf 954870336271843392) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 3288702993) (lf 954868679756595264) (lf 3288702993) (lf 3288702993)) (node (lf 14027432081) (lf 9076626837863919976486) (lf 14027432081) (lf 14027432081)) (lf 206715971371064)) (node (node (lf 1140957193) (lf 8264925050528321617936) (lf 1140957193) (lf 1140957193)) (node (lf 1107986675685277862) (lf 8781397851398063046664) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 14564384981) (lf 9076770962947600744504) (lf 14564384981) (lf 14564384981)) (lf 3522861)) (node (node (lf 14563877013) (lf 7084369463003828371480) (lf 14563877013) (lf 14563877013)) (node (lf 1135012671898681516) (lf 7969876222341210996748) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 1892547) (lf 3473755)) (node (node (lf 8633859947400709554314) (lf 8264961095818015064110) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15638077577) (lf 1044926384021225508) (lf 15638077577) (lf 15638077577)) (lf 1067481769849749676) (lf 1008913528579162128))) (node (node (node (lf 11074183301) (lf 1008918479804039244) (lf 11074183301) (lf 11074183301)) (node (lf 12282405043) (lf 9298113888429124780108) (lf 12282405043) (lf 12282405043)) (node (lf 64327135043605) (lf 7231952435987167510576) (lf 64327135043605) (lf 64327135043605)) (lf 1153060609204256988)) (node (node (lf 114910844559501) (lf 9297978747454954586128) (lf 114910844559501) (lf 114910844559501)) (node (lf 466997) (lf 7969822176946659196936) (lf 466997) (lf 466997)) (node (lf 1007691) (lf 1153040265150922822) (lf 1007691) (lf 1007691)) (lf 3391803)) (node (node (lf 6509764625) (lf 9298077831044803428376) (lf 6509764625) (lf 6509764625)) (node (lf 140750441873584) (lf 9003074034455920082956) (lf 140750441873584) (lf 140750441873584)) (lf 15638241477) (lf 3408241)) (node (node (lf 130303739125925) (lf 7896161322331974303790) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551710789) (lf 7674674287159932289060) (lf 59928551710789) (lf 59928551710789)) (lf 202317522370608) (lf 83568118751256))) (node (node (node (lf 10268778629) (lf 1008923977362178134) (lf 10268778629) (lf 10268778629)) (node (lf 134702322573477) (lf 127554489901094) (lf 134702322573477) (lf 134702322573477)) (node (lf 8117540287063797563540) (lf 8781541988576371720240) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3219847)) (node (node (lf 117108257235091) (lf 7896161305839299887120) (lf 117108257235091) (lf 117108257235091)) (node (lf 516157) (lf 1062977064535949320) (lf 516157) (lf 516157)) (node (lf 1024093) (lf 140753059381336) (lf 1024093) (lf 1024093)) (lf 3227975)) (node (node (lf 1026915284114751620) (lf 9297942734051098345516) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 11953940565910645915652) (lf 8707655917696434176020) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 15638257863) (lf 3375485)) (node (node (lf 8707709976289488437388) (lf 8265060178308352278580) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306960662733) (lf 9076734923155465437220) (lf 130306960662733) (lf 130306960662733)) (lf 68727329169461) (lf 864785697394393132))) (node (node (node (lf 95117487743115) (lf 6420241635954756255760) (lf 95117487743115) (lf 95117487743115)) (node (lf 9002857885867424645268) (lf 6125057697579801018376) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16577650899) (lf 9003074054247129382960) (lf 16577650899) (lf 16577650899)) (lf 3408153)) (node (node (lf 14429905049) (lf 6715398552731947221016) (lf 14429905049) (lf 14429905049)) (node (lf 4362575925) (lf 7969732107153134878732) (lf 4362575925) (lf 4362575925)) (lf 141302345474257) (lf 3244369)) (node (node (lf 2617548809) (lf 963864884029276204) (lf 2617548809) (lf 2617548809)) (node (lf 126458200121538) (lf 7969930269934786052116) (lf 126458200121538) (lf 126458200121538)) (lf 15772246187) (lf 819744752043212816)) (node (node (lf 16040452263) (lf 8265060179407863906358) (lf 16040452263) (lf 16040452263)) (node (lf 61028197556295) (lf 7305703377987562766374) (lf 61028197556295) (lf 61028197556295)) (lf 7986667575) (lf 1135002771931029550)))) (node (node (node (node (lf 2483101701) (lf 1008911876090257472) (lf 2483101701) (lf 2483101701)) (node (lf 4362477585) (lf 7896161332227578953792) (lf 4362477585) (lf 4362477585)) (node (lf 1728595) (lf 1044943976341749798) (lf 1728595) (lf 1728595)) (lf 2072701)) (node (node (lf 5435957261) (lf 7527082309176361648144) (lf 5435957261) (lf 5435957261)) (node (lf 31339772813337) (lf 7231916385199915925512) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101272277) (lf 1108013064030961720) (lf 15101272277) (lf 15101272277)) (lf 3457327)) (node (node (lf 101715094446217) (lf 8264961083723387158552) (lf 101715094446217) (lf 101715094446217)) (node (lf 1581121) (lf 1153029266142167052) (lf 1581121) (lf 1581121)) (lf 1925283) (lf 3375457)) (node (node (lf 59926672416781) (lf 7822284274044454305838) (lf 59926672416781) (lf 59926672416781)) (node (lf 1044949476048404616) (lf 6789194542823244169252) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 1957999) (lf 774708756306296856))) (node (node (node (lf 2617319431) (lf 116553870327875) (lf 2617319431) (lf 2617319431)) (node (lf 1482805) (lf 1008922871206674510) (lf 1482805) (lf 1482805)) (node (lf 102762974726246480931749908) (lf 1044936280431329328) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1139544861982818492)) (node (node (lf 12013707411) (lf 7896071233846752313360) (lf 12013707411) (lf 12013707411)) (node (lf 4362543129) (lf 9076626821371245559816) (lf 4362543129) (lf 4362543129)) (node (lf 1728715) (lf 8781623070961850581072) (lf 1728715) (lf 1728715)) (lf 3408193)) (node (node (lf 319523) (lf 1134990677303214104) (lf 319523) (lf 319523)) (node (lf 614467) (lf 6493992585651732906004) (lf 614467) (lf 614467)) (lf 15906676901) (lf 3506545)) (node (node (lf 130304007577765) (lf 9298122879135705120814) (lf 130304007577765) (lf 130304007577765)) (node (lf 59929625468997) (lf 9002839860469435924516) (lf 59929625468997) (lf 59929625468997)) (lf 1990771) (lf 954870333587488792))) (node (node (node (lf 11476770955) (lf 1135030264486920288) (lf 11476770955) (lf 11476770955)) (node (lf 134702859493557) (lf 6493884492663606050824) (lf 134702859493557) (lf 134702859493557)) (node (lf 9003002018649834291348) (lf 8781587024572645507120) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3482023)) (node (node (lf 117110136316053) (lf 9298122862643030704144) (lf 117110136316053) (lf 117110136316053)) (node (lf 516147) (lf 140753058725896) (lf 516147) (lf 516147)) (node (lf 14832804045) (lf 1099008067020685420) (lf 14832804045) (lf 14832804045)) (lf 3375437)) (node (node (lf 3691372583) (lf 8264952087519248678956) (lf 3691372583) (lf 3691372583)) (node (lf 13758931077) (lf 7231952420594004721684) (lf 13758931077) (lf 13758931077)) (lf 16040911015) (lf 3473789)) (node (node (lf 91277957943850287122169894) (lf 1135006070466002996) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121509793800333) (lf 1062977066414997540) (lf 121509793800333) (lf 121509793800333)) (lf 139104664461525) (lf 954870334929666092))) (node (node (node (lf 112711552868493) (lf 7527046280379342618640) (lf 112711552868493) (lf 112711552868493)) (node (lf 11437512784544570728498) (lf 7969732104954111623176) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 53332287348821) (lf 9076680890955053170744) (lf 53332287348821) (lf 53332287348821)) (lf 3490077)) (node (node (lf 117659959230610) (lf 7822203197156533583896) (lf 117659959230610) (lf 117659959230610)) (node (lf 4094074925) (lf 7674638245168773726220) (lf 4094074925) (lf 4094074925)) (lf 140752589652176) (lf 3539285)) (node (node (lf 3825606693) (lf 8265105209906579554348) (lf 3825606693) (lf 3825606693)) (node (lf 13356277897) (lf 1153035863748902932) (lf 13356277897) (lf 13356277897)) (lf 8389500973) (lf 878307490117713936)) (node (node (lf 35737416622125) (lf 1135007169977630774) (lf 35737416622125) (lf 35737416622125)) (node (lf 12322920488879339946054) (lf 8707655927592038826022) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 16577781975) (lf 954870335466537012))))) (node (node (node (node (node (lf 1335429) (lf 1008906378532118582) (lf 1335429) (lf 1335429)) (node (lf 401455) (lf 9298122883533751631926) (lf 401455) (lf 401455)) (node (lf 6510223439) (lf 7231952430489609371686) (lf 6510223439) (lf 6510223439)) (lf 7986913337)) (node (node (lf 918828891447050372) (lf 9297933711458680799248) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135802102669491) (lf 1153011673687425032) (lf 135802102669491) (lf 135802102669491)) (node (lf 5973401625) (lf 9076689898154307928120) (lf 5973401625) (lf 5973401625)) (lf 3211559)) (node (node (lf 48929945329673) (lf 7084360455804573614104) (lf 48929945329673) (lf 48929945329673)) (node (lf 1024061) (lf 9076590794773249785868) (lf 1024061) (lf 1024061)) (lf 1892581) (lf 3490135)) (node (node (lf 3154485291) (lf 7527082325669036064814) (lf 3154485291) (lf 3154485291)) (node (lf 15637995657) (lf 9076861015148939018260) (lf 15637995657) (lf 15637995657)) (lf 130307900154029) (lf 954842291477438480))) (node (node (node (lf 9463472261) (lf 1135014321366990912) (lf 9463472261) (lf 9463472261)) (node (lf 105564995961004) (lf 9298167925027583557696) (lf 105564995961004) (lf 105564995961004)) (node (lf 16309199059) (lf 1062977066549215270) (lf 16309199059) (lf 16309199059)) (lf 114852565098911132447113276)) (node (node (lf 5436219409) (lf 9297969740255699828752) (lf 5436219409) (lf 5436219409)) (node (lf 3825655833) (lf 8707655911099364409352) (lf 3825655833) (lf 3825655833)) (node (lf 778333) (lf 9076897063737167347768) (lf 778333) (lf 778333)) (lf 3522869)) (node (node (lf 1279072875734794252) (lf 7896071238244798824472) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 141300197728441) (lf 1153035863212032012) (lf 141300197728441) (lf 141300197728441)) (lf 7852630117) (lf 3514795)) (node (node (lf 90673421238059478307651596) (lf 7822338317239982850094) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5302231115) (lf 1044931881579446308) (lf 5302231115) (lf 5302231115)) (lf 16040911023) (lf 819744752580083736))) (node (node (node (lf 1677795335) (lf 963886874261880899) (lf 1677795335) (lf 1677795335)) (node (lf 93089501971846011145191444) (lf 9298122900026426048596) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134705007239381) (lf 1153022671488221232) (lf 134705007239381) (lf 134705007239381)) (lf 2015470)) (node (node (lf 1220629) (lf 7896125277042280857616) (lf 1220629) (lf 1220629)) (node (lf 106115288703129) (lf 1044949471886704648) (lf 106115288703129) (lf 106115288703129)) (node (lf 8389402717) (lf 1108013065641574480) (lf 8389402717) (lf 8389402717)) (lf 3178821)) (node (node (lf 1351717) (lf 9298122867041077215256) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 6494001592850987663380) (lf 1728707) (lf 1728707)) (lf 7449927751) (lf 3408249)) (node (node (lf 130303739076749) (lf 7527136372163099492404) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082885) (lf 7674737337554715590692) (lf 114912724082885) (lf 114912724082885)) (lf 16577880275) (lf 1008889885857701912))) (node (node (node (lf 3020005387) (lf 7084234350616960499728) (lf 3020005387) (lf 3020005387)) (node (lf 134702859460757) (lf 6493920521460625080328) (lf 134702859460757) (lf 134702859460757)) (node (lf 12617996333166656897094) (lf 1153040263674527792) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 3211529)) (node (node (lf 7822230218758660702340) (lf 7527046284777389129752) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1007659) (lf 6789068428839538032652) (lf 1007659) (lf 1007659)) (node (lf 6510338127) (lf 9076897092324469669996) (lf 6510338127) (lf 6510338127)) (lf 3359055)) (node (node (lf 100067236438178) (lf 7822284272944942678060) (lf 100067236438178) (lf 100067236438178)) (node (lf 8412670172895966150788) (lf 8781478922788425629716) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1925227) (lf 734170311808974864)) (node (node (lf 11879702699) (lf 9298167918430513791028) (lf 11879702699) (lf 11879702699)) (node (lf 8707800064226900869260) (lf 9076861023945032040484) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1135041812513980596) (lf 864786796906020910)))) (node (node (node (node (lf 1597579) (lf 105558351306816) (lf 1597579) (lf 1597579)) (node (lf 3288702993) (lf 7896125303430559924288) (lf 3288702993) (lf 3288702993)) (node (lf 6510223377) (lf 8707691956389057855526) (lf 6510223377) (lf 6510223377)) (lf 206716105818168)) (node (node (lf 1433739) (lf 7527055287578597376016) (lf 1433739) (lf 1433739)) (node (lf 12282388647) (lf 7969741112153366380552) (lf 12282388647) (lf 12282388647)) (node (lf 6510288921) (lf 9076734934150581715000) (lf 6510288921) (lf 6510288921)) (lf 3391789)) (node (node (lf 10330573028832560971784) (lf 7896017195049270280216) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12685058221) (lf 8707691942095406694412) (lf 12685058221) (lf 12685058221)) (lf 1876131) (lf 3359067)) (node (node (lf 11745452171) (lf 8264952088618760306734) (lf 11745452171) (lf 11745452171)) (node (lf 14564237449) (lf 6789149506826970382372) (lf 14564237449) (lf 14564237449)) (lf 139104127393965) (lf 963877532305375248))) (node (node (node (lf 10000375941) (lf 954875284275494988) (lf 10000375941) (lf 10000375941)) (node (lf 105564995944592) (lf 1135019264605536332) (lf 105564995944592) (lf 105564995944592)) (node (lf 64327135158341) (lf 1153051258119880742) (lf 64327135158341) (lf 64327135158341)) (lf 141304224653533)) (node (node (lf 14026940553) (lf 7822239221555506102288) (lf 14026940553) (lf 14026940553)) (node (lf 35737953542169) (lf 1153018270757289992) (lf 35737953542169) (lf 35737953542169)) (node (lf 1007711) (lf 8707836088069808390212) (lf 1007711) (lf 1007711)) (lf 3506487)) (node (node (lf 532497) (lf 7822338305145354944536) (lf 532497) (lf 532497)) (node (lf 1153027620096901296) (lf 1062977064804384780) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 6778560549) (lf 3309923)) (node (node (lf 97318390292621) (lf 954858784151945262) (lf 97318390292621) (lf 97318390292621)) (node (lf 15772246155) (lf 9076590807967389319204) (lf 15772246155) (lf 15772246155)) (lf 7449747505) (lf 918817891968114712))) (node (node (node (lf 9739988966106397196292) (lf 1135023662652096579) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 101716973740181) (lf 140747421474836) (lf 101716973740181) (lf 101716973740181)) (node (lf 134705007206597) (lf 7674737344151785357360) (lf 134705007206597) (lf 134705007206597)) (lf 141304224555201)) (node (node (lf 46732801155093) (lf 963849490866487312) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717040857240) (lf 1044953869933281288) (lf 101717040857240) (lf 101717040857240)) (node (lf 761941) (lf 1153055658985029712) (lf 761941) (lf 761941)) (lf 3342661)) (node (node (lf 125906229436549) (lf 783720898397323308) (lf 125906229436549) (lf 125906229436549)) (node (lf 11953940565911115702338) (lf 6789194534027151147028) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 6912794663) (lf 3539321)) (node (node (lf 8707655931444491223180) (lf 8265006135112823734324) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886871693) (lf 8707800041680603316260) (lf 130305886871693) (lf 130305886871693)) (lf 8389566549) (lf 1135014318682636312))) (node (node (node (lf 42334217707533) (lf 7895891089861657165840) (lf 42334217707533) (lf 42334217707533)) (node (lf 9002857885867424759956) (lf 1044916486537379848) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415315) (lf 1108013063494090800) (lf 135804250415315) (lf 135804250415315)) (lf 3326217)) (node (node (lf 14429659283) (lf 8264916047727113371672) (lf 14429659283) (lf 14429659283)) (node (lf 1466539) (lf 6493992581253686394892) (lf 1466539) (lf 1466539)) (lf 12986944728738600517712) (lf 3490127)) (node (node (lf 1035927981531652258) (lf 7896125292435443646508) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12027736550504854511682) (lf 1044942875622146068) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 15906726059) (lf 774698305241579536)) (node (node (lf 16040468655) (lf 9298023804341949300790) (lf 16040468655) (lf 16040468655)) (node (lf 44535523139655) (lf 1153055656032239652) (lf 44535523139655) (lf 44535523139655)) (lf 1135041811574325428) (lf 1008901984982138926)))) (node (node (node (node (lf 1089541) (lf 963875879145463872) (lf 1089541) (lf 1089541)) (node (lf 4362477585) (lf 963875879145553984) (lf 4362477585) (lf 4362477585)) (node (lf 123709085556881) (lf 1153022670817132582) (lf 123709085556881) (lf 123709085556881)) (lf 1024123)) (node (node (lf 26939175837705) (lf 9297942718657935556624) (lf 26939175837705) (lf 26939175837705)) (node (lf 1515577) (lf 9002758780282980319240) (lf 1515577) (lf 1515577)) (node (lf 119311441764505) (lf 1062977067757174840) (lf 119311441764505) (lf 119311441764505)) (lf 3359023)) (node (node (lf 12416393353) (lf 7527091320773662916632) (lf 12416393353) (lf 12416393353)) (node (lf 4362592311) (lf 1044942875085275148) (lf 4362592311) (lf 4362592311)) (lf 1892515) (lf 3490139)) (node (node (lf 1417261) (lf 9297978763947629002798) (lf 1417261) (lf 1417261)) (node (lf 15638143113) (lf 8707610890496253411364) (lf 15638143113) (lf 15638143113)) (lf 1135037413930401964) (lf 1134996725959720976))) (node (node (node (lf 13221666949) (lf 1135019267223158860) (lf 13221666949) (lf 13221666949)) (node (lf 12148170899) (lf 8265105227498765598796) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400632900) (lf 7305739412282139934768) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1153060609204256956)) (node (node (lf 936845489248239752) (lf 7527136352371890192400) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 3825639449) (lf 1044936277746974728) (lf 3825639449) (lf 3825639449)) (node (lf 12765696389844770111562) (lf 9076861042636729712710) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 3473723)) (node (node (lf 6510092305) (lf 954846689524039704) (lf 6510092305) (lf 6510092305)) (node (lf 1597507) (lf 9076861010750892507148) (lf 1597507) (lf 1597507)) (lf 15638241445) (lf 3441009)) (node (node (lf 130303739125901) (lf 8265096203806836424750) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928820162629) (lf 1044936279626022948) (lf 59928820162629) (lf 59928820162629)) (lf 1657385143260282928) (lf 107212584894488))) (node (node (node (lf 10268844169) (lf 1135024762163740739) (lf 10268844169) (lf 10268844169)) (node (lf 134702322573461) (lf 1107986671658254392) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002018649834406036) (lf 7969930285327948841008) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3293443)) (node (node (lf 117110136283283) (lf 8265096187314162008080) (lf 117110136283283) (lf 117110136283283)) (node (lf 499763) (lf 1071984263790706696) (lf 499763) (lf 499763)) (node (lf 15101305045) (lf 9076861052532334362712) (lf 15101305045) (lf 15101305045)) (lf 3260743)) (node (node (lf 1026919682161262724) (lf 7527082324569524437036) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 97926681115943859833552900) (lf 8781442893991406600212) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15638257831) (lf 3391869)) (node (node (lf 1433647) (lf 9298077846437966217268) (lf 1433647) (lf 1433647)) (node (lf 121510062301325) (lf 1153035864822644772) (lf 121510062301325) (lf 121510062301325)) (lf 139104664576213) (lf 864785690951942188))) (node (node (node (lf 112709673787531) (lf 6641602564839673528336) (lf 112709673787531) (lf 112709673787531)) (node (lf 1499191) (lf 6493992579054663139336) (lf 1499191) (lf 1499191)) (node (lf 16577650887) (lf 9076861030542101807152) (lf 16577650887) (lf 16577650887)) (lf 3391773)) (node (node (lf 1499283) (lf 7084333434206809341976) (lf 1499283) (lf 1499283)) (node (lf 4362575917) (lf 9002749775282748817420) (lf 4362575917) (lf 4362575917)) (lf 141302345441489) (lf 3375445)) (node (node (lf 3825606695) (lf 1008900880974069804) (lf 3825606695) (lf 3825606695)) (node (lf 14027382981) (lf 1044949472692011028) (lf 14027382981) (lf 14027382981)) (lf 1071986469458493610) (lf 878301992559493136)) (node (node (lf 1071953480082866342) (lf 9298077847537477845046) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 12322848423588720623686) (lf 7674638259462424887334) (lf 12322848423588720623686) (lf 12322848423588720623686)) (lf 13798700558169410289718) (lf 819754099167117364)))) (node (node (node (node (lf 4630585349) (lf 1008913531800387648) (lf 4630585349) (lf 4630585349)) (node (lf 106114751783085) (lf 8265096213702441074752) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839167571) (lf 8781541983078813581350) (lf 5839167571) (lf 5839167571)) (lf 14020088513050675347548)) (node (node (lf 44533509398541) (lf 810727102998806544) (lf 44533509398541) (lf 44533509398541)) (node (lf 3825655861) (lf 7305703361494888349704) (lf 3825655861) (lf 3825655861)) (node (lf 123709622493337) (lf 140753059119160) (lf 123709622493337) (lf 123709622493337)) (lf 3506479)) (node (node (lf 119309428007049) (lf 9297978751853001097240) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362592313) (lf 9076689873965052117004) (lf 4362592313) (lf 4362592313)) (lf 1990851) (lf 3408225)) (node (node (lf 59926403915789) (lf 7896071250339426730030) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044953874094915720) (lf 7231916400593078714404) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 7449927759) (lf 878296495538143256))) (node (node (node (lf 4764803079) (lf 117653516173379) (lf 4764803079) (lf 4764803079)) (node (lf 29140480991253) (lf 1135023662652096590) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400518164) (lf 8707691961886615994416) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 17249001711)) (node (node (lf 14161191059) (lf 8265006115321614434320) (lf 14161191059) (lf 14161191059)) (node (lf 466969) (lf 1153022668803866632) (lf 466969) (lf 466969)) (node (lf 14765670602) (lf 9002983999846767853648) (lf 14765670602) (lf 14765670602)) (lf 3440961)) (node (node (lf 1351843) (lf 7896161310237346398232) (lf 1351843) (lf 1351843)) (node (lf 680003) (lf 7674584206371291693076) (lf 680003) (lf 680003)) (lf 16443547845) (lf 3539313)) (node (node (lf 103915728511117) (lf 9298167915131978907694) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928551661581) (lf 1153022670682914852) (lf 59928551661581) (lf 59928551661581)) (lf 7986913395) (lf 963859940656201752))) (node (node (node (lf 13624254603) (lf 6346364587667236257808) (lf 13624254603) (lf 13624254603)) (node (lf 101716973625493) (lf 6789032397843495747592) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 9002947953457562779696) (lf 1761367) (lf 1761367)) (lf 3514795)) (node (node (lf 117110136283269) (lf 9298167898639304491024) (lf 117110136283269) (lf 117110136283269)) (node (lf 516139) (lf 9076861008551869251592) (lf 516139) (lf 516139)) (node (lf 16980353237) (lf 1108015266275442796) (lf 16980353237) (lf 16980353237)) (lf 3391821)) (node (node (lf 30239724199943) (lf 9297969755648862617644) (lf 30239724199943) (lf 30239724199943)) (node (lf 14295801989) (lf 7674674278363839266836) (lf 14295801989) (lf 14295801989)) (lf 16577781959) (lf 3506557)) (node (node (lf 11142328842871013457958) (lf 7896161325630509187124) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 130305886822541) (lf 1099005863434027044) (lf 130305886822541) (lf 130305886822541)) (lf 139104664461493) (lf 1008900880973979692))) (node (node (node (lf 112711552835717) (lf 774698305979777040) (lf 112711552835717) (lf 112711552835717)) (node (lf 11437512781245968695334) (lf 1044925282630533128) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 5973401685) (lf 7674737348549831868472) (lf 5973401685) (lf 5973401685)) (lf 3522845)) (node (node (lf 1253401) (lf 7895990173451506008088) (lf 1253401) (lf 1253401)) (node (lf 499765) (lf 7969786150348663422988) (lf 499765) (lf 499765)) (lf 140752589619408) (lf 3359063)) (node (node (lf 3288637449) (lf 9298122878036193493036) (lf 3288637449) (lf 3288637449)) (node (lf 15638077639) (lf 8707836061681529323540) (lf 15638077639) (lf 15638077639)) (lf 7315497005) (lf 918813493921603600)) (node (node (lf 26941189365777) (lf 7896161326730020814902) (lf 26941189365777) (lf 26941189365777)) (node (lf 1712209) (lf 8781442903887011250214) (lf 1712209) (lf 1712209)) (lf 16577781943) (lf 1008905279020490804))))))
set_option maxRecDepth 524288 in
private def p26042 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17926ffc3390a5610c41aa4dfd8c620bc26fdc5c10a7e148a00ec01d00322bca6fcc42508b109d62f282390b3509c613a82eb04e137de26b84f89beb104c2f44df3827e00c40a84df1857e0aec48345ef817603822f4c4d7093a13e22cdc5ef0a1617a22cbc59b0a12165a6f7c6490c8937b620984d907d937ae30b84d100de365c2c081a71bd31d74348c73b0d21379e2e885d314413796206840912591a5636286949bc7061c0f04de18a8605626efc4091bbb0854253475783c21d5c3ac86989bb7016c0404dd98b82179a6ebc5c10a7e179a143c28705e134c669882f09bab1024207840d1459374e29d8d4481cf02ec0734dd180b602426e7cd3305e2172411d4dcd8b8217aa6e5c0c3097d05be2b0816e9b93193427f4dc786160cca355c74b0d55363e0988d8e9b8b016c0414dc38286062c00a4dc180be0ec26dfc1d70b5136f62a7837186760dc26ddc33b00820dca6dcc23505e12c8e05180951645181e3038605192136de01b80e29b6305042ae85229b5f00f401f8c1c88e3030c238842a9b4f369c45385cf1141369e2e885d311b11bce5b786f299ef1b443a886648e9310dc39bc75b0df71d2c37d465b8c2e33da32cc5230b8e12fa1e5c4eb0ca105a629c86290b220f2c0b443e18aa215920b4c5390c52164c2e685790b3a05a41f081f9038206c417885c50bca179c11a84a108f619642da87370cb61d2458bc2a90c2919662da87350e6e196432d87570e9218546d782bf123d0f8629c862902d2164c2e685790b3a0f8417682ef031206d42d485130aa215742f285e7089a09ac58b8db11b4e170a6dac13b0d06052a6d3c2970c9a0b046da812d1b4e28226dac47b1b5236ba6d8c29708f6170c32686150e8e04b432c89bf0eae36ba58bcb17052e11ec6d84db386320c8a6d8c6150e8e1d2432c865b0eae1cdc6d785b5040e240a6d7c4d50c3d36b63ad86111b57196c3a44da98eae19643a386149b4f081c6d2c15d17f52dde19c835286df0cec1b74b6f8ea21b421f0c3e102d214e4314859316de14e40e282f10b8a09542f34b6f83960c3c18585c30bdd188630b862095fb025405180a115f90f860b485390c5216441e783e1097e367c22085e48c3f185c30f4b17893e0b1c32845c3893a1942222c25105e105a629c86290b2616440b481c3079e0f840db81c909f212fc17886510b860cb412885e682d314e431485910b26111428985210b8a369426c84dd0ca217bc1858d0d05e206c40da832d1a6a098c160856502d22c5c5a0cc2518c605c45ec4b17962e13b4591812316ed2c5e58b8da7169a2d040b88b52962f2dbc0918b169b4f041421989409b4b13e4328830b1b4716a46d0c18905e1111631485390bca179c26e830f09f20f9432884bd08aa098c12b832d07b706c417843cb8c5214e41e583db097e170c22285e49b3f170c25f40898176038a042c085000602226cec4dd06b20f926cdc6010c8536662ee85d70a45365e18285810c49365632686430ab20c3426d863b0ad603aa6c9c4d10af633da6c8c64d0c89363e094812f12511956270863a81d718e431d85c10a72148a072c0e5000a03aa329c0010caa194a6c6c475097d362e10f8d3686eb0d0c23b855f06e9361623b8d848cd71c343354d8982820a240b6444f888a113c25f4d878282155c0b54d85852635e26c1c5330ac936062e0828d0c0535fe26e83e8998f08d414a4cb9991232e43048cc69afb02ec07e4d7b884a12fa6bcc5c10c051cc605e82f08e1b1cc43864d778ab6158c0fb4d7589aa13244c04d739ab61d526b8c5610c8d35be2b0816c9adb05040b74d6b882613e2373c6e70ec61c726b4c0d501b600526b3c5c90c05359628c85e69ac7137422a4d6186860dd26afc3430ac60dd26aec4d908260f92346c68d1ab71d8c3734d598b821792353c4d907c9198633086a68dff1d4c36446ed8ec61bfa32ec65d0dd91a3e3ac868e9aaf33cc38f4d558dfe1d8c3aa47078e4e1c1a6a9c65b0e053546355874b0dd51a0e366871b0d05353e27083ea9a9b0c2c6974d4b8d921d4c38546798d4a1d2c33c467d8a0a19f43634d498ba20c043114d4782922e9a6a2c56b0b25350e352874b0eb5350632d86ab04f934fe0c481f69a7b197c3af4d3b8eae15f432c87350b7534e6688857d0eba16dc39cc65d0e7134461818d109a6f0c2c1964d2985fe34a269ac2c719e134ce0a1814505e134c606080149a5f06240e84d2d875a12fa695c3130b1e18f2682c6171a09198e33186a904f934a630b84d50ba2188a683c3171a0d19de3ac86769a4f342c1914d258be2167432346a38eb21a8a691c345068e12fa690c2330495347e23f841f087534762fa847f09d2346e20f84689a3301fc0a681d29a2f09346864d1599ea16ea689c57d034d344626a857d0c49343e11a8d0d83120c3c1784d0b99e61af2253c617060a15f42db87330e6a198c32c86e70eae189425384a88d2f17d419186bb0cc61a5c3548d0983c20b8c13e4d07846609f2682c4d50c451a163a886849a071aec19146c38cc21b0a350c6610d411a7639d869c9a03078467fc73319fb1d8c34b4cfb8176005267cc42508ad33de2db862519eb1cd4679c7590ead12a625483fa99e30c24196472b861e073233ec7510e55197e32f867c99df146428880f301e2180a676c2090b4216e2675c3ab07c5) (q (ReplayFast.packedGroup 6 0xefc2928bcf0aca14442c8862917ad16fe5e6801d14f6045c0254021803a29ec5e683870041117600b802d1bfe2f0222cc02900b1076622c84b908b900865e3801d14f62f3402581d901fe36245c8839707222f2c5e0802100b200a40828b3e8043153c02080ff0676014c0828b3f017615a41b986d30ea61b240548af3004237fc5e982630bdd07665e6801d14f6012c5e3839707222f2c5e081d9022e01640028029167e10cc436856910de37e421285331c4a11e22b4c45f08ca381407e41d9979a007453d8bc700960e445e083971796015c05481d9015a2e8a0eccd891722153c0208af300420cec0ec82cf0ad2098c7138bd306e638346ff456995e6048c59f41d980820a342b48bd503b238445e886d30ea61b246ff8bd30b4714cc1f045698a9e04f413b828d02c62f543458e0b1c21012e0258bb48a9b1594280c5090b510d4e25e847884b738cc30141bf83ae08a2025c397179618243058bd517a601162a98d82803b2f3400e80450b460114049804301422e8c0258b9102f62ed404a8af300b6096c1a985150a2e2f5c195822f037e0e6a12dc17b0d022ed2127c28d05a1012612d824f05e1011628080490126012c5c8813d02f22e8c2f9855506f62f040228bd50a9a0e0c02d809117962f540f78bd10aca0ce4299853117a62f3c2df8dff0ad219f2022c5f306f62f040258b9102f22e8c0bd8bb5008a0e0c5e58dcd0d9a1c6c3448555027a1b440eb81ef17a21524719816304ee11dc30146d180b6024c04845f380962e440bc8ba302f62ed4049804300b61a045eb832b0be608bc1cd85150a2e06fe0df81af006634c2340c11b1b7e0a147078dd103ce0bc4192822e8cdb172417845f38aca14d41cd45c383de1912281c1e70121140604a8af287bb0a14178404b9c5a012a1edc3dd079a12fa0b6c47301f9012e0508ba2803b2f34025852507b617cc5ea85c3172205e45d1817b176a00f4292850100862f1c2818e2b0a26145400e8179174605ec5da85030a4a0e345e0852b17a605b45eb45f783ce06c4030819482db0cac0b6450397aa00f42818501179e149c2948bd317820e345e58e1108ca1b64368871b0ea21d0c33285f7007a09dc396804f00362cfc1318113059d17ce2928e248b87149470d45bd807e38422d1c55506a714942b2404b979a012c298835307b715542b24353809604e45ea853100862f1c01f854b1c56145428885570aa22e440bd8179176a2e8c1a9801d97960e6c70886d90da21c6c3a886890cca0f6c70482cb05a203fc02780170036007459f83df01ba0d9a1edcbcb027a09dc0b181d71c12089c0e1801d0b790d4e0bc8ba302f62ed41a9811b1b7d0d4e1c68bc11c2e04f45ea854b007e0cec29882770b46170c0eb81630d0e1d4c36483530766165414281c107b5170e5eb80ff0656089c16981c1036236e22d1ce17027a2f445ea854b007e17cc027866f0cda1ae438d86db0d1236f42d1816282db18a42e185e4827314c4712404b8096155409c8bcb02da38745ea416d86f62f0400f8bcb02da2e4401e817b176a373436487530cce16f6085804e82db15540a0829302d904e61c1804b978e00fc5e78e2f176a36245c88179174604e428985070aa2154c5e885690d0203fc025872d0b7a042c5e5472d81fe36fa2decbcf0aa22f442b4855317aa153c09e833b04ee370436986d90ea61c6c39686c90d1214140b181d7071a2f041a98355077e10b457985bd01560b041164dc18aa2144428a85130a9e0cec1b9845f071a2f045e88dbd04ee2f5c2a7813d06763704366871b0d1216840b14dc19c2a0d4c24e84f307660efc23884bf1b822bca340cbd50a9e04f401f833b0be62f2c70886d30da21d4c3a8872d0cca141402785bf003e006c5e98bc1167e114413185ea8be72f542a7813d007e0cec70b804f0cce19bc3a986b90e5a1b6c2f941399b122e440bc8ba302722f2c085803f1c6236245c8854f1c6a00fc340833b0cde1ae436d8e331c260dca71ac10b007e0a34718cbd51c221b443a886650d03013c00f8bc10a6a159209ccbcf027203fc3408dbf9c120b42340cbcf027203fc70b8d891722153c09e803f067609dc1468bd50aca143428785090a6a14cc5e08bd30b7e1a04366871b0e5e1a2428281630ad236fa340cbd306762f3c1a98355077e10d45798681167d36fe6df8bd08d032f5c017832b05a608d412d82f10176017400a45f38a0a17cc1b9466980b602ac04841399c2e36245c8854f007e0cec02786670cde19b433487530d721c6c3a0872d0d921b6c344868106e6117c718811b05a2385418e84eb027138ce28585649c6304f413b816303ae0a345ea85650a1214cc2d48bd317a216fc2b485049c5f05ec0c18b91174638b60a0855703d605aa715c5310ac90a2e145816c9c5315ac2d44e2788be35f60898d7c9c4b154c2b24e019c021642711c5311c3538862e086290bc9373619c801f06aa37fc2198dcd17a6098c59f4e1d8c0a387270fc01f1bfd373600f83551bfe10b45e985331b9916f62de85bf17a614cc2f54e15894a10b41aa8e149c3b360c5e94e1b8aae15926c4c5571b1138660a0816c9c2f007c70ac38d1781384e22f86029c230cec2a5846506e5383e0df81af05e1383637f86d29c171ae436d4e0986562f5a703c6030ab23642702c28d17a9380e2c98e018a32) (ReplayFast.packedGroup 6 0xc2c71a46ad8d3a1ab2721c75f0dde13ba720c07d03a138fe26686c49c7b173c30f42e984660574174869d03b938ee18582251c69350e11983010ba21b140658d43049538e613982ef039938de03281269c6b19341994e33899a173c3114e078b9e1d4a010ce070ab20082220c441097d38c637183fa9c5f08cc1b944cb85fa132c0398e2781a2049a710c4d709f519ee1e2867b024d387624984fa8d431a843784e178c1e38566d5875a8cf71b8433d4e138d721d7a708c54102a538361d884be9c131d7437083c49c07072c0c68590817f00d405f4dff8a3216426f5c2c119e1364e01a8150961f2c3c594860b166935be2c08b3899ef14dc0a94ce7858a0cc2672c53700560552340c5eb0bca08d43404cdf817a08ea05fc0bf01c130b60f0869d05d10066204840d00312f9e35084b695bf19743874a7b8a2600822a1c5430072055200bc01719bd00665bb8e0d14f5005e00c8c2d1ade2b7c00b817517cd005e66b80168033337c6b78adf1b2600622e2c5c50475335e29b83e09997150c01c8dea996f150c01c8366996315cc0ca4ca38a3214242f54c77864a0bc25c3c03504d2381259bc1eb0cd10f4e1e98dc48a93097c0ab43518a5e2dda083c3ab0aed005e6728d6f15be33dc66f8017166e00c4708401799be35bc56f8017003331dc0bc81831c05005e66f8017000635bc56f8e2d185a05d40bd8be7194600e401a8cb1170e0d4465b8e09020e332c0808018820f38b461685370a9235bc56f803d0726335c083804f0cce199405886ff0d0a37fc67382610122054c0eb821f02c609dc1654e099ade025456f43519ade2b7c1a880991c110d467098d6f15be00f41a8804e9c2735bc56f81070706335a1a8c6670dfe0dfc665838307720d4466b4e1197ce05d40c08e0299ef337c6b78adf19ee31dc7168c2d02ea05ec5f38ca30a6e055c0aa8e0f837206b4705c24d05e133de6b78adf02f205fc6168df917cd00662a3803f00320fcc04c8cf706e1370629b8e1a99ef33dc0274d6f9b8235ba702c54102ad35be6b78cde9bf70c3c6974d6f870e35ba6dfc07d07cd365e06e8cf89b2b14dc0aa4d6f9b7e36547028be7005635bc63b83ff073237e429b8c2d02ae365c0bb8ca29b2f37ec7028be704be2e1c0548d969c0b35bc7028c769c130dfc6654dfb9ade31dc7028be7005636f465181771bf538160b8817d19be380e6168d89194537ee66f8c2d1bf3155c29b8deb9c3205ac0ab8d0f02a937862a181569b9b00ac0a84dc1872e337a6dfcccb072a337a6b7cd6f196236561c88cde9adf02b46b78ca31b2a36f608b80589b2f048c59b4d959b2630b40568003002e00ac0148be7170e14bc66f8397070e0e5466b8cb7199610cc1aa86c716de29ec1f9809103de33926c9ce2d19bd35be6b78be719be02b401580590a6e05540dd8b37024604445c34d6f82e6337c7168c2c9a9306ec04043ed83de19a21f3c3e709760fb21a8c02306a134e60fa8d318aba35b2381c0bb0e0511260fa8740888711242214d05858a0cb22b7c1b70ade3412695c48f090624e2689c23504d506460c885229a2311441b34d078a221642682c05d03292f5e2a88e2897ab14c41f04bd382722ea21a8c43306a12f460cb8228979f14941f04bcd850a03f25e5c55b1ac12f1e26b84549783123c241886e976b13641f147598eb22eda3b1c4bd07c91d665d3817717291d2e0f687418aba05aa344cd230d111cee30b8d928e5f185c69c4727860a37aa0b4c56b02d11c961828d128167009c059471b868237ea38cc6171b2d1c5e6ca8d908c4f185c313414b8276052a1a7c339069d0d4619c835086af0ce41ab47158532341a0b1c13d02c51c4630b8d108d8b185c6a446238c2e188a312c6170c491ac636286b08cff1b1433f46b58e4e1ad2377c7270e491b8e39386ee8d731c9c371466f8d7219ba000c71b00011b8639d86e081731d2c05c46a58e961a92339c7590ce519c63ac86708caf1d6432b46df8eb21b7a35bc7630d6d1aa63b186a88deb1d0437a45058e5e141225bc719096d1c3e38a84b68d6f1c3c25b46b58e2e12da339c711096d0ba635b82e88ce31ad417440b98ce602e232bc6710171000632b8000974718a429c8e02972314642c94b3f892637da579c13f1bc111c61a3847094f701046de4195828606520b5c14102d50ec61a283b082b304fc0ac4157827e055a0a9c13f02a5055609f815482cf05040b3436786820d9a11dc145047510ae1a3842a82a304fc0a84753860e34122fbc1430bed1d462708d2a8e870bbc14a472d859e0c24168471381da0052059c0b300b11c0e045801483ab095c17841cf839e0bb40ea41c983920bc237cc56b0b211b661168d0d045d1b461d683e88d9b15642b585228d930164359c00301210a4e0a082931add0a2e0a0828a8d171d6437c46899b3e12fc061842a86ab0ce41aa45f78ade17da340c31105e119f614482d08be71564714416f82820a4c0b745bf8a7238822b0c4b70e061d2c389428b8ac20a2a2b4c56d097d117631485908887110c25f43738ec61acc174425b8aa6096a025c5a90a32180a010c5190b5100765e6801d14f60e1c0108093003a29ec5e68bc70676012c2df839700b22f2c1c88005002e00a40138bc1167e2bcc2198d890ad22e44020854f06e61b4c3a986c908ba0d441aa8bd30766))) (q (q (ReplayFast.packedGroup 6 0x9ac2a0826e9f8f3d2417841618a7a35120afc16102be3a3a258c4e91ab61bb41fd84b108d110fe26780cd091a10fa7e2c5a1094d3f0e30186469f8313741f14f7582ba3dd277bc5511ded39765d38e5d15493efe177825503993ef632186450ab203aa7d7c2bb057e24a2602caaf180a05d45d8424d861e09347d74fbb8012004c0714fb985520afc48e4fb7861e177c2c586369f6b060c0bc8c0c9f670a4c3234fb1890e18527d7c1b505e13eb601380589f570f8477e4fa982ba0aa45f84fa785de072a320c56507c2154c320425384a60bc27d2c23705e12a6660b8a9903022e6a7bac2a91ee93e8e07d89449f43076c17182789f3f08dc05d826a9f1b3e345044d098c8a190c2ce85f11a113e7617d86229f3708d47cccf6f05e13c5e1878f1704d53e5e2d386469e9f169c2d28f4e81d7348c0754f958b4e35c40fb4f939a463d6a7c8c5cd1ef53e3e2f08f2e9f1b05744df4f8b8be2191a7c4c4b9097a0faa7c3c1451ea13e160c682f09f0715f40c381a284f71aa467e815d054209ea7c0c23106e53dfe2d08a189efb08dc6864f7b829a03641384f798ca2190a7bbc473094939b62e7848d1cd93c8e74d8e131e453dd60b38bf09ee71ac43b0427b84f60b8c0ed4f7189c612fa7b7c06101213db62f2826e9ed717941384f6980da1b842024f67857a0a9448e4f3789ba3cda791c4d10b023c8a7b2c2f1031a3bea7b1c3ad0121140628385009ec30bc40c685a89ebf0bbc17681909ebb0bbc176826c9eb7023c00a43d187420f441cf4f599b9603f27abc26d04de00d40aa4f558afa25c27a9c4091ca53d4611b80149e9f0c3c6868d330472148a78cc4dd06b23c642294f4d8b9a09ca792c0dd1e5d17fe2ff8f249e9738640fb4f4987560eb40ca41919a6606441784d95806236527a3c0311bb53d1618c831713293d0e178824d03953d0611c82f09e7f142c28386029e7b0bc4699818d0a453cb61878f2c9e77002c07e43d987b2106a79ccd610731345e0c4830f1a2e072a79bc35907c53cd603081949e67190c77d86449e6305340e74f2f86b212840ec4f2d9c160732795c25f039d3ca62d385229e4f09340e94f258bf6148a791c06f080b101474c4f21831a041a78fc4090b6d3c762ce86449e3715ec2068d151d713c6625e83e29d7315ec75c4f1785de074a78ac25303a53c460798f109a37139468d4f13807e0dc2067c301019d3b9e2008ee69d530ad47544bcd81822f321a8c02506a1095e1868ebe817b095c05e4d118a7e344275dc30d1d752bce01c8af28d9b191436686429e23191432180f10ab2180a787c31101ba17841374f0d8ca21912785c2091b653c2611283329a3711f468d4f0785f638ca140c58f0ca909fe14082dd04fd3c16172870e85b70b6c387470589d2107c3828466817b02f42e24d11806e3442781c0bb022203f2700c5391c013c0606880cd10c5071e01881c69dff14c45ea8efd9c4a191a0e3c53d038e055277dc5590b513be614481668c4f13541838624819f033c3134ef78aa6191a6b2cd650b2536c62b58db09de715047794ef58b620072779c26102a53bc629d853908a53bbe2b884be9ddb03e400a4eeb884a125422a4ee986820d141f14ee7898a3a622ecc5d90bbe148a772c5130a0e17aa771c3a307363b862aa8d608e0b0fdc0d5c65d0e0906960d582d903493b7609887788d6b185c35a4627899a175431387371db93b7e2b683b09dbb107c240843a9db70bdc0fe8eda8e33131472187189db7061c0d34ed9842216ea76bc41f0d6d1ad635a86248e871d0c0fb44b78d8612da76ac2f704260c8a769c4db0c9213f2754c5d1060a15f4310875b0eba1a943488ea88937126c27c4ed18b3603445de8d9316d13b3e3268eca9d77136c75d4ecd898e1b12393c30d0c960cca0ffc18703fe1c9a765c309058e0cc2764c201030e15fc03981a69d8f08040c381dd82ba0772749ce930eb53b1624f8e209a8f08446a381511be600d4761cb0102462d4a760c64b0ca93afe32583309d7b088c1964e9d83c21a841fd467f8606132c2ea867f0ec23a7275dc64f0c753ae626886249a8f08446a34eb786120cc275ac0731d313ace6d687529d6316746c84eaf8c9a13f2756c53d02a53aae0ae81da847f08fc0934d3d9d3a34f40934e1d89ae3872256c3c5095a13ba754c2110292068c17182489d4f07dc31f82949d4b1d7439c85b49d47130c24484ee9d43088c69a4e9f830e08040d34e9d8b0213443134e9b89a21c6274cc3a707893a5e23f85cf0c213a5620f847f08d13a4e37d843a9d2317d413e4e8f80021412746c4171c193a2e13b815d055230346988c989d1308cc14f8e549d0f1d7c377840b09dd3a1620b8e8389b213e273fc0791cfd3a061568e589cff01d400a4e7d846a09ba73dc6fb074a10dc1a483e49cf3086461e46b58d6a1d7a73bc5f50e2939d669386229ce7092c738c6610df939be2ea8e549cdb13343088e150c4539ae1918d0b0c49398e26d8e629cd31894733ce13078139961d383c09cc7192427d4e61846639561808e5499db100c6764e5f8c9213fa72ec17517f5396e33f86fc9cb308641914e5782ba30aa72ac24b0d4a1d6c3114e53843616ea728c30b043e0cca13dc15d04f5393e24d84fa9c9b0e9c1fd4e4b81ba09ba6ffc50b1bfd392615a85d31935391e206873a9c8b) (ReplayFast.packedGroup 6 0x38c76580e8a14f15fc2be88ca8ec71d8c22d43578a5e0d5a800c26120013d861878d0d1ec12a6654c817b02e62a1a852c24104862e2a851c1bb1b2942862b0846c829700940a5509f811a16a284eccf30c4d426e26e83eaa13305cc5465097897a12ec2294cb3996633a284ad09515022ae40b98a92a12b42540c0817b172d42565dc8175181d424e0c18181175136d626e845286af36d41ab4cb399b210c46595091861a18da847c64f0c7133e626b849319f13c9e18782ef1e4d355e26a84ef1aae1d4a846cef10ad21642845c30d0c9e0cca725c2350586392a7cecdad1f3942260768f5aa10f1ce439147078e0e1d32842c5890bba18f2749ce3f0baa3a4a7c7c1530a0e3862745c0dd1f1d0ba618d82e88d6b0bec35a4c2183ae3a2a551c171184129f653e8aa2a107173c6095081830605f453f4bf7954205d45fb507f82ba300a2bbc1751841064e0c98576a0fb0c4431e507b8b9a3fea7dfc17102fe2a327dac13f1f692e4e03082f0842f2e4c10b4fb58286073257ec53f04e9297e550817b17ed122e299853704d912162458925090a2872245c48b08fa249a04fca5f1536027c5594a61861e3efa52ec3110bb218f2053ca6115fa02740538a5c95472e945fc817515452e4e7da8a9102ee2ada547c4e107c529f65c98a8f02e229f25c9c17f02f22e4a83cc07b002941de26384c51195111e06e80df00b1110622384409e7b0c3c79e4e39861e38e283ac0d9007524fe2478483091224fa705c2591c1541ce79f8d58984b04c44544bd997b230940b98181152130966068175156d2f665db8b9502f629fa567cbd9159e05d46124f5189d604cc6c7812d10cd252e17782ed04e5085e5fd8aa502f630f2106c48309122872102c20d0409083e6998f5105e10816102894b041e2232106c21704193db628985070bc92bfe57f819f174921d62478489124915062a08f6c841b080c1068874a0e30a94432506f85ee0bec443506d855622a2102c20503f621ea6aacd551a3541ae586812316c53c261858f08a0d337cc1f350678afe01cc0d24e558ba23952831c5311a8940d62d3860293c3278481a89e693c317444f05061a0860bc2829c28d0599410e1489052a05740ac82189ce9ecb31e47b28d8f0c8619142ac80f101e634e4076904b209a418410d8cef0c064194285864120c6045c165814d1cb9418e7b28c791b1e412c8269061043603c432186450ab203cc30185c101da33bc8328f7b055a311a530cafd14c2026c55050619eca363c32186450b864072826c12f1035412e097881e9ecb31e418583311ca20ccc0fc82970c8619142f8859d051a412c7658f64a097412c826905d82ba1ab60ef86ad04fd3d9663c864306160cc414686451ca2414c7b25003a00603f282bc02b00b1196669186589fc717447594c79812631e482b8fe31b1e417432186451962156407880f320c2180c28585c905e20c44165815320c60ab40a48b9ca0cb3d6c77d5063825e273a830c5c30455417e18686410a6614c431b505798f20c340499055a0aa0cca829c0c120b531e682b905f20a6415c321864501e203cc82e8559012608bc7f1857d19de180c63c850b0b25417e0978a26a0bb04bc4b5505b8b9208ea82cc23305fe061c18d81e1185a1a6434d84ab0cee1a3c35581270342090413e50578436414c76580930c8a41542248335022e3c44285864102a6397282ac5c30451414e6c7864320aa3fcc2e1905306694156321809304520cd41999053851a1cb267accf51ca5389e17f84cf1c4d41460c38756a09f1d54388504d82522402825c1291239412667a85b8a08f38447568df315e6364c7f849e18b9e2782821c31d2085092e17a824a8ce3061c17e8670a08b3d5451d857f13013d562bd8f5485030c4c1405043a0560af4488504186260bc281fc063207b13741ac83eaa07717d423f86109f7b34cc7de863aa073002c0484fbd8b0a3ef281bc4270c0540d62e98a489c5f0c6c7175033801600140415031853a091a817c3011d7119e60688678a05b009c041502b85620adc49450298af2173431e46559a661952813c0d10ba6092a812c5a107f5408e0f7822a996307cc65850218c8a407e321901d99de3bea6b2c5391ac9078e29e81e29ed33da43ae501b831234bc0e69019806214dc0ab41e38056055a0efc1e305be077a80bc5330aca144c2f350158a6e073a809c5571c3139be26a80d11cdd404601480e0a01f141c2f3500d81da08ea805c0c10475378601c8de0a01314cc2f342ada012270c15689eca0130a6c15089cea00f087c19746798cf2092a802c0bd05e1400e00280589cab135472a5001806238127ffc031005e09aa7fec2c704ad3ca62d28f28834f0bdc0d34ffb84de00d41364ff98b5631027fbc00f001202027fac3110bc2137c31e4ff38b860cca6b1c36501be358a7f8c4dd07d612f422d4fef805a0f9a7f6c1111fd73f64015826a9fcf3f9c7194fe98a2615927f3c48d0b9e36a27f2c5370a6609c27f1c217041e25aa7f0c5190a22180a7efc495084a3f761ac8d629fb714e42c9474f8d621d3a7ecc26b0a8205520d4cde903513f5e29e85929fab109424a84dd06b2114a7e9c5310aca3f4628885929f9f03dc00a4fcd805e00c41384d7b89ba35ea658c06119613f2e2468a448cab138432a85831f793f263aa8e328a83)) (q (ReplayFast.packedGroup 6 0x2cc223879502521f2416380dd0ec9111e4288447061202cc28a850d101a15941608a6f170638641958b4d02f22d4a428c44706121454406825f0582202470c880d0a2a14342b288511cba081c04687f290a3088c1958e570fe5203628a850d00123af4196816b044a15940aa8bd8888f111c02b87c9057e015c059850d00261f0c1cb849501fa0c2411a82c11bd62d8c112844d1ead1f0e28a850d06860d0405790d2888f02cc0048059088e0b1c3b2c0f301e2215405ac809019217d41548b6a816721440638341016a203405981d90b9a1f2415f80cb10022bb442e90b1217902ce05a87c9019620043e18765103e031c4068aed00260e5c24a8123016637ac07e40b390ba146c28680b3044a164c86590e3165d1f0e3e188518f2a02d409487c88f8702d43e48101217202d43e480c706860d041ce84150f8620340658aed10011f0e28d850d0b22437456a4765816a194e09587c8865f0b041974561861209ba1d4c51b0a2a0cde046816d8b52191a092c013051a05b205ac7c3023602d2064c5150a3e03cc30140b5816a207c15d87c310a20494049847b01fe1d9428a8343066e147c1a0811901e203cc404860310aa17d452b8c87157a31f401f801f009e199c250884b1086032420f84e90ca611a41d4856095db0d041a385e1150b137c22d4a4f8b9e2062428c795016a412a417c2a902ba30521f5cbad173205e454240b5816a1e5428f850d0a2a1f0c0638009001e0fac42e8307024603cc42a8d2301e2046c86b88090c0616742fa882f1a6a07e4723883509ba212c2f285cf04e2352459d482f90ba143428f88010bce174414f8ca6904f192c7b240b5816a21741f5c7c31ffa2004068882e83870d141a0858f00fa353a05ac0c70c3a0c1c41380b51096034440082c71d421fcc184884b0c3a143428f85e51c6609c43ae8147065a1a440fc82251f061f8205ac51b0a1a0d1428f8341068e137422d85e71a6a08940e180b51fb60faa413c7c3104e20be250884a904f187486e8835060e03444008ea10fe63ae4091875d0d223a7c3f082251a691f761a183410fb9206617d8e7490230c046938e3e8f8714542868343068220644088795018e143428f834120960b1c3e188009033031c40c88268f87034442581d90f86179a413d04b0242015c3ca4819818e1454004851f001e03cc40a885501e220243018e190bea0aa460a812302ba2c4c3f98d8b0101205602b81209023015c3eec565073d1f0e1a083470b33137c22a43c59a460d141e284d709be137422183f0885f32b41df8b2684df08d4160826e87e3146c2868009001e0fc42178123105e021c2cc8b390f8604b43cf85810f9d1f0e42e85810fc110be1f88009001e20bc5878087025a204457643f1906a04b43d843c59a46130400980090682038c3ee8b71104e2054217882f09e22df41a18b73149e11ec42883c507de0fc433987010c8617c423984690f862062428c00f1ca23c24048482f905e1f24094812b0f2a3c2440f482f826204cc096876b1e121eb2413c7dd00260024071800f104e20bc58e879f0b9e1f3c27088510f612c760968b0f09c2173c42e4b0f8fc20024007883510a3021c0398aec905f0d045b8851b0a1a13c426d84d916fa16645c483b70b9e20ea413c34116e2146c28687bd025a212c27884db09b22df42cc882f076e2e223eec51b0a1a00240078b0f0246209c21a87bd0fba04b442584db09b21664428882f010e35ba413c12300120d040078b1d010e1364270880d025a209c3de4b0f80120d040078815086a2c3c09180cd163a1dac041813109b21f22587c815019a3c243d681330f92136c413c5cf0f9d20563de812b025220547848788902301cc3cf480d909603343e441c38a3614341a2834107c60f940e185928f8704ac3e147fd89b6348a0acd0b902b11e0610f8d4c878b204409587b682b31ff40ac851b0a1a0d0c0048341001e0e7c1cc84131cc616441e28781101a209c2bd90cf010643823c0c4130a3614342c8812f078b0ffc3be87810f361e1485784d1074e0bec75c875d0dc20f14867812b02461dac5c480f301e23c0a3fec343068210641cc41599b7a143400980090a3e193427f833521ce02c46e284fb0662136c26b90db06160c2485485ed02b220ec3cd87e500da15fc58741598a1a00240ac90e3068232cc5f48ca5214a1ff2874c64d09f5439e32690e5882613fa871c57b0afa1f6a6dec343068236f41cc50e180da2ce26dec34300120d041cf84191b79436e28d850d07aa436a86fc0a9039d06660cc8b2886af00941ab50dd906a15ec42e50db89b6164286cc7390b65435e28a851f01e63f0a86ac40f0f35434e2b283989dd3136477450d189e612fa867c345068e433627a84be9ccf13547338626a1970d141a084dd082a0f92864c2070b7143161a2903d0f0a43143c450c78b9e355a862c4890b9e139c6ab50c389e6348a860c3071d7142fe1848332a17b0d0c1a0834703b2173430786150be2121c23c8854a1770d041a183992173145428685649057101c205882aa16f045c07e4e4b8bc2392a85ac3050afa131c31250b38a7218a46ec508f89b6423a858ce150ea5152601a8548a15f1e6c2bd8780a15b363c7a88871025622fa293c0bb022a03f21a7c52708620edc1a750ab882632da847c30d211d2bd60cd8af4a153) (ReplayFast.packedGroup 6 0x322092c12502762c841db8b1482770eec1df8caa824b32ec59483b9195d032650f8a23090224a2059c13b0a5e0094747401385ea3a02004c0c90026002405940138682430c0ac4009801204cc09687ac8013004c28a850d00120c2c1e28225065a032432381250fba00241e2822506160cb40098647019204943e143c5878a02cc06483d48dbf0b046634009878a02cc064800907a90f5e325864487ab04b41eb400981920f140598009025a1e7c3db83d501920f1405984c9025a1edc3b8879f00120ffc3bb871f0dbe10543d8857f1d691dde06483c5016604b43de87b709ce00241ff8ea287ab02cc09684c907fe0f54388857d0eba1b8420a8eb50f611dc626f8d228ed71dac5d48bb903062a023b5c76b157205fc61f476ba12605f4553475995ba05d46154595979a0bc228fc7590a37146c0be81711819146e61e817317f5032600980c90c8d10be36283f18906390a1a2c5d11aad0d0e3aa8f8105e10d06009864480130d141a083430012015c85c839c801320340044345801220341e2800900260d0c1a083451a46191c26e80a91eee0e6a1eac12d0f9d0d161a2834107ca147c1f3400f82fa0072004c50d00120fc400781550039003e28d850d0b2a0fc4007864b2172146c286859507e21f94660400f80120d040078ccd010e10bc1ea8b268a8332ec62b85ad197913c6566817518450fc61e283f087ab067c3ed43c5802636421d4c01d1f7e2fda1a3c17f02e22a42197cb8f173a05e453c411986120cba009c01307fe0f5428d851502323b4c1a38ee91a46427c86184d70f2a3eec1d48129081a1ec21d4d0af0f121dac0668b88868f146c28688430b21046600983d502320ea469183470c5e0f121d4c0b307fe0d141a08a8f105504661d4801307fe04641f8881f10190fc641580b2823302cc41580b307fe0d141a08dbf1f8204b486a81310f121dac08c8e06875302cc009851b0a1a15e42c88d23103e137409690d50262189c3c4876b02331d5407880f30dda1ddc3c785f51a35004e69180130ee204641ea851b0a2a002400783a9213e135c3fe879509b213c40418fbb0f350ea66918345078a110c1a384dd0f2a0fc2009c01307aa348c27980b302660ea409685410f591dc608c8d230a3f146c28687f30b29004e40f83d502321dc43be8013061a4152009c013001242a428f80b31a46146c28685931fee1364278879b8fca1e16592812316f11df640f81190a36143432585930ee219343be8ff7106a02ca3bec4e31a451dc63c2864d0c96207c08c851b0a1a164c059859d1fee1df43f2879b02621dc23cdc79b216a202686c875c8f3704c43cd47e5a1c61f942bf883a8f0b0f5440f851f093a02ca3bec3450682426a28fc51f025a3c441eb43c58c861e547bb4119903e04621d4c13102661df208cc51b0a2a16a4004800f0f0a020c1d4880910961e1428d850d10a2164428a85a9001e002404183a910120f5428f90c31a4613c426b85c31bf6029c2f68119078a333a428c7fd0a3614542d48785001e002404183a91012212e09880b28753062428d850d00120c2c10f81d1039616441d48d1702ad20261ea877d026604ac059876b21861e523c2c51b0a2a16a41ea88510f0a20243be81331095202623d830b043e38d405984e710aa1e6c86388090f112156325828090a304c4425c0b3108713646914347868a0d041a3844308822a12406c51b0a1a0d141a08ff707ca0f9c3f9c4e10b250f5e098876a87ab0564059880d103e348c27087f321760f5c1ea8835826243143cd481f8a36145484f480d82b2146c28a90bb0b52023420d480989ba348a400c2fb1d711fce203840f0f091f86258871d09dd1f2637384ee8f2b190c064c0f101911d96321828d06691a0616083308ca7100c1d38e088167194c059881e8ca70c74329904b0f2a150628d851501e202342d490d685d3168432d426f899e174c68f41c39e5634da05ac4031d3102ce174826f03861fcc05a85410a1a14540598565040e2d4a2a0c50d0a2a1fcc009800901c204740ab816b0aca111e1038e5c85d309bc195832503f2070c3f980b510020bfc059851b0a2a1434174426f84de2174325850d0a2a146c22381f904de217418681c30fe602d440082ff01660ba600980091eca210c2d487950b4208940ab87e10292061c5288b4505d203846738808888f09bc42e83a98c960cd2137c0b50a1a147c30e85e71002174405a88010a2a14342b282b51935070e05a880105fe02cc0e1864b10ba1354694875f0cbe049c2e8850d0a3e179c0468795025201ac04d87c90fc203cc0788d8b043e35f45ac41c3816a20040e18e5106661f841868ea910b9070e1118f650f2902d6223884b016614540098009016a1d943e480e3091a070c16088091c3202343f9815d169604941d441c38eca1f2415f8309016614540e188091c322d240ae8ebd0fe5070e059834116ba0c2428680090a3e08d413786810a8209ac7ec81b3036a070c5738b65077e20d23b2c309058e1d9411a8d05101a08947f647658a2a3a840b587f3058e212c184850d10120aa40ae876510a2095c42e8d59210521461a18347101a046423c47659012145428f88550c0617d460a40b5888e212c3ca81290f920b1c079885508fe02d4078880901920aa42fa8115192902d63ca81290f9203c405980b4888f)))) (q (q (ReplayFast.packedGroup 6 0xcbe0a1814520810c7e10d8778821b07e408682190fa90abe20c84a309f10a8e6388171185509ae157881b0f51090e197817102fe2a2a041cb270219001e1218ab501061de469983130622001c324801182661e42003c007001a02043bc80110c8a408c5848123162604cc5ad87670f223b14074424b853208cc1254243956a09ac09bd04d012604dc76e4083800e00340fc82a304862c7404142a3828604fc0fc82a304860c4c0e542a3828604fc18681cb021909ae7698ab51cc613dc32184730f3a2c3a0cfc11b05a1066e07f82d281c30ccc18f819b01c2067c095812f0fa61d9a0cfc50f000e0044290813f01c63daa070c0e1063a0c5469940e186660c7c18e80e104d603ec0cf426b861e34ca070c33703360ccc18f80e104d60c5c09580fb0f4d03862878007002214842f380e119f21cb4151433786660c7458a87ca83370ccc18f831d0a2e143c2908145025604bc3e5876701f6023416687a70f420c5c3e1819b0f661d5c3ba433381e60c7e3d2812f063e1e5c28e850f0b26145c29080f10c060cdc199876d0f1617d42be80168f4b0c7c09787970a2e148469980f1061e180c19b83330f162c843b985f50ea63dcc38a479d8a2e148407886030c850c7e3cb8d3302561ee415887a5061e1e740978321063e1d9c04687a10f661d5e0c385a10eae1c423dcc12b0f7e1e5c28e8517002204bc3b380fd011a0cdc3d087b30be20a343e887b9213e08242d08c41016217a23fbc1f903950a8e1518b688f2f145c290812b025e1f2c3cb80f10c060cda3f1c5a11d3909ae26a82f90286051409f830f04da09ac2e680c70c4620643af81f90cbe38dc0e547d9899a173c10488188fa7147400684d7084a3a3459f47d1899a173c23f8f9c866f147428b83368f8b086440c477582561e721f5c49909fd0cce0978774855f206c09987c485470a8c53687b88547033406587fa8487090c10e82130ed9090e3bc82150fa9067e15187f7100a0abc3d3419b83361f4410987e68337080410487d4823f067c3f1857b0fb1047620c85e8821b050c0a2810d061a0bc2086c50f0a4204341998a970fa634cc1848327023e179c08e819b15ce2e2c065880283372bb4396857d07d6135c0948797015e13f208fc333152e34cc184811d064e1f4c086850f0a42047c2f3819b0e5a07641c880570716090c27f813118f1066e28785210bce001c09f800d0336015c04047d3828605143e9830905e11f4e54b8143028a1f4c178411d800e004408e80e08fa70c9c28781410a4204fc2f387d318f630cc0b88bee87d704b442c419f8afa15fc41b419b8336067c0ce8bac83372bdc0cd8b0486670434555833306120fac0a0813f0fa630140cd8a8702f22e6a199c3331557050c0a282f1064e2a5e09f81410a3e213628b850f0ac91cb642685d115990436699810d0e5a0c9c28e850f028204fc2c990948e5b0c241f587d30422050409f8c0487d7143c29085e7028204fc120c3eb152e30040ba8aaa821b34cc1848b03021a0c9c12080570e592cee0a0813f17ba309c0b88c688e5b0c9c3b2872c848309043b642438ee6143c290813f0292179c5908bde84831dcc2878521027e179c0a48b2117dd04360868773056a0902086c10d048314742878141027e164c5dc8c0f02e230fa086c141027e147c28e850f0a42164c8048057000e00440708241072e0432120c13f02061e94120824517c9043609f8b7f048604343d24b2f865e2a6c0ba8bf084872d945c2824316852c0e69983090a1e14842f38007001a024c040851d0b262cbc5818c7500d61f4a597c51d0a1e164c29085e7013608543e98b34964f050c0a2830b05e12c863cb85d10ee52c762c783131f692ad61868d32952f05fc0b88a9694db03443d2481b825a04ac40d4a6994da0414085810d14d129b658e8ab5020629b258ec10902022d8258ac12b10452c4e0958778961f04a409787a895cb13646b547f981a22b92151c2a3053a0a643d442a38f4a0a8c3fc48038afa200a3e9c7d30ba21f8a576c7a50ba21f2a573c57d0f95213640185d310992b362e787fa9523100c7264a8f8bc2365a542d0a710fa15ec4434a798912431a52ec40f080e21aa52bc407081624b2357c6ef0d5d29462018e6690bb135c1ac8d5d093a12f422a485181ba33e20fec1fd1b65212e2998d58908735b45ec40eb81d6190a41dc5fd0bf2143241ac64d0c8520ae32483110c71207e26d864301d61912406c5d105623e723fec41909fd07160da81c505e117262a985c90a191fce02a80148c770704186822e8013016c017800881d7156431d856b01d51f9624f8e628fbb136420b84fc8fb736e4301405f8ada017c1d84009801233ea3e7c00921111f0e0048f3c8f7b002452e47b780123e1a3d8c00920c9083e004820e8f5b00247e7471380121c4a3cfc0091e511e6e0048f5a8f2b00247a74191801206423c7c0091ebd17fe00485fe8f1300246d846cd80121b323bec0091dd91dde0048d688bb300242ec4771801239fa381c0090e051c5e0048dc28a4700246cc451580121c5a286c0090a4500560048014890b0c6434e86c1064512062668e9287ab166c6eb8454878b0f142be857b12ad0f164eb857f12bd0eee2988592876f1094249845286830c1c0398d3c82b30bbc176826a827705240d24077801201dc83c40c9890a) (q (ReplayFast.packedGroup 6 0x7e411287570fbd1ec618384d5078238cc3a986250e2221242e685790fbe037c112814d1c711ebe06582b71a411e8e3288f6487cb0d6420a909707c91e6624787988f37120c24488468f3312243dd40f587820a9415e880701ea1f1a3c6c33b067a139c1fb47878c8611cc23b8cb48f07101c277477f855209f23bdc08b002911462c7875108a236fa3b7c4df066d1da60ae827e8683173c1a0474989b23aba25bc4db0c9e13ea235c33f06761e6a1fec1ab07f91156287801506ca11521e1c20905f6100c3bf43c1878210642f48ed3011a022c3bd874908f6128c1e1833f067a11ac30b82fb0f621fcc41e87eb108e1eec18c820909d20af425b83228e930f0404684190bd20f0c572876f00ae17fc7718037102a0a5c17c87490fea1fa43f684e90fa91d2617c833b067a3c2c35d86bd1ab633cc3a488450ed220e23a4ce070e911dfe2d0873a8ef70f0404684190bd23b4c24c80f315ca1dbe1e1846b06760cf43a487b11e0e12343aa87a30f5e1ed46ad87698b42100c1fc474986720cf4416883d0af62942235c12b0f990f063a4841307fe0f0c19c833d08d61e0c3bf83c10f320bec268877a87830ce419d833d09b6192421486450ede16741e047498ed21d242358e5f0f311da61e184a308d604ac3b4477b8af639a23a4c74908d704bc1e1c77b021a0f0c235879906720cf43c383ff08261ef43bf47878ef604341e1846b0f321d262f487870e9211fc246878d01e61da23f9c4d5099e213a3cdc79b0e02119a235c80508321fcc26a86170ef617a419f833b107a193441a84ff07d617c423d884708d613a4401480588321dec402847b1b91201620c87490fe7202c3bdc3c30ef610643f98ed310491fce1e1877b083217a440984cf06720cfc3f987ab0b9e381c3ad86fb086e11fc40247f387861dec20c85e9102603342678339067e1234703873708710f0e1e1881b103e397c4128ae50fe5207e1e1881b094604a43d5481b901620d42f8864d0bd213fc23d84990946207c40d81290f75207e19f833b0dee1bb423581290f81206e26a8339067e173c21b480b906a17c4326810d06720cfc19d8eaf0bd213fc260884f08f6126425188570f9a11ac06687010d1610e23a4c4d506720cfc70385cf0e91200e3cd87008faf127427d43c388260ffc19c833d0fae202c1e188450f7a20a21e1cd910b3a104c1ff833b067a0f0c41c861709aa0fe4374879b09d220c407981290f5d0f0e6c8859d07fe0ce419d833d09a601b440183c290171f5c41287f39016203c30b87f3025213a43d5880581e6205a3ebc33906760cf426d8649021a202c4078645085216743eb83c189a615fc1e088038dba356c1fc47f386720cfc19e84d300da1adc36e840d07851f563ea833f067a20b4268857b0d691f5630b833f067a13343e9c6b71f911f3e3268e1c8f7b15ec73347b186720cfc2e784cd0e923c1a3d6c3091b711e7e0d98e0a8f370cf419f86728efb0a94155829f120d001e18684e1000d1de61108d3e8eef046c14682ce8adb02a47d640eb8a7215b40704007800e03aa19bc007066d002600380088ee7001c3f94771800e20ea197c007065d01de00380768e37001c3e74713800e1ef2381c0070f61196600386588d9b001c3d645ff800e1c4a2ecc0070f3d148e003879a8a43001c2ff451d800e3e4a28bc0070d991456003877c8a1f001c3bb450d800e1762135c0070ee1050e00387028283001c38d413f800e148a086c0070a290386003850c802b001c00a4083838a0552003c84d027e0434041826b05a605040a18db9027e043404182d30a3a143c187831101c2164c3ea88230afa001a135c083021a09aa0a0c13f010604341684007800e2cea086c10d027f001c54b410d827e08440864083800e020a09fc007028204fc08b884d1cb913c60918afa828b05dc0be8a74823f105405b4007800e147428b850f028204fc0a28223044a16a43e988030a421dcc2c98779023e16ac20a84f10039200e05680068fa71f4c0a24521956a051628e8517000e02342d48647015a143c0a08521028a04fc11385650f862f6414682ca8ff715f420384c70cb51fbe5dd8abb02ea30423f3ca99182e2efc0ba8abe8ef3050409f8c2f17d205d45704773828204fc6188bed02ea2b8a3acc75917c10c7e2638e431c7d004615d8a4e801b0c3c6dc4007801a1dcc0038b0f00220c7a3b9c00d000e07bc587831f81e203cc28b85211f85004628e85170b51003600680911a660ca42e14007863e001c3bc83251a65001e0038010863f001c18f87730fa70ca469947739d6e1dcc28b850f0aca0ad464f47cb856220623dfc543006a07623dcc4e10c791ece24c84f88f5305343db47a7851e0bc23d2c6291c011e863a8841a8f3b131c2e88dad0d891e5e00280fc84f70c6c13d4497892e2a3a1a0c4d3068109be068826e8e5b080439645c9828a17223c8c30b200d0ede26b83b68f170c44725477589c242120a5c52f02950f3e2998dd880bf0f3c02f476d8b0e3c820afc31b1a1104f609e815e84f7080c13d476785563a42396c3051f0510a61898fbc866f0c34075c64b01d60f5a199c42908a90cbe324881e826f0c4c2c78e40821b04341978136863f1de4008c0e1002104de103810d1a660c2c199808d063e04dc3c881330ef10c7e070831e86671f9c09980e10fdd) (ReplayFast.packedGroup 6 0xbc23d8c06d00d625ba3bcc5371f5505b6289851902d9101620282410252251a202c241025e1012397c4090b7103d67938f60816703d4059413d81ea04f2282c0f50a09000607a8000880b1de412087b1124e1eec20284d90f8223b410a872e8f83062418585951b1510163d8893109a209042bd806d0c4e1d74370840512711eee3d882410ef2249c47f87c109b2082c397cd910c9a20d4757859d09f615641ff872f0f7623b23e0c8ff048224c475887b48e93104c3a443dd861606241ee8d8a8f770c2c6e38331051a35e45e687771afa383c13947b58af61034105873b0b6e0b6416a8d008f6304a412047ab8732157c79c47a599761e9465f479b8b42377a3cccf7d1a1e03f23c9cdb91e751de612085170252251237ec4e7127119b618287fa8a2f04c4120450d874a0fea21fcf410fb50cfe754897c8483090421f886f067e236c28b850c887f0904096812b087e236a28bc12d10de03c4120876f04ae192c46a811b0c86122412d8cd4867b0c341eb864b1e2232c433686428483090445e833d0a1a090628b824103f20c2c10f88930ef2364441a864d0b3a17c419882970df91de628b8241043e224c0cb88dd11b61de4195812d10de03c445881670f1b0aa43c5c15d06af303477b85650a6214cc29a8537181e304c6038b8f0af617442e783568ef3145c120821f11260c2c0fc8331052e1914321859d0be21bf6146905d1161145e28b88bd02660cf646d833d0df916ee2668a4e8ad317443e5451791ba15a432688830a2e09041848ff3045115a644188dd0afa236c85a875d0e7209040fc88cf080e16ea120c7790ad222f419e82408f0f1c446858ed48ef315a445e86fd825621ba300c05b0d9915a61208e35021a391418488dd1106145e75488a28483236c120850d826622f2120c72704822372236ce15162d090646d812d10de34d445180f111620a7c17f82330482220c69485d10eb61a940a482488483236c096886f1a6a228c17f80f1116208cc076830b065a0a5c85b8d290ba21d6c3ae86a51b561ce41248b170c1e051c27685f10c8e167469c85b90482168c1a3446b9c263b9a21fc10d117910f6189832e87fb156477d8f61046a3f8219ec33d112603c44588317067e237415283fd05f63c2c35e8cf31d722b9446343fd893e1f6446a433f81e2043426d8649117a37bc321833d0ab23f8479f809100c6196219ec33d11ba04cc46d84db1cc60cbc324849f0852045418885c311aa220c45180d104262d6a19ec33d067e03c415288b0867b0cf42e788d5093e04cc46d433d81e222c4152871b067a0cfc2e685d10b9e228c46a80d904e23dec3df433d867a03c445882a5062e35f41fe88d50b9e1f121fec0f111620a9438d833f07f317341e0c35f03b10cfe07888b1062e1f1419ec4d511ba132426788db0fca235219dc6a919fa0c5c19d404b8ab2012a19dc20302ba3e8219cc35d1dc50a0e2af8d6081eb03d4096813309920cfc19d833d05061eac3da84e706721f041e086e90ce6185c3e6864b0ede1e643c3433981ea04b414187b509ce04cc3d583fd0f62192c3e6428381ea04cc26480f30506203c40b84e7090610fc38e8782850703cc07a84c9067e0cf419c883f09ce0f0437486730c2e215c3b7879b05050f0607a84070f190ce607a84c9067e0cec24184e508d6119c3d88d530e4213bc141840710890a0e32582570236296a07ac3c107f2216c141884908da2074186864b066203d43e382c7058a1ffc21e880681eb14341e082831092133c07a885306720cfc0668841087210fc37b450d87820a0c42480f508fe214a236c3c102561f1c0788841100e0a9428b43fd89d20cfc19d833d0c8619142f8859d07fa11b2141c3c107f2216c26f8283066e2072141c3c110820fe442d82830a1a201c28bc3c101ea214c2fa85690a2e1aea2b4c2f907823c2c09787bb0fe1145e1e080f510a613a419f833b0dda11b2286c3c1025603c43e3443f89d20cfc19d86ed08cd0a0e1e082b1054a0af43ff88070f161f1a13fc5fb0c8d056e0398e9e81eb0f041fc885b0506190c1e08601100e03d43ff83f910b610f4424876f04fd03d6239847507820fe442d815b01ea212426f8ff51de215a43b8415b87820fe442d83110bf217f417c8303103a1f7c3258fb70a2e1f0c31b8a611eca08943c940f587820fe442d831108ee17f407a815b0ee214343f486370507192c13f415b87820fe442d87790dfa0f041fc885b067218fc2b586370b9a10fc0ad40f587820fe442d83110c02201c2f886b101ea1f542d285730fe20bc418d823102ba0a0a3eac3c107f2216c3bcc3d704ff1f5440e415b81e61f1a07ac6b10d860f041fc885b062211dc30088070bfa17c43b8850d0fd218dc31f864b103a03d418b8f0b025e09fc76a87f10f26056c3bc87de8fd30ce419d853b0a6232a221ec4cf05fe08cc2e9829f01a239cc21e47bb811a1e4a1fcc3c107f220743dd88530fab03cc09587c68f770f043dd43f987820fe442987bb908213a43d8c4d5067a0cfc30b86b70eaa0c1c3d8846b0c0a188a3d8c4d50c2e0cfc19d833d21410fe61e083f9108110f619c833f01a210f21fcc3c101e61f1c0948793011a03ec3f8880701f20aac18d84d507820fe46a187fe87f3022c00a83c106760cf42d087b10eaa356c1fc83ff080620cc0298077016e))) (q (q (ReplayFast.packedGroup 6 0x42420adc34d01f613ac29c812d14ae056c48f893d154623c20adc57b11060c1485a875d0d22056a441c8e911064302571c40b15470c6c27383a70b422a8a441c5a115c61d5229cc0f90ef60c2c1128dc700ea23540a681cb11ba073c17786370a0e14e413981d101be220a582cb0521912c3e84390c8960b33fc58244ad881612b43498e9e960b0c6c76344ad898a1bbc35c84ac960704c44314af78262217a576c13110e511ae039846a866f130419b9076902b081c40a4489891e12244754ae78b421c74571cd5b108d2b862bd857f11e12a663258f08920b100c54c433b85420cea1f2c4dd07c9020e29e808290b316c448247af85fe1eba132c40f10b1094e132825290630c3c4184acd843e33c255fcd8b0312087c1858f428eaf08043ab4ab583ae3dd2316c6ad10f90d36099862d0697101c2058a0a80030d341a580008c6f062c0c683b089871314261892e8ae7430448144058c8617e42fe8645062601d421484050c6e298426f857319463e1412a81d29533168454c407580f201d428a4a998afe2a620fec2f703f924362e885cf121918b609980fb025a18b2373c4ef0b421b9a54cc2010b6d1c8e3e483fa8c5b3d4449088f7124618b454c892b09ce0e9c26286450b3a022c1fd85150dd2197467987230d8a3a6c277890711ca21d406f814d00f2014c1af803a9557356c1244a999246139c49083a7098a1914321859d107a11d41fd84bf0cba137c3918a988c5b13ac32889230b4218b2551c18704023a72316c92309ce24841d384c501160fec28a865d0e4613bc23d8875084a137c25f835f07623bac84b85750c5a401254cc87509dd265e15288f4875f0c5c18c899683270ebc0c94a979fca1592547c407102929d653a801c951b00b41b3480ba0b6202a545c1791855212632188490c892a1e1ae839c81eb0c2c1988dd101e929d65518c5894db14e41394a619df6190a0e6c21f03120c2c0e645858c5e16147064a5f9dca15922ccc4250b31296e298901483a338a40e84a518b1e1d445c381ce949f0e841cd8a4b8a6a0f82522c5351c4928160318ede91ab03cc07d82cf065907460e885a887ab0f5422b48838c96191c2718d8c839b1e0444181cc90a7214c52f818311a9279600e89e5156605d460549e5830242624f1c25505e1277e2c388c686c30d8446e49d18a0e341a4e5cc59198224162d68cc291bb380c0e748db898e131449a48d582ee2a32394c4c7098a26b2330c6610e51125e26f8496919f0e6401683a0918f0c3c68c48bd88e6190a458c3170632222a3b6c63f0ed91c4e27087128edb1db43b848a386ca01fc1f3489383124102441c0311b8921be1af839e90b73c0443680cb11412166203840b1185215e1d0839b0a6a0d9a0e8c18d03a1214e5598c0b02f230e2427d07110cd213615e906c909317e4420823b1f0a1dc2423c4e7152121160e881cf006a1c5a420c5070a16142411d8da2907b15c441dc06307611df641e877d107520fe4c9829f130920f63be82bd0562241241dc915056e270241ccde713a2173c4e54837918a100446648338912123c436483185de3c522c3c58d0b0e0382416cde1073d20a61c6839307cd209612a90408877173c21d482385a209c240fcde11c0a114a1b1c3631b6920762478489126d206e07c8522902f057413c47ed89be1fb240ac4c709ce168427790870b71204e77f901a901f0ad46d4480b8e2e0bc2395c4e708020c7a356c0fb0d5a03cc0478515026213ac8568d8b043e0c2c0c4812d10d60b3c705872b039615e4032807f10d23b9c370875d0c4e1c9c43946ad8d5a03cc7a846ad81f603cc0b380f9026204b4432886105520574103880b0c8619142f8859d0d59202e43282a9032e192c439835706560b3c5fd8ef71c5615945fe8f2d0a6e15ec38b81cf00fe21a2143c2871acd201e3e3864b0095201649f8fcb12891f1e3e3804b04821ffc0978129124d200e2098359093a0e6a3ffc64909b6128c27d47f3891225e23f6ce532052183a373c6e715211fa62d08de28b8f171c061842a880b162c2c280e084931684548404b8096086c120404b84920904202804b12fe1fcc3f48a250ffe26f476789e50c9a01ac3f68ec50b8613642cd8a47010a174c58247ff80d63b3c4f288350be236442ce80f120b2281a025c4050fe61ffc1858d910c9a20d47288ce700951ffe12487e914491fce12482410262292a3d8c50b1721092620287f304921ffc3d884d90fdb19342e184fb02360cd23d8c7ff049210143f982410c9a3b3c2e18e511d8a1fb42cd80850f622c123ffc7f3049210146c8901d10691fce12487f308091fee1b281d88fe7090409787f28feb16e4692860e8fe7285c25187f115ca283a3f8c30709aa15ec7b48eb88f9b1b0c28bc2a51e150cfe2518ae48493101412087c70f9a145c5208409060e13540788a050fe2278c2e886c504660a7c3ad875d0d4a1ce41248147067e0c2c0c4821f039a15e472947f18a0a25f43f5c7eb0e211fb62e885cf13bd1fae2be8cf48f8f1f1c3f4c12f04811f7e1ae83e68f9b145c3e647d98e221f566f487248f9b0c1c26a89bb04821f3451b8a411ba202442d0840900c6196c2bc903d148a412470347cd8f6a168452047cb82da08ea3e3c2410262288a282c21f1a69000600085048f8b0ad430a47c386ba00ea3ddc1ad0372) (ReplayFast.packedGroup 6 0x17c41838e3308fe173c3ad8eb30df60a5c137833106122422179c2f30d27135c32687d68c3f165c0428aea85e70434326804b1b2220d42ce85f10c3e13442bd82f31ca219062cb8085169a2ce230fc943127a06ae2748a9103563a52179cd91106a16742f882f310da1ed447e42f38af6173c30f875b0df636ac68f8e97052e0cd419881f905e60c24723885a899709bc72d84ca8ad3136c32784fc8a33146403781dd0c9a10641f5443b80e610ea28cc06f03ba38ec03781dd011a364441a864d0ab229ec658816f1df6180c2848765051a1eb405681530c822f62230c4030832333221dce9b09a2194a1e1c41f0875092e20f87d2817b0c642b4406f83ba01bc05e8921104e023447c892d0b420c64104808b087a24d426a856912120c3c1258917054a20642e683c30b9e145449780df19f10f0e48b82a5061e24c43cb80fd0bea083c06187d10c6e12fc26b892e84970c6410484d50ad2242417c8db9030a078434c869d19e61b0470387531e1624bc2e68297163a39f205ec1dd00de02f41258867087a24ac3f88922849702f40ee806f09a6023447b843d124624ac20185a10af60c1c404862482bf36cc35d8cfd0d52057a05ec1dd00de1a4c21e821d11862dc412587f709ae15ec26882fb1d721d743708e6506920f0c3e380fb084a0edc77584bf017a18dc03183b105e21464284830f0bcd0f0e17d8eb90eaa356c1e1857b074e134422f84e915220fdc2ce86470be204bc35a886108c21e6440688628fef04bc436424b8af6134417d8eb90eba1b8405a80650ec21b0c3ad86a50eaa0f0c30b85cf120a1f1c07d812f02462184432824b0312206c18b82a510c60c8c187814d0fed24161d386b88e7f20f432346b989d23b5a349c1dd00de10642f486b905f63ae43b086c30eba1b843ad86fb0af61344045808d0d260f0c05a88fd00ca048c2e78d1f169603ec28a88f5132e014c18b881903f202da349c2fb0d2623ea35cc43d127a100c046843d1206168417c90c90e7e1b0c349c2bb1e1501be0ee86b900de2414472869312412416413806f05f63ae43ae86e10af613445a680b511851ae60ee808d00de1ae449088e511ee11bc04688f7171e248a35cc1dd00de1ae4473808d11f20c643ab892c8d730774037808d0d7223841e188e88d73023417d8eb90eba1b842bd84d10d7223ec03980b48d730bec75c875d0d2215ec0398eda80df1ae40378921104f04bc434406f8d7201bc3fcc92b043b04bc439406f843a2394433806f042a398c32482d90c8a1274042890701ca408c3fc8924843b087441348c3825e21aa10ec6490b860872413c22b043b08743248085169a2c2235cc6b9066e24d23cac2a51da91ae635c833712551ae6046833711e2240c1098319127a16844828b490e651a4e30e88c288df082410088e4880b19143218a7b0ab23bec301846f1ddd0cde20c8ed285b30c4419741dd9266077443883371292086c16c4337904e077420242d9860e3c6a0eec8270d260c2c499822503ba06246c5829709a624ec54c89490af60c1c860875b0eba1a9437080b500ca048c3c08abf039624440a383370389077641386931266240449d8a991292168420182070af6089439d85b705b20b541808733122233f46f581dc8d27209c49988ef0d2621c47b2864b0f291a4e4778693104e088c3938949060a24cc2bf8eb916e61d72349c8ef120224cc2bf84d3060601cc74f86930d722d620eec1dd12392e3e2018fc4904f42b404689331252240449d85a108060be486487330e7e356c36182491e1613a47d18f668f2b24ec7918948880b209c43843fd8c8a190c7db8795080a0ff25c3c2211a5d2e1623d839e96f314843234b738e7224ec2018ed8843b084c10e885e8b170c4c2c585330c792dc6201840d10d52dae49280d1120d2d861d1855507352d7615a8df096b724641528922932f265c47b4b59816a24ea5a6c06d00e6217a536c8dd05de29b25a5c08d11fd208e0de8822967f2cfc0ca479d8bea1e7209dcde902752d2667e8de2968b3c242ca4b438122062c0068f3a967f32c45934595861a0f5c12b8cb10b290a9e18d82a682b306b40ac4b3b9af2191a593cfe10c8d2a5e10b8ef7152d2c8611a85e104e62c7606f86cc959b0c3c6dc818b029a1b3240bc559087d18b60c78db8854f0a9c40b446b8bea11a209dc211027504d6096846b026a0234098886888d718b40968135159a2c5c2358f2309d642b43a68aec88d704b43168b17026a2b347a8874d08d621ca58bc13110d52b363568af69187248c4338f23125511ae2358e9a8e9b0f5c0f787268c5b023409a41ff83fe1d721a6c74d0c250cde118824685d3173430a41ff8e723b620adc2c1159904d61a6815b03fe1ab4551813511f221a449a88e70f3624b209ac6ad154604d4447862d066e232c1828a850402099417488c2962b174474445398b42080433641ff82b60d3427580fb088a14e409688f9122e24b449a88e706361d5a0adc34d02b607fa3f1c40b09ce0e9c3f141ff8d5a2a8c0ff8b13825a04c443041ff8d5a04b457b81ff15d92a8e114872683ff131418285810c4a07fc3ae86e100e63b9c435415b82b60d3427580fb088a14e4096890311f615cc470846b8af611aa0adc34d01f611140ad4883844a2352222c30d0c96095c1eb8f090c8617cc65882cf088a)) (q (ReplayFast.packedGroup 6 0x1e5c2f7448b81fe1902140c003153202342458281134228440ed800313da03fc4e780cb04660a741898a19074e100c2d086e1144603e42f584df095517ae4d08a190b420b344e780e5143e2d9c2e98a7b108217ac5b4452d8c6e12fa245c2811342284450c85a1080603ec51184e90d410a0609581db8916076c001875109c201f42c78313170e0a043258929143226842d080f113da14b47fa8a1f099e081c0ae816701e601bc511868903be2954274841f074a2f9a296c0030626163c03e8b870502192c4d080f109c228642d084ab855a27b400182cb02ba30842c583e10dc9122e0018a99034d11161128d0483b7122c22281db095512ce19d8d0283b7000c076877b00a201f40ed814d01b21f0a0edc0ed000603cc189858f00fa2e1c27087510b8a3e142598ee5082a076a259c5a9167512ae17c80030ea21734189858f00fa2e1c2708901123a3ee478586bf1b5610546df83e906ba0d641d68941207614544a2448b888a000c270858f00fa10546df83e906ba0eb43664445863a069a174caf320d1076e03b87988007000c19e81da85bb015c123c4a10241076e222800280e30b0411a848b0aca386c2a986de80cf0f845d54003811a076c4d08f7f03b601c44f6896b13420804033800301fe069c270822702ba059c5ff8bfb07c22f542ef907c80e303c40014067811a076c4b58003134208044e780f301e2286451189ed055a0c6c11987e90bea350434d400383b624a44b5808d1342022c50c82010b42019c188800313da0c6c6f186990d3633f43478dab0e6601c428a8fb90172284403d86c1143e1234123857905d21ee2123c9a1143204f62d085b481730c0c7644071862226844b58a2301fa1e5c27480c3041e1a3479a8a110756138425f400383b6019c50c808d134225ac00180fb1422288c274868c80cf02344d08a190b4225ac0c38201060624a44e780cb05ba27b418d829d0466378c61686990d3612ac25986190c3619dc35186ab0172049c3d7824704f201c4033852d02790b764e7808d134228642d0896b0402022c49480fb0d9a288c15b84e905ba287c3468a1100f60d9420a83e70d2e190c2bc863101161b3403d896b1342273c5118929056e0b7450f84df01ee032c3b18cb105e21e9c5e687b50f3202c461f47b597ae2d8c3bac03500522f623b1c6470d2e414c650468d860615fc03982490d1a3a7a16ec26f0d3a1bdc16e8b48888b02342ca80fb08891b067fa8d7b07921b02001c1db09c224a41888db9046a3d2413f84bf01f603dc2158a230bc23fd43ba84870b061a5c07081950c8e3bdc001855d044e055413984431681198e16b86628c83121c40241db811a076c3b187b503b6258c4a9820906320be4079897d0c8225da3dac1db01e21d8e09588ee8d8313842f080df06ca1d8a0edc12b011a076a34ec26f1ce21ad20edc21305f21a747a281db01e61b020edc31d034e1ed47a287cd05763b5435d8cfd0dda3a2c0ed47cd9e8a084c18e82ad1daa1aec67e86a90f9a1fa44dd89951cee263a3e6ca4113f639dc4ed47b59e8a084c360c9011276145c48e469d84260c74078890112760c643f4869d0d823ebc19141db9e8a076c4dd89b1132a34744db41db8426061c3f481db02ba27ea13fca7b04fd1e661f383e906ca0eb400a43638bba0d8a34bc5830b121482349c5890e250a86150833b0d25069e0d38a1100da0be404689ab04120c6407980f1146e28b44fa86418b420a9434b4517830e16840f0869d0d82145a0d3c06d034e2864320808d134119062d0820701e603c451189ed09d205743204795849235cc81746f18a0e14f429888428dcb386c60846e18bea13a418d85a107f61b766a8827c8d6b0bfc813467985fe389c2e986788d432a446ad873321911a567138e5b04dd069e03681a70ad5080e19d82a104061a4e35d8db28c83077c35082488ad702342fc42f3843226fc07882f314120cec35d856a8bf31944810456b85f236ca28cc0c71cc10bce1508a08834f069c04682f2886b1aac35f801285e70c4c03682f905e63d1428c8435132a263c15280f31376022c2ff80d30bea053410c83230d761afc3548dab04fa183c1188f4c886b0be415d84351e1514667a282f9047a0ab428c899501e626ec2fa87150d561afc72c451985f2077421ac6c10e721aec19d8ced13f50bce078806c85cf331c3a08646834f01b4179808d01e603c404582f9034e254c4be896309d209243e686f0834f0be426980f3074e01cc109857f016a1b7437286e11ab61a5474f81a713760b9c27486b90e1e2a444db841d0b3a137c25f864719de0ec2179c08d00da03c44bb89b113f63d14039857f1db61a3c35e879483bb0ac478540d381a6036400a40f584e218a478b406f9dee162c2b2406d83ba01bc28c82f300da21a407c810d1b2220d432689350b3a17f44968de51bba239c72880f480db0bcc32680fb00da1ad46e880f91b2220d453085fd0ad603d45a6857b167103d6530856b01f603d2036c6930c82193470e80fb1286364441a806d0bfa17e421a86b59fe6170c184861f859e0cd221ac0f901f637443598a611c52022428485e506ce10d407ac30b01ea212221acae10c3e2cd421a8b188c831a4c4398b711b2219342bd83070b3a190439d81f91b8d1a4e24c84b685e71a4c179892f021a24d402588350c9a) (ReplayFast.packedGroup 6 0x3b2c12b81f9100e04c424186e1115a2a3c45a43c98266062c09884c901e61f1c27288b9080e16842418b0f09dd07461878651087d062e09986c101160744187813703163c24112864b1bd60cb40b3879701fa35f410780c3030a04b41b983c9088211ec2418d2b1fba246c498831b040e1f8a220c20717f6057448c8a8f123d0f26275893f094a081c631437384b61534323433b8b421f820c5c1d1026e04b42598923124e120c35041699aaa381a09bc30f011604d40c58075026e14540038225029a0a040e5858d05de1db43238a7b067635ec06f83c902d209ca19dc5e504e600a408f41d1811607441b983090b2a0cec11a82c10f5a37ac03886cd1ff60b9c0ca8575015a02c414185091ab211041d0437383a204b4259808b1246239449384c9090611bc34685a1080e0dcc49084ef06221b9438e8db9096232c47c541d1825a022c09a80fb01f2145403b81d10612001c24486e308d91226478893d123e16842038b0488db11b4203853909122052236c8e9123224dc40e87110b9e11b20e8c0fb026a248c472891509ce11bc18d85a1080e0dcc3f481d10d3e21d4254433b81161e5c19d81430f6e3f62372c4e106221e5c7ac8f49041d1b8e26e8d7b084a037c1b28fc708b60954128803b015a0cb2350c5a1080e12a439e86a0826f13ac09a81370ca2062a362c4bd0d891b862fa82a90ed21d3c30945618552184a220c44108861582360cf510d821ab45a146c589ba0d6422d46c1954604c4096887310be14e4435454d9dee153221fc6450c863bec2ac818d087d0dce495837311c912a637786e3095213ba350c407219119b60ae8bf888ab0a9422a464186ca145231bc12d122518ae27785ed8e4236ac309458189d617e2247c48f090623fa23bc407098a1b9a0e8c5e11fa9062e03e830f0c8619142ac81d1015a02c423b8473149d056620084ee826f1d442f0815901f60b4409b41598b1e01f452880b108a236fa09bc07d0b1e1d4478b8159029a04dc0c5851489e310543bd80770fbd12ce27286fc88ab17d43e843e581e61f1a1ddc0271bb50dce2d0866c86772f3459f82f085d30a141468327047f0bc465886468353135430b82fd00e606a474d87550ebe0dcc32f823e8567137422a41a98b0201cc0d48e9a851f13c45a7419b8566088c11281f90006066c4f3895d131e15f4388875d0e7204f44ed419b8566088c0cd8225000602ac05680b10c5607e41748329067626040a482b507ca36741ac83ab1e920f9c2c982f11d5a0eec378828f17b10cee19d8ea912ee35d42d086c50ba20ad43aa875b19fa36ac0ef86150c1e057423d85f112c6191c07d83fd9796293a1f2ca4913c23b4219dcea912a50ba6322844905e60ba43f342f39c52141c6a242b3833607e400182f3144e273c180833b0442268426a80b1015a0f942bc8dbf1bc23c342248359143e0acc2ea8a4b07f90f9650c85a11d4a189219dc2f3139e000c5138ea912d50c8e1ac833b1b390bce17983230442263c18c800313ce0bec0fc812b122203c415684b313850c8e04682f312ba263c18c800313ce1d5c4ed42f385620c8c1f2800304420bcc095894887cb0234001832313020bd40fc89bf063236cc35d8cfd0fd2290a19dc3ab07ce3f6c1f24323857617b4110819b06460c647a280f102562402191c2f503f2204409581f906461af467986bb044202c404586270af236fc31b890112820cec45186cd123918de07885ff06ca26dc19d8a008c63133412543fd87fa2f7a0d3cab902022d920cdc19b015a000c0d38225011a165c822863119ee38b484a46318572076c0b5850702a5069e00186311e1a069c1108ef702d63de4056819b208618fc3dd87e68c63069c110863102de1d2c3234631815a066c0d3863101f602c45ec8de10f76410c3238bcb073918c611080ad02ce2f643dd80c120861f2a317c1ed1f65066e3178225033518be0cd862b86560c942f7c6430c8a32c483045ed811a089a1fecc2902ea2b6215ccc97046f309c0bd8ad483b72f7464b818115a9069e0d380ff03b6000c82282370ca20b4c65242b394f614042f641db83b6066e0cd81a684db014c00a41db8006069c4e880ff03b508de15982b9139d076e328902b1c56327a001c003046e21540018237062601f42c78b870ea2076c07f83fd039e17bc56682610bd63ebc13645ef800608dc1fe807d0b1e073c6f084151b7d0ff600182370b1e01f43a881db01fe0ff47fa808b016236fc228815905a20d7436641599e2e05644124451817636da1fec003046e076c07f831300fa163c5c384e10ea20b4c1fe80b1015a29a46df83e908960eac77285a90282191a1fec0e50162114211bc08d00062a6411b428180f23cc211bc23707fa0a0211bc1db01fe3ebc2f5863705a208dc136c16717e218c40ae85ee846f076c07f8003050218dc11b85e11fea208c06f8142846f02ac31b816703b603fc1688003050208dc315806f04da06b4412426d81fe03d43ba8088846f0a04001826d029a06b482082370ef509b60ed80ff00060a041898f9f04da09c40718079106218bc03787748c6f000c14081db01fe0c4c11a8db9159a03dc07d8f8503161c5c59084a5091618dc139826d005219f414686470b523bdc56746378c5618dc34443fd87fa000a318c12b134117be09589ec8bd7086410389a08957))))) (q (q (q (ReplayFast.packedGroup 6 0x4cc33f834513fe25e450e89b506360cf40c381a9148d0d1609b867f01e21394395833d0ec6120c27283450c5627e21a2c40106891d8e2728a3f140626e420082330636120c14f85f50d5f13bc357827c8e57259c4ce868d142919fe0788a0d146227c419e8a350bbf120c3154481811a04dc07980f10316132409984810ec61db419e87750cfe25d42ef872a8eeb25fc503867980e608cc14f86788edb25a44cf8a1709ce1a323b1c0f1141e27cc19e823314720a7c7374481811a04dc06880f109ca11f420f84810ec61c843b6833d07e227f23b6c3f113d51d8e09b80d108fa107c24080f10ec60cf41f889f68ec704dc1f889e88e4311f420083a709de1c746ad86ed07f6349468d418b899209843788131026603c407982410e42228445d88af067a23640c5862a8e431bc4098813301e6090407882610e421a4e19e841f08fa139434980d109020fc43b1469384c21a4c34e8e428e43090444d83f111511a76203889e8d27229c38888768c5b0a7c81d462b853e1e722c0c47d063d0fc6119829f0d3909d6119869c84c3132413a826107e23d42276c12d080e248a130c26107e308f41e3c08d026d0a8e1d88f7084cf009c5ec4261847a04dc13a84eb01e61c6c078822f0ae609843288f790c8a3cfc1f0858100560a8a130c0f109d615cc117871b01b203cc21f8311078e046c08b826114fa13b41d4841b1d161a4c1334261862210fc2758261029e099e7d58266878f15cc11783c7152d09d611e8137011a08f413a813706123fcc325812d14ba2bdc5768211089509d611e8275026e34d475083f08b9304c444043f1847a04dc07880f30e3607bc21f86471e7e3894315861d0096172427283f1216918ae3ba82648b9317c402584e5090604c443c887f0552101c3154275858e0c2411e813701e60cc469a8ea1100e03c412b871b03de079c32382f10be233bc79f85c90b26120c13a81310ec6236415484a1192109d6272842d1a3609d46a98fcd0e423a8c3b682648bbf120c3f945418c5a034a256c4830a810f1e188808f0ae63fac11787b7095a00ac2ef827084cf0e841cf841b09c20f443dc83c70d11098613087be83ab099c0ea479998b2060c563477587fe0154543476d87fe1f7a3b1c13111691d3e20a8d9c8e9717640f48f408d27141c28486928e533cfc2c946fd9faa098c7ef42a385462f8205ac57b01691b9606f814f12951b0610c821111c91a066bb8d608c1b15b47f7458195ba2a2c63842ef85de0bb47fd42518bc609440c844ad85de08e42ec81f6892b17c4759446d892a3f7c23684ac8ae707d46b88e18895b035c00a448f826220ca236c4251ac5115e1848680889734ec85a43c9830e08043ea90b4878304b449841fb830e07ec755421380fa073a0ffcb490d75047e02b811e8317120c02541698426238209bc13702d2022c2ff8133031607fc4c280f3131a03c44c185f5090626242739021080e192c4c884c709de1c7439086ed1b563a54306898b0b9a036c25083c083ff07fc69a822501da0b1c079830901e2110419e80ab015a02c421f837301161dec17880d30242112c2a1839c83ff022c06980f3133e120c07889930bea13944cd84c909d617e420384ef0e3a1bb468d8469133a10742f084df0942115a0b4c18b026604dc0b48131111105a60b481ff1d9603cc40382c70992139412b8131112e223c24183c59d0e43020b4c1ff1d9603cc403800701e20f14098888b090617d415481691d6622442e68f24878b04c444b41ff8262223209bc18b02660f2409b812d11e504de09b83c5026a1b94394812d11f212cc52b848f09de1c7c6798572826f0f1418481ff044a04dc6f5832d052e04b447d88ff096623d424784c9080e17d431541ff800e04b447d88e11206101c388857d03fd0f260c58b12878b04b447b418b8266062c1e4846d01e603c421f808b01da17fc02886fd0b02408432583c5044a0c2c135832d06e6046c1cf836180720d821e2c0f101e60f1425689d7138a2b8c4af44ad880e139c263853912ae1b044ad43c581e60f144ac89dd13b2274c1838073090612b22c0c0f101e6160239ec2010fd11bf623683c90de3022c2ff805101da03cc21f86e7882a1b8e278835d0c6f3bfc1ce4581939a27044e484e5090617d42d0840709921f82236c3c9031611b42c081350dc618dc372c64b16891b8e09a84c7025a242c259890f1212295c360c5a1108e120c3e44581879211b40c580070b02172c096890b1226243c20384831029172e18588828b1b144c8074581831611b4003812d1216244c29c88e28a9b13743628f5888db062c099812d120d0f260c5846d07921ab4098824101e2226424186e0879311b40c581330262226c43b833d0792229a258cf3f0c8d12262e5823a88db062c0e843c98a72227a0e8c12d1605062e099818b079203cc04585ff01a601440e88309058e34d412b8121015602c4112844105e210fc236844b84e241d42258afc88db053c01c8fab073910fe1418bcb0c8d074604585ff00a2034c07680f102ce03cc275846d061e09ac0a69075087e074407a811b06e62b3c1af820c88db022c2ff805101a603c40b380f30882160418882f108da046c1b98e0b04a22b3c1e0820c88db03c40b3808b0bfe034c0288227152d110679a8cb119de191a1e4c18b01e60f2416380f11a6a) (q (ReplayFast.packedGroup 6 0x4dc17e88730d5a2f04191434b826e08f417e830b02b20cf6078816d81da3dbc35982f1101605b41e543239d9a174440742fd80a2132417e833d11c204c485a88610ebe083416e86ef11fe23ec0c780f909ce101c23d80771d46105419188fc867b014417e8307026e0cf410682dd069623b447480f909ce101c03b85d114f2355c475847b082a0c8a1a5c2dd0c2e42d40c3853906950cf617e805115ee14e40288b1685fb04dc02888f112062bb417e818704020b744a3893d01f6139c20385a1067a247a1a5c7551c5e24e407d8918867b08cc18d8e9d096a30b218fc5890b061dc2000c41f074e1c14548836d06d61ba433b868b0cae19cc09384390c32186c034800085eb04b45b542dd878e0b740ac82f5063e177c48c431f88be10fc045820d01ee0c7c36642f585ea0b7218fc26d0dcd0bd626384e5080e10ba16ec2a302b2120c272808d12061a8449e42b39b9610aa151c48302b20834003808d06c213842728133124613b426485a1031e1c7438f8d5b0d160fec13783a5124a372c03b874e841b083416e8223026e088c1128159026a04b419e80ab01620a8c47c892d11ce14e449a42a38b2e04b4213813515c22c9403982b311d90996099892a841b0b7410683c7011a056409a812d096613ac393808b05460c7c13288ff05ea24e434688ec863f0c2c7c28bcd06590a8e27183b105463d646e5827f08550b7604683c484cb04b4213813509660d2c18f82dd04ca11f447e89370a7223aa18fc12d125e160449a42dd927a1c844a14265863e1c64475420d811a04dc0ac8135025a0f14259872705ba08344a382f50f2a24e2106c72702b2132409a812d0966109c106842f126908360ac812d084e04d425984c90e4e0b74132830b065a0a5c106842f127a247c1248233063617d436e420d84fe03dc1064265826a04b425982b300e61a341e4893c841b1c9c0ac84c9026a04b4259842704ca0c2c135832d179a0a347c286470b52141c4e885e711ba21146f081d908f613bc106871d155624f216ec72702b2132409a812d0966109c16e43c582b204b41b0812d026a10041e284b30266248c2418476880304cc49343c582662482159c135025a12cc15988e711d210044784361826623da16ec135025a240c21788fe841b13241e24159811a04dc0288159044a0c2c19687270676015c079808b06e617fc21f811b073e01e41ae836082b312040ac418b9d46198435a4159847a03cc078808b05ba04cc0c5899f142e083457381588903120422f823d00ae03c40b3808b016217fc21f837305960b74543839d196e2f62240c48309ca08f402b84c900a203c404585ff00f202dc1ff84ef0e3a1c7c6ad868b04de120416e81330316092450a42dd8a1e0b72240c23d09010b7616582dc890304cc0c5899b107e11a44c9446b8b0a18f2234c4830bea17b40ac445b844a01f408f40bd841202f2222c48708d501c61848070878713341e1433d867a16520acc4c502b10f062b9816685eb04d41e041fb863607ea0eec2f503b9109e52b806c86cb178c372434b898601b219dc30b08890ace46d806c850704dc4c74265847a04da062c0c50911067613b8ab48317132409986f1011a266407980f1141e282c1a589e90bea1394241833a82a305446f98d93031506660cc8aff033a2bd20cccbdb0332319211dc2b502922ef467b8c9a840b0e8c5b08564831f139c3c1415989ce05620c5c35f03b2384401d4051840a014411d809100c6063c0c5833d01e61204275841b04ca04c42cb8a850506110c2418cba847708140768051031e062c04280f1067a0984275871b0836099406d823b0506015405342838b2e021454287848477170c194822b83de079c6e78646840b03cc028848105660a0c0c7805104ca13ac20d822b040a08ea159c62d03160acc1af871a8567062c0288283031e13ac20d826504c2023c287859903b212042ee85d70bb2191432390b3045e12b20c7c18f01da03c419e80f303160144130843f05060acc25e83650e36376c81e82f30c8e33bc3944365884e036c1b281d92012359433f8f88879f374481e418f81e6063a141c4a1031508ee2418c56831f062c130823b031e0a0c1ff84eb06b212843d58f0d079e418c78c418f831e0a0c130823b062a01448218f98831f0a0c130823b062a062c22d80f120863cfc1788dd9031e143c3fd85fe88b70984028848104760a0c26484e5031611ec277808f0e3a143c37685f109ba03c42ff84691e7e0d9420e8dd908b519fe013839e8c5b098418a84eb0ca217ba141c23b05050f2e078900c85070f2c321423b80a208ec141818b04c203c48218fe11e7e19fc26e8f63012219642ac862d0c8919fe076871b01b60d9425082b303b212f4213813f0bb23bdc3228629207a009c437423b83160144130823a8567137425f83ad056508ee321864701e203b433f809114f608ec316467f8c8e1c6c2d385a501b604fc797440f881e1a72316c3ad1ba201846fe903c80a3062c04585ff00a203cc21f808d01e21284315c37310dd1006200842e8b93009c09044818f8e0cf402543458ba618b20d4c2b50c1d062e0d483450b92062c04284eb026204cc4628837117601cc19e841b0b2e2a14592434581e603c40d4818b099204c409982410d26139445b8721117106a60c584c9011a03c407981370902) (ReplayFast.packedGroup 6 0x15f42bd894c86732a1475d85850afe11f208ac40907fe07346ea83c901e6201c04780f101da17fc21387730672128408a811b08520aa42fa83f1156e2af41e28fe51c4912965aa8101154d122e049841b1baa122c04a8b248917299404e8ac8834f069c084810314e1039e24584a501ce181c2cd802915a6042464946778466032c81846738bde03c415d82a90ae5198611680030ca118c618782f1041e1ea403c86308cbb05742b9465790b2272c2d78cda8c8315ec20043479cba0d1c5ca817914fd18c61758fa68c5b0bec735461b9a96124230cd07d1fea1a222f5c5f11069014602885ea833701440cd400380a2000a036c05100d9181e02889e08bfb01447aa45f980a24112156c051055917be0288fae8bdb01447c645e980a23d122efc05111dd177602888b28baf014444a45cb80a2254a2ccc0511201165602889be88230144208458f80a228ea2c4c051117d161602888c889230144248458380a226522c0c05113e915ce02889ec8ac30144504453980a2235a28ec0511465146602889408a1b014450044f780a2287a277c051136d13b60288a4889d701444be44e780a22902272c0511445138e02889288993014451344c780a22842262c05112b9130e02889d48967014445244ad80a22442254c051139d123e02889e6891301444a2448380a22472240c051129111f6028888488ef01444b1446b80a22602234c05112ed112e0288970888b01444b5443980a225ea217c051148510a60288a3c884f01444fd440f80a22342205c05110e1101e02888de880301444d543fb80a226ea1e8c05113610f2e02889a08793014449d43c580a2276a1b5c39d09ee0e7a172cda710b62e2a16dc05b015240b20d5c5fd1f2d00060288a27083217a4000412589322b92000c051144e000424c8ae500a20f244958a21019a289c00084990832284c0928a1b080612345ba412580a20f244958a21091a284c513800109321064044845100a600bc092836b016d00060288a25144e0f1424e8a21083e11ec1e4892b0832208404689a3099e03340d58a1b09d20004509824913de3d6418d8445074a1c0438486730d620b943b34249811610fc07b86cd04da1b8a000c5a109d2133c20f8403074e092432e8f0505b600020d5c051144e28941e2849d144213642798a130c86191450d85f10b3a06aa1e2c051144a0f244958a27083213e40468e850982135c4d18a13143628842d084e908060e9c243841f078a2a421e4c051144e0f1e20c84a301e603c40468057054710fc151436b8b2e27440de8e2b06d50f1632e8a590e1d0f0e2fa847f1d2a1c1c2b0436b844205ac56743638a621be21b0c08d1e650d4e5fe8aa702f630fa1a6c15d17f90d2e028812f13410d16028812f13d90c8e1d38adf15210bf60468051000617e217ac08d13490b7669285b485470dcc1d04287883213e2132c0510ffe000a0c9c63f03261dc2130c26119a2326c3048ce284c3181c669860b1939083654d8c3901322bea0e8cc3d0c16318a0e6c0511ec9063e02887a28317185c318416d80a226044f0859b047505663288130826f11fc39b83c2826715f42bd8964826301447b288be825b014450c407f83120c3c68687a903950146028807f09d6056413081371a1a023468782390d5a04b40ac826100a204dc04686ad1a1e01fc3e381350266309409882a9116e11a445c415980a201fc09b808d026604c444d413f916a2004455413583123df4270858f118e1472096c6511ef240d432240c5874a1ae205ec05b207d0146096813300fe08f40288159017a0a8c20080fb0efa02341b0820d122a13b449184c90466139c2d0818b124a04d46bd847b074a1c8a028c13300fe3d4407987c70906139407680bd00a20c4c078823d184a08cc2fa829f027e137c21480c50ea21714449816c818b30947a880510626063c04788930b8a0314235418f899204c445b888d08160c6c357415b8bea3a543838344827f04c41f888ba826b10946bd836307560eb43b886410c8e0d4c84b855b027d02f6096813502b6131c03f8f5105ba0234200836101f602f411e877d1ea20b74200820d098e24542e88e61018e3f7c17a415b80fe05640ad86ad026a1f1c03f815901e204cc2ef8c24826b04d4099807f02b204c4460415b80a204d40ad818f011a014403f8ecd0ec21b0c0ee8360831f056c0468051026a01fc47288f70a72248a0adc05100fe3d4209ac26500ff0bf404682fd026a1ab40c7807f02b614147be87970a45063e325818e80ff04d4356804b00fe0bf41858da11b16410c1ee82970c8e167409884e5081e227c44c8483095217d41a6418f861636840c4821f1f2a190c1438790826b014413081d100ff0bf411e874d026a0c2c3568d8b1b420f7421f904301822f343238523108242dc08d85a51f5601fc2c881cc80ff01fc1e88780826b04b417e805114ba1d3457684c9031e04d402584b3085d063e02882fd0e9a2bb457b8a5d031e0854225418f80a20bf43a68aed1d9a1d7c37785d1099221ac0c78bc1091e03ec7ef88650a320a7c43242fd826e08f417e864b061a0f5c0038643041a156412b87270bde0a3482186ad1af241042fb909085fb04b427582fd026e08f41a58323041a0b7403e85cb11fe251c25989391d9a174420385a10eaa355c6ad88050a1a1d3a191c1310696))) (q (q (ReplayFast.packedGroup 6 0x1ea43dd42df8af6194c86042dd88061cea151c2df05ba015c110841901e603c41514011899a004216fc4a305bb089417e42d7897613f215cc4bb09f10ad60c4818d1e650a6e38b800c84cf136c41541d58116075428a425385c60b5c24281e0849713241048594848b1324095848084770824115c12b0b31088e046902083cb13a45484191811a10643268d91106a38ec79983eb032232c422485091fc202b41f087ad02a60a345ec41d5844a0c2c14088d4819f04ec32680cf0276135c70e84fd0162064604687650041033e09d808d03aa07943ee8f090852033c4d789a708762542067c0cf027606440f287dd1e12165c04681d508520f1c036822308c226a441a848d08e63362111c08d05ea253c0668340819f02340ea81e50fba04ec7848429078e01b422f80cf0456088c4c4422b83aa02340f287dd02763c2421483c700da033c274841f08be133430b822b1b22167419140219b22008441a422b930e088e6c8883508ae00820f2c64d0275075609d8191078e02344dc8903099e0334326808d027606444d987dd1e1226b44aa8403074e0c0c039857f0cf5064684580b10ad104ee09d808d032204ac08e899c832304ec1e3808d00da37d447e413b827606441e3841903aa1ecc26c814e83ab106476983c7011a23fc4de82bd05f63f9a0c8c13b078e0644046812b11f5064609d84191da613a422f83c7011a053c26c82491eb20e940c8812b1205064617d818a829f04ac036413b811a053c4cd80fb133e13a409d84c109b6136400089990c2e0e9c183824a8277053c07b80fb085a02344cf899b04fe10ac25f816d133220f43228649027600020b6c0fb082e09220a7c08d029e190c79987fd08e63f820a7c337000202344c983c711ee266c155848d0b9e053c75985f50932267a0a7c08d0b9e0f1c47b848d085a3a144cc857b080610643d2413b8af6133430b841f02761d5471e413b89d20e9c35b411593a238a43238cef1e7e1642083c0cd00d9037e73686630e89036626b87d681a31a2c06f819101a204a410f81150bbe073419480f10e36001411540d183221a2c10f80df022a11ac09485df039a041c0688223060e135407980f1100e11dc38d816101b217d413885cd1c2e188a08ac129020e034410f8115029e04ec24784810ac20524035829b15e205b438d84a1005e172209dc57d0276189c3ae87391ea60f120a7c115025203c424084ad027715f4313806b0275045609481cd0652041c068822303f2053c2be8693014604520a7c48100d6053c2b0871b0552036431781ef04e2191c02282671619064634480de82c30aa423b40df8d16088c06f819102c20afc205416181be088c08380d103aa0c340a7816083231a2c06f8223043e11f408380d1080e064419481d51d520afc259814f0815075615485dc8323037c08382231d6e058615a84b281bf088c10f847d020e034406f84b3029205841948bbe82c3088c10f847d01be12cc0c881e481bf041c3468223043e11f4203830501a2041c06f82710b9a05840fc86210eb61d746d5873905ba183a06fc22301be102c06c871a8323041c75f40df81be0c241118161043e11f408380d104e217340c8864b080e0c147f386210a721d6c2f18dab0e963e2c30741918612041c19840df8612041c19883090446087c23e810701a206447ae87310c96101c1828fe70a72037c291419183ce07520b0c223043e11f42bc83390afa101c1868ec0829f1504689410786560c947f940d18446087c0fc80d106563bcc0e681071d5a079c705410788fa150c0a39091029e101a068c21f020e05840e68329032238446c98cf7047615f42fe84c5208e10e42ea80d1170108ee7568e1119ee08ec23584c50c7a137c724843884773ab47088d9319ee37cc2bf823b091e17e4823806b09da0344574423b8f7218f426184df0a3a174c11d4191843e041c7568dcd19ee07ac15c4161843e041c7088ead044606440b041e59d52101a0c8c47d067215f4203830d0f71058608382230966087c7088dcd1b2633dc75682b91f1e07940b08ca517120914674416186521e9a083c68d0446041c203821f08fa05842a1814703f2053e2be86270eba1a4439c81a520ce01942c283e707fe3b62083c68d02c20c2410f822303223d1c0f381eb03de068c7a081070056053c0708ef704a62be4531817b1619094e0d1802b03ce094c04a812314dd068e0f38fa50a4506462fc80851baa106c2458ce519810586184821f0a7a15e40a3822303f21a343d8867f02c21e3c0c887ad04621ab423e85dd080e0c0c31387550eba1aa434881a305be191c2f8877e8d5b1ab4235846908121a4a356c06b034a1a3c34887350eba1c447a9842e8d1b0c2475f468b83f21a2c0cd82250b96000c2ca857d0d1a1c443ae87390d420f44056864706ea05bc76c85b507e61ab42c182a919063f4c64046ad861236e403885f705711a862ce85b48d1b1a2c11285cb000616542be81f906561c443ae87391e3a16d2345c5d7039a0cac5e885cb0d161a3407980f107f6160c34e85cd1ef603cc1fd80f10b061a7435080dd09de192c2e785948d3b0aa42fa860f0e8e33cc3a9869c8d43160c15485ff06e6016c835469d8c961652123c773048d1a4e68a86268d1b1a2c5e885cb06520cf2345c5d702521662344c64b039919fe2838fd08853) (ReplayFast.packedGroup 6 0xf2c2d080770c4a196c3aa83ff19fa02dc0ef80530d9a1972057c0af019303dc27840af806e01f41e5857302ce105405b8dbf06b20e3c064866c815b1054046803700fa047c0958077011608ec17d80b70b32014c36682a1090501de04680030052194432286430ab215ac2f780770496311c05685a91c52414c0c68f2c815b00a4001856b0bde194412584c90b2a0c64322859d08d607fc0fe40778052000c26481f9006e11ac17b80770ac219442b585ef011a057c2ca4077800603c4014824480e3135403982de805302bc0468029033601c4055807706160754196843f01ce191c3bb828d059e0dcc02b882d0159039e014819b015601dc185832d00e202bc103808d0006140453d83e10bce02b46f0854902ae00c40158c6d0c0e07647f8811b00da2d4c0808aa481570a4c224864680ef02ac0388029033602bc103808b000601dc07b84f104da17e41a94077815600a40cd80af040e01dc7d48476815702ac014819b015e081c046832705d23be446a8077059e13ac1b984c508ee11a402b811b09d2056c72e8151087102ae014819b0eca088c30f4071811a000c0388f0905e61912038c0290336023400180710f6219fc1798ead02d6191c0558eff0a3d02ae19382e911aa180a038c029033602bc045808d00060c2c46a832d1df23bfc03880f7050a0714136844680e30234167845b022900a6057820701160234001830900e2059c03b80ab006e18c419680e7049a06dc77f84471d8600a40a140e78612000c04680af00e2059c03b80ab006e0cb410381d506e635f4056879f1d8502c60918b00815b00dc86f844681570c24103847702c211a4235815d060e16841ab81df058e1a6434d8cfd0bbe33cc35587331fce430431382a70b7210e4225857904620ffc7e38f3680e30c24045808d00061b346f58db9058201c401b80b1015602b40ca8cb10bee0bbc17385090aea06bc0b78d591afe17e411b40af811a03440578fab01f214c42e581d50616039c1b982c1065902be04680d101f202bc2e581671bd6039a057c08d01f202bc2e540f981a20234001859500ee3aa46f58282815f0234001859507a20344045830b065a0a5c073863101f21904200813d0c4e100c1d380af0eb61d743de8dab0e720d242d9859d0c8e17c41ba8b850c25039e068830b065a0a5c04680030b2a0a0c46a8d290ba2039c1fd875b067636ac7d8859881f301f4068830b065a105406882c1016e049c046808b00ee172c073828301a218c40018595060e0c2c19682971a6a16647f384ef01f213541e88167008602bc054813d034a043c33a8cf30c4e188c2bc85cd03aa070c2a641a5890e11b41fd413d8c8210042018a75036a3302093c08d011601dc2e58f0901ce0a0c068863100061654183830b065a0a5c69a85991fce13bc07c858307a2031c09380530a2a0fec34e85f5090e1734309854d0e8e190484e41278006165426a812302020b7c531807d080103e67d5837306ca1452073c08d00ee172c068830b065a0a5c2c180030b2a022c1198e6f1caa13bc065859901e617fc02b811b087e18aa03bc08d0006039c03b859481cf065c046800300ee10bc2b0831b0e7a1a6c35580e7061217b4154876904f217c4118823e81cf01dc001842f0ac20c6c39e8699040202340b3819b091e08cc33885ed14a501de073808d042215f426a87110eba1ce409e80d10d423b6432385b507e601dc1ba825b18a1039e07c80e7084d03e604683d1209e33f40fd40e781ce02341e840e78e221d74348857d032e0c1c100872d1d3e051c03280e7033602b416087ad00e217dc0ed40e781f6139c07883c9090e000c6f58765078a0ba42e882b718860a3c61d844d01cd01de045851501f2089434582110e221d7c32f875d0d2215f4183805304920b7c09381a50802031c0a380770f8509260328073016e105420042258e221d7439c813d8afa080409e422180ae106405b420f890e1b820d7cc99192e16ac644414d8ae20fa2071c01d0aee2b1a01dc521052900de045803703360b8c1108225015a1984322850108920f843ac4037807600dc110859d016202b4323808b06ea0474071839b1f56126479f8249067100ee01b8221007614041f08419029900ee01b803b0832038e056864706ea0e7201dc11d00760a8c1108225015a191c6c3824f01c50536056839d0746156c24c8d6081c706bc080810916ce304405d80e301ca05340ba8bba835f2a5455d810314e602ec07180e5029a05cc54141ad897213e201cc1af036100de20c81ad041e00e4151822501160b4416986cd061e08d401b8f8504e60ec429f8ed316f23d842278f6c835b0a8c01d80ad061a022c10780390442127419183391f5612643cb827f08e20d0425f84f3035a190a1a0c3b10a2205ac5ec43398a16142423883b121a23cca191c6cd06ce145428084b0861b37dc2288a68841f0a8c112820f02da0b42107ce85071e0e3401c820f08922f62107ce85071e0e3401c82210c8e06b60b78bd8807306b40dc80391bc2022c107403b854601b403e84d9082e00ec0de81ad03721b446df8039041e37820d8c2d1001a0b4a01dc2a300da105c1868dbf038206c403e8e85015a0bc4060877b007612640b68526861b0a8c0368221044a3a141c6838f01160d74366816705a22f62182c38d1d090bd626d858a85c7)) (q (ReplayFast.packedGroup 6 0x8b20e2c39f0742104c688416988de05a2087c657021e272a04fc0b701a5025e1068097013d070e00e8ab302fe30e20dfc337000506de169815105a106a664c8c890b5e30f20d2caa902ea2ffa0d0cacb02022dea0cdc4a5033616ac550810116a1066e554810116ad06260018188832f03e426d8188814b192c24740819e761e5c0404097814a025c5854195857e0aec1548914831b2134427418981a605bc3448d8e82df03c40b7818901a234d20c4c16f01a60d2c069812f00dd05be079816f01a60d1410581d7039a201c2fa816703123cfc33081d701a6059c1a2820b1f5636920c4c1d7045a41fa0b7c68901a5037e24680de82d706fc0684161857e3f9a0afc425211905760c48d0d0472277a0adc64d1d8904d6326845681bf0aac2e780df0c21046e26c84171d5d038e26c864d1fe6101205ec1ad08f102ae20f87550eb639ec35c40298052034c05e830b04360cf405580f30616087c0c48d8b10261a0408d8117105a397205ec0f10052034c69a80d103f214140b380e30c9604d405e875d0e72109c2d0872e826b00a469a80d101c603cc40382c70bea047e0ae82a9105e096c60640bd8ac2189c8608e070af2160428680bd0121038e0e68f0901a7023c069808f215a038c04785dd01e609042fa80ed0b120c5c339811f0c8e190c328815b0d761afc3548dab1cee09f4259823106223c3c1788539196240ec7c88716823f177407982410bea03b42c483170ce633bc09a84070ca21e1c322847d0ab21c0c30185c1023e3dec25941358bba03cc12085f50b120c5c0ad86bb0d7e1aa46d58e7704fa12cc11883111e1e0bc429c8061207641ec2ff40e3811e04d416882cb0bba19cc2c4815b0d7603cc12085f50226045c08d86ed04f6175c38d840f087e13a474a853906be21bc0ec8ef704ba038a0adc5890bba0c5c17c8e58826b03c4856808f826a102c0ad808f0c961dbc3218539019a057c12b864b04be0a2c82f84590eb1057e325905f1705038e2ed8250811f101c183815b026a102c0af81d7011e038c068840f0bba33c415f8fe70a7205842c284dd08da3d641208d7d0d8a17d424385cd1d65058626a82df00e6019403f847c82bf175c183815b026a102c0af8297058217741038fe70a72083c120840f0122168416e80631af616120afc15b0612057c7cd85dc82bf04d4205815b02be191c0b785d705560c6c0b0847d0eae103a0b0c1970f15057e184832d03f2175c2ce815f0bba059c155831b0f164144388415f86120cc431f82e682b704d420584b301960adc0ad840709aa34a42e8875b1cc236ac2ee80fb0482121c3e2415b826a102c25980cb000e192c3b7858501ca103c20d840316f904d609a84070e9a192c80f83d6826b03c42ee80f3048204d42598309058e34d406881d70636059c0ad81970f19056e0eb83070c2e11f4220818706861c4209ac5f51a5217443ad8dab035102d626880b51c262002098c4d505bd046617f82f9095103d609784c681c702340eb80e301a203ec078804b01ea073408c8643080e102c25985f1056e121c7f140f583ae03441ee80ab05d20cb417582ed1d4d038e04680d381e242b2037c0af01e2056c05780510b1201dc222812d081204c4339815f112615cc03780f3011e13942fa80e3026a034c3d4841b015603d416d89e481c7416c2e287a1191d01be05781170ae601442c48077088a04b4204815b112603cc04784e509d20b2c09a87a901560f0c27b84df083601bc071415f80ee11140ad80c11125056e028815882a336e407b8716828f173c23f8eb2827b03cc6c7412781ca110c710411f9a5204562e88e1681cf039c262410f98d216ac63540f989b6000a073c57d091d03262cd80e505c902e62cd80e510b6369c5b4405d80ba005203bc077015f0144856407780a2162410a8197026203cc07887c701da15cc03580770796148c0968409015e167481185a70b4a18fc6ef84c90bea2c1c630808500620f643898baf029212a2057c05101e61f1c03b83cb025a13a42c48409011e03b40788573015e12a41f884f70a1e0b2c12340af8c8e17c402887c7015e1c0439a874700a204c42c486510ce60c4474a87ed09ed02be32380510b1201ac18180ed042a065c3478f3f015608bc0fb81851f5606840a3851b216e397203bc0c901e215cc18d818703ae01442c480f30f8e01ac181821503c21a6434780b90e4a3a7c26384c90af213847b186190bea41642544051815e00a40968029011a02bc1e5807700a2089422240af80ee039c18c80af025603e43ab83c881f300a417e40af80a200a4001856b015d039e04680510b9601dc073812b0f0e166407882a50b05039e04685e901e208aa057c12b0bbd02b618781cf14da072a028c0ad0052000c028856b00d9014609580510052000c78680ad000627440468e2880a300a40288065015a131c03b84d100520b7c096405180ee00a405684c70af602341e58037039e0144014808d07960bf427180af0193168409640af80ee00a42548301006e073c0a380ad098e02bc2b986770d4a1d6c86040af80ee00a405684c7205e1d546ad802901f604b40f284e480a32b34028857302ce0d32056c0ad0052023402840ad806e01f404580ad005204b403b830709aa047c04680e70af2084c06480af0a2a0a0401a82ad05920a3a073c029011a) (ReplayFast.packedGroup 6 0x59c3cb81b7023d044e00387f8817b001c03690ad043a104c769408f842a3c7a003c0bd0912001c1e4404380d6010a003c08f0c9601440698409000e1f0424080d30fd6177a003c05101a601b42cc81130bbe1e6c0038480822701b442a830b00a2120408984ad01223dbc3c9411381a610242cc820b09aa1684183865b0af213a40368d290eaa1d6c6ad86fb204a09bc1d283cf0a31023e047806c817b1d24036408f8322023c26c8222811f0734047409f8b62338204ec46f02d223da022c38507062f62021c18704021f6201ec2110292000a00ecf6d04c1006e01983d28007006c0258a7701122e9408580028037012c53b803d171a006c5ce8d89174d006e0258a77007a2e3401f8ba10ac602245d2860b0c122eb46c28bae8007012c53b8089174a2e9c0228baf0c1218145ce8bad013a006c0218b9f07120dec1ac801d174216f436d866f0005010e5d38089174a01145d78605175a14cc0258349040a02740448ba5008a2ebc3028bad174e012c53b837f04062e8200dc06d174e012c53b801b17420dec5cf837f0086007204ecba7013a2e841bd837f173e007404f806d0087012c53b801f01122e940228baf0c122e740218113167a10cc05184910cd6013a04fcba706f60dfc2aa84d9011238ac15c83e2813b02245d28045175e18145d68ba70086012c53b801b00da104c00e85a317560fcc0928938808b01145d38a451742012c53b822b173d01165d38043009629dc0448ba506f62e7c0228bad1c3e10c430d4045808a2e9a025c04b07222e9a025c04b070e2e9a025cb9f0086027400e8089174a2e841cc80bd02722eac1f9836f0da61bfc0258bad0c0a0d3c5e98bae80972e84044809d073202f4021801d02722eac1f9836f0daa1bd4299809f173a16ac6c18bb11752144c28886290b2240242f283b30dfa1044049804a813f02245d28609013d04e65d08089013a0e6405e8b9f008600745d28bd5175204e45d6860b0c0a0d3c5ce8baf0d8e0a2c5b78dbb171904e604e80890b460e6205ec089174a152c2a3854f175e2eac5c6828b173a182c2d18bac813b0e545d34043974e02245d28487008608b41c38395174200742328baf013a2ec431f80bc813b015c08b80d3173a02743398aef005207f2021c2310272154c0448ba5008629dc08b8b9d0c16360c5d6423181122e942438ae500d908b65d38089174a121c23f845f045a1464036835909ba04e42a98231173a182c0228bac84633604146903708a504e60448ba508be2ebc2328138845b2e9c53b845f003604e67708ba0817b2e9c0368bab01120e441ca801d07e60f2415c81391769010e00d83751741006e021822d173e006c1498a451cb9006e1168b9f007e03fc0448ba5175e11942de86d70db61824302870d0cde2e745d68ba709220e24216801d017a000e00180a301a5000e0498003009e166c00d8263167902f61168b9f175e02245d280ff174e0e2400e84650b7a1b5c3868491085a18145d685330daa1bd45d88369017a201c049822100660d9c2d183b317560fcc208422d81fe02245d2822d175e11942de86d70c121c345ce84910866044c59e422d81fe08ae044836900860d241cf8553174a01142b28bad0862387c365870d0922182c22f8b9d051a3cfa101c53301122e942b280450a262ebc23285bd0dae1c34248842d1dca06242f2409f808a2eba044cba700ce0e5c53b406780ce0e4c00e406787fe010c0338aef0132027c0338aef01320e0c5d0838d173e0ee404483e10aca2eac2a283f31e2603d6379841081130e0c5d084a300ce2bbc04c838d173e0ffc2988a5b175237b407a8ed31509019e1c18ba104561274251838d173e028c0338101167a00bc0444067803e00fc03340f58146007c1ff803f008603d4033c203009e01b4333866507661bfc5b78b7706e214941f9806684570e0c5d0838d173e007c1ff803f0086028c06980f50406013c33386650dfe2dbc1b8840307e62ddc5e78baa8407151c2a78bab08922e3207aca77016e04040048b3c806f04ac036812f09aa0bec07a80f1006e047406e849f11560c5c15282030432223c40c83f90e3500de095806d01e204bc18e80371156231422a83e4806f04ac03680f5045600dc076826b044103d607a831d045a034c09582fd00d908b618e861d031d03d618e858f037e03d4069422b845604bc43e422b825601b422580f101e609944b0896f023a25cc22a896c844f033409b422580b20e8a111c41309f904de09b8e328283034c3248227116e195411388b701a608940ed82230c9210b418886330c86226c6518ee50d2a05040328dec844f034c11281db044e0c44189889b099621ea113c32f01a50896069864909b622f427d422381a6192426d863503be18e444d83130c8621ec11187c71b360c7c4548679116d088e06984db0c9218e4189887b0c86077c44d86350d2a0fc403988a90d2e22da10fc5cd0ba6173c44d81df03f5084e40b8644826704cc000420f8436081c446420d98a230740b88bc882df30646248171178505660b7815883ff00a469484c483fb02a41dd413b827601420fdc0011181079623a85c682df000c0b74191832201420efc2670311033e0678050835b0b640c44197832e41f205fc49d035a3f7201ac035017e207a0edc7c7021a012a0eac7610d8639620e5c227006e)))) (q (q (q (ReplayFast.packedGroup 6 0xf3403d84d900d7372c3bd404f805201b4742802900da0494029800700da033c1038029023e050c0b680a9033e0654147402580da0344014806d1d0a00a408f806d014a0ecc0498125071a0e0c00380e303ae04140fa811900d6000c037803306a2009416886c70d9e09dc342866f027a05d4027803f17e904f654f8a89025b01042a78162823300a4036812500fa001c3604105805201b405280d307060e3424e807d0766024c08285af0b6204b40358119152a05c4541411982322f140ba8c1a8233007c08c86cf0cde013c0bc803f183d04b603680a501a6038c08285b1023e01ec2ab8df903e23d2c71582890ed5046600f835116ee2fb45f1852b17462faa082c38300da047c08283f30b56314c089c5311df904161c1838d0766047c0498c551552313401f801f009e199c37f835100d6019a073c02909b215445eb8ceb0b51038e014806d024a01ec300837281a700a4036841700fa01ec04688e911f60644300892302923b4c49e40a58052029403640d18052105c08f80b7014b0e5c742409d80da01f404e405d81760124017805c811f04140808ad080ef200c014406f80ee000c0378b2e80ef090c0c1814480df05cc0c08a8880d7047c20a80b700fa3652028c51f03c6085a021ca8102f22e5a01ec3f308923102019cbf302ea2a72016c11f005a00ca014c0e30052014409481cd0c96044a014c0f100a200a40698051039a192c0288029008608f4035803d19ee351a035c0510052086c021823d08d611dc23485d103fe0a7c204875b0eba36ac39c87f480a304bc028806f07950146097812d039a1944028806b09be04bc03b83130ae60c6c0218233047a04a42718119043610242d080ed011e16dc2bc863d0b8a41040c281e1185a1a7c25a84af1c61023e028812f0ce607342b9831b008608cc39986a9012604f4748880680d704bc2b9804309ee0fc409e84e4808704bc0948093008601ac0ac84e280d704a403580a50c3a044a035c1d50087029430e812f025212a4256821b0052131407380430e2201ac028828301a21d743ec8739030a0f14047859d1f2a3d2a052c12f025202940c484c90902075601480d31a69029609781cd014a12a207ac0f506e1063e031805b1ab905ae29d8a8c81f313dc19f8a0d01f222ec50a87ff0fe2288207cca1509ee047c19f82af0442283407c80650262288209ac21b0422046a069c11f02d501ce01b857b01a601cc01b857b01a6364432688351d9e39446d3859b0be633a2057c0af006e43043ae87390af6034c6c88e450b3a07e42da40af806e15ec0698073823602142cb80730c9a2ce201bc1d5115603ec1208135113a063c03680d3006e22dc08688cb056e174424380ae83ab04d444e818f00da0a741198037116e032c069810d1caa232a09ac18f00da034c01b88b7021a232c183813511560aac32688350be239b406c88c4831f00dc10788b6806f0754069818f10fa10f44658037113a04ac03680f303b6082c694403781a6063c43e843d119604ac03680f3006e084c0ed418f840622740d68205029d00de0c788cb040a083c01b88b684271154462420f81a61ffc102887d01e603c445581db0616193476781fd1d8a227414b82751189081606980f301e222ac0ed8205116e19347678ec5113a0fc44624205919603c44558317054a1e1a101c203040a232c095878700da0a6407888aa840b034c3ff814e84070c5c0eac8ab01e2053a0adc5f3106a072a019c033016d046e0ad885f023603cc120415b82b604ac43d415b81a6083c08d824102b6220406980fb01e60c1c43c885f055617ac736415b81a6046c3e782408237075443d815b10ee0c2422f80d30c9a3644658811a83ab080c102906f01e221e418b82a503aa034c10288870c4e0cfc5424205840a06b443b42058426221c095885f02b621ec069820510f20fc43f288808427056c43d82051a5221e4105c7550d5239da0adc0d30416217c10988871a521d6c37d826f02b62202109c10d01a5082e069820b041f0434443420b856e121c10580af01a5082e06985cd0ba2423c443420581e2080e095885e815f125441a405181e202bc02880d3025203ec078800683fb19341984135826a034a0efc1df0212040c53341df953604045a7407780ee11120eec219041d06de0978a0a8357047c05b41a1834216b40cd418f8bc2077a0c3c6490c8505a6143805082bb106402840879e761e5c043414986321e1c3ab8b5a826f28ac5148137145d04e64b388e5044e25a208fc191011a072a08dc2130c85044e05e806d07920144069818f0812001c08d8d7b01f6120c02880d300da0aa410d86930afa177c08f84ad0ba234a43ad875d1b561ce4089411f875a3d8c28a81ab02b9046e05e805101a6063c18380070792102428c8e330b9e1d6c3ae8dab0e7203ec24182a90227086c3fa40e380a2034a05ec0bd0902049403640bd822602f4489806d0902046c04680011d0a24f448182b10632077410485a10d7a094c35186b5093a250a05ec06d090202f4439816d023d02f607180071256024c05e40e3890201b407d811f10e6038c097892a81c71934872830901c5047e48f8481023e23c4181806d02360234000893d12060ebc1048516823f1204036812500da120408f891f02da044a08fc00712560c3c10e89470bea09dc003808d1206) (ReplayFast.packedGroup 6 0x3b612480e9070a0de40c48d5f042e047c06b822e81d3053402b40d7837a06ec0ff40bb86560512058c0b12102000c0c08aa481632edc55b817f187902b600e8913025206444534073812a2c02011c05b015a02ec0c1802318c5018e323864503ca018c13940238222035c05d8c59070203fc628802318922d4c219849101621c2a011c45f0222035c05d8c59029a11946248b5318de10cc011829317f601042a780e901621a1c0398c7104ee18fc0b185a118d502c601186ff06aa14bc2948ba718d2071c0584073822e02ec0c181d11e7e31b4638817300e641ca074c46518de117c1b880f10da61bfc1aa85250a5614a46368c691fc2117463840d78716316405dc05b003a0f9422f838703060e5405d8c57189e11946308e2501e23cfa05dc05b015b093c083405b81e6057402d4073802a376202bc0a5041d00760c1801c804302fc80b8533002a179200ec021003a045c0fe830b00ae015438d82288043007408b8284803b03cc056801d004202ec125821303c609ac12b82331ba60614052815d15e6076c69c807304363972039c08500e6042205dc2c5003a0a12010c15901e602b41cf801d066a0b14102802105da1a02030c0a504d500760ac8ecb023e03c411180ed00c200742e186b2803b02b400e83a1029a0e7c1b380e90a1604848058c76803b007419282c5058e03cc6b0851320160bc4030c11f00c2140a00ec0bb01e602b46b0810d0446007205dc24901e60cac6b085110a260dd409080bb065205b46af80ad01ae0e8c07180ef107612fc21580150a1e337c5c940ef815a1b7c2c6826081af0cac08f810706ea02b41bb8cb8817f142c7f440ad815a08ea017caad012a2c1c0178dc4815b03c4079825a802b084c0e6818502d2073406e801503b2178c06b81850232081c07780bf01e210fc7d583c104ba045c02a8773034e0a3c0308193061e278c056419382aa147a00ac185039a041410380dd017e0e2c1af8389024203b416180150e360f046e280610396382c05681351cb903be06e80bf039a061412f823f043a109411080ef092e178c1af8377002a11e40af8192834f1c6c0e541a193d627bc3f889e8817f053405f41159a520a7c08a419984ea297c3a8414b872e092209bcc09186e05e45584133825604ca02dc11f0306015c02d85ff023700b47714109839e066408d4107820e0ffc10a4107820e0ffc09b806d0306095c0844137820e1034083840311a602bc0958280820f04dc1408037081228bc1ff815902920c1c0834137806e0c740db4107833e06240c18a29020e04da084c403081a234c07888ad0502060c1ff823101e6233422a87c6820704bc49140d7830a035c199407388fe121c036807311b103961a88683029502760ae811f0306067c04e80e5072e040c10882d316ba30f42d88c888207166c081815d023e31b42d88cc48207009415f8191023e0b4c73c883881cb060c0cf80e50206047c0ae81ab0306009404e819102120b4c2d881de8207060c012809d034e040c08f815d03560a8455081a1053a112480c83a88543047c2d88159155d040e0ae811f05a62d7408185b115350a762d88ac68207040c559410982ba0b4c084802f02850426080810916bd027604e81a78306067c072409d8532064404e818305a6069a14cc183004902761cb819f0306057408f809d053233742cd816d05a62d7464b4299837e0a6408f8c68853308640ac88388217042c5bf428f804e3712081c10314d503de07b877a851712f46ff82b285132b04561846515890a1e103859a850b056419a41b7881210340db417197fa05d45534043808605fc0b88a92850702946964281850200dc2048a0a8503103420188b884431094137415f830a057a02dc05b044109f60ba800284f7047c36c418f823e08ba00ec55f003900a60c7802884f31ffc014415b82b600a213ac2f50051061e0c3802883fb07f40144273a19a00a2137cbc7005109ae8748028817f02fc01441c5838a00a2092c1250051099e353802883b7076c0144127824e00a2132c2d70051098e15c802881b30364014411d823a00a2110c2210051097e727802880430084014425d86d600a212bcdc90051094e742802884a310f4014424f867e00a2125c4b7005109265728028848f1ecc01442459d0600a2121c85d005108fe4288028847720d401442398fba00a211bc3b7005108ce7228028846337dc014422da11e00a2115d0ab0051088e7628028843b126c01442159da600a2109cecf0051084675d8028841f3abc014420b9c3a00a2103ce630051081671a8028840737d401441ff9bda00a2086c10d0051078e6c8802883c3357401441d5892600a20e6c49f0051067e24e802883131264014418589ae00a20c1c4a3005105ce324802882db193c01441598c9a00a20a6c4130051052627f8028828b13f4014411989f600a2082c4f90051038e27a802881a713cc01440cf89b600a2052c4d90051027e5ae82d303510276638809f1991024e014855d09b21e240a680e0809f0fcc2a380f4804b00a40368417023e009402780b7024a001c049808d013a029462e80d30b42033a052c029082e0c140734093805201b40928092804b00a4036841709b21ecc014806d004a024e0278417023e02dc03e8093073a2f2c0878d611da619fa049c02900da105c08f804f016e)) (q (ReplayFast.packedGroup 6 0x31cc800801f009e31d42958018807700a41278027076600f40a681890006214c003804d008e01640bd8bf5009e2ffa01cc1c70a7a00a412780270076054c2a18ef304b200e471581e10cfe08b401282d11e9236e201dc19f049e06d401d8bd50083078c0d8403b8b0e06d40e38029049e009c1d980391b5e3144580822b18b202640278c6b0ab208ec0d8403380522a9c0e38033071a2a92019c02700522a7c0198039829a0e72019ca8900820ecc019814d15522a84053804e80672f541f08aa717fa14dc0ba8066804b093c00182d100520534013800f05a60ecc01c83e70076009411a8d0d073a36541d481d7073609dc021808900660d443638685027a05d4080805d168d010e2d88042807705340078029049e000c16982d1046a3434013839d00720f9c6ca83a903ae0e6c11e8277076604d4044803306a203943638685027a05d45fe85ab0afa2ffc0f985a30092065c5a38101017900e6014814d004e18da008c1a50111003e127800305a2038416940038052053400880030396063c0f5800f007202941c6810480732f646878de0801f004400181cb031e07ac127800f023e00a40138077029a0e7406b89e51a1e2d740cc80a30171000e0078011029a00a4013803900de00ec0b2804b1b8238ac3b58051000501be014807e80a305fc77a404b873a332c05840039b8238ac3b5800303023fe461c403b842e01bc3a181f70a6e154c3c74039801e00440a68029049e009c1d980390096085c03785370aca144402882350075016609b803f00b101460378853042e2d7480c8097026e00fc027805100b1012e6c3804a80b330dc61c804f1881012e01c800f0052009c0a683b3073a012c0d581dd18a200fc0d48b010f3202640278c6a80970f7c087403980521d0401e400f829a093c0148027002200e45ae804b001e293c0c4805900ff112401e4059846a072c0c781ed03d20c3c14a85590fb5003e5ae823504f6016403f88530f322a846e0800e80ff0fcc2d78a9e80b32aa40be817715062b5c6e08a9480970afc15d8922807300a40a6804b156600e454d8ab717aa16c455c403d842e335c037403983de072a008c039039607bc01c818f049e06540a68029004e00445588c7f190a16ac6408c83037a388c5d981751811004601c818f0396047c1278195029a00a4025803d00b2322c008886b01322c4464c90a3166e1fba008c24f032a0534645811f03f200a40138077081207ac433886d10ca1fbc18b80d7037a1eec0088de104aa065c4394059849e00e40e581950052053402c81eb19121de44f24059807e0ecc051804e809705345598abb0b562adc0898ab8807b012c12781950072063c0e5802903d600f43f7404b8072013401f818f039600a40a683b3009e07ac4f2803d8372035c1ae81a31bc100e612781950052009c0a6804b00fe01646208a9b186e30e401e803880ff00a403f83e10a6e14040fa806e80ff05340148027073a02c410b835b0a8601f4049405980a201fc02c81a880ff16bc42940599b8216bc0e14051957605fc0bc8c9917763704608404b849e06540a6804b007a04d410d82191152014445c8029004e01dc45d814d149e06243e384e9078501460d490131a7d00f60a68029004e0ecc54d8c37187200fc01e8c4107e6151c07a8097035216ac8098c3f038e01ba01ec14d1872009c61b802915360ecc5278189187a0e342ec8c350a4a14dc79f801f16ee01bc62286c7007a152c5b78f128097093c0ca814d0052009c0ee8a9b186e30e401c8c410a0234c41f08216807300fc1d983f30a8e03d40268919033a23ea014c24f007200a436440398052093c0a680a500a61dec00586cd02ce00c410782d080630534052810500a61dec060838f072e047c28f856d010607fa014c14d014a091c127814d0ada00a408f805906ba099c22c82430c1a415c0f381ef0062400c1328647023e0a442df82f104e20ca40e0863b062900c6014814d014a02ec127802905a60b4411a8d0d031d00a60a68029071e0912014c14d014a083c127814d00620234013824f0296075c04f80510ada00a482b807f0a3e0b4413b83b3026a00e4025405185a6014204fc24f029a02347d6826708b2415c0a5844903e2027c33e82711f2a03aa04fc24f013d011618382f9000100e60b783510d8e1a14106812d17f500c62b683e68057060c0824027829a009c1bc8244804f009c018802b029a078401c82630ac605340528183070a011407782d105a60d1c070c18f1a1e072a01cc02703fe00c4015814d014a161c0708039070a011407680ef81760d1a070c1251abd00e60a6826303c100c62aa837b1c5607fa013c0e1007200c4015818f004e09240c48d5f068d03b60c78346804f063c0a6837d070a009c0768225022e03cc6af851e81db0e1412940e1803a03841c282531f59038601c802b049205640c48d5f0eb100c6018803987060922018c031070a0922018c0310056053405283a30312357c5ec8183068e02ec01c402b805600c61bc824880570384076814d020e00c41d181170056094c02c40318a0e00c42af855b029a03bc0c181091de605141168fd6828b060c283811996f20b42084c23b049a0b4a018c1ff0062055c3cf8154820f0534052810503123582077c0a501dd03860a680a50aaa0dec29b80e101df0eac67581c704cd) (ReplayFast.packedGroup 6 0x3400a820b1b4e002400887af0159005600081590c8a000c41e823b0be2043400e82411eb213a40c28e9500122362009c001000a05643228003107a167411d810d003a00dc54884e903b6082c239800d050e049c172400d800205643228309217e00e40fe8f99045219a40ad8f26801300040868003015d00160008009000600dc14088b9074e004c0fd86170af6134400a824109d2001403684870042356c3de8071026200f435b887b00d222ec20e84210846000400181850a5a12fc12084e9006e0e9c39f8a0510762a441fb85671fc2167c1b680b3001a067c5ed8035008100860008003006e00240fd87552181001600080091172005412084e9000600dc00981fb09a2185c1d3828103060c1c86087bd03161d541a488bb0d6e1074013826f01ba0354002858d1ac200840e240158002000c01b8009002607ec26888b9074e0a043de802d002a226c58a80fb115100b600083490012031c01688bb019a00fa00ac0010012005401fc0f310cd00560008009002607ec0018037117201c443d830f026201941d382810f7a0d2400a8185084a08dc016852d04d200fc0e940158002002400981fb060e058445d4013800200240a088bb033e081a004c0430002000c01b84d301e2060c00982e1062e22c4079871b048209e44568009027e0e9c27480db06be1d5435b841d04dd004e000800301e2011c13c80f3027e09043b086c3001200540098898801300040788003027e1d6c37d8037116a15ec2698009030622bc2e7804a808f000413c80f3048217d40248047114e10d438a4047809209e40008015008e234a024c001054a000c01b84d30af60122025cd1f08fe048c5958e011651012610c862c80130124001831d01e20b2c004404980060124004c00905b600c2024c001002a012414b8219009623344568279062e16ec469404b800201940018015006e02d4023c001030603cc12084e9040e000402383c311b101260008003010a0c3c819823505863ffc14d4047800203c445a4043829e000e1248003025600040c1847b00060c74435819f10da133c00c88730086185c3aa875d0dda1ce40238321031a03ec12084e9083e1ae423383f507de16e2023c0010eb636ac0c1819f10da006443985cf08f6185200cc14d0429000e09280010482006407480030bf6061c0fd80470306067c433803d1175011e000801901d2000c2fd818703f6185c45c80bf0a260904052814d1e720d241ac88bb08fe107c10f84cd19a210dc6cf80c50ded011600080c8803303a400088a9049e219c1558125003207ec0b981ad11360b3425580cb16d900660008125048222a42fa824f10ce006410188ba80330aac00c4043800221b47038872808306141ea4035833e00d201fc1d502bd00f618382268077067c437403982b23fca019c01d01f100c60c18120805b0754110402987ce01b2013c18508a5007e05280aa8033037c16a8e6c801700640058a0c8033000407889e901fe03cc00c85f51426005408a89c68017000407889e901fe03cc00c85f514260aa40a3400582224042000c005001603dc11c825305320494052808d023a016c0ae8143042a056421f80fd01863d6400f80010276009c03e80a907b6011412e80e70052080409c4027800a002c07b823902b2016c0ae808d02ce047c05b82d10061007e00280a5001603dc092805b1eb208e40ac814304a60a640ae811f057a007c013802901a20b440d4402982ba047c054805f0335009e002808d14f6000a00fc2090275002e0ae811f00a601ec05b400582ba047c00281590476095c45e83610eca3f82002c005019e057408f800b01a6007c05b802701ee01e42cb811f02ba001400580d3003e02dc01380f7013a00a47e6828d0c8500a60058027000a0474067815d01a6007c07b802d03123db46b0839d1096190a013c11f02ba001400580d3003e02dc045818900b6023404380fd0182009c04e82b50c61009e2b781c88017002c02d808d023a0574045802700a606541688515087e0dcc1cc836702d614040d74027800a033c02d806d02ba047c01380b7087e002403a8597005204cc080810a80530014067859700b601b4099808f14e1002e0ae80f701f6014c08d400582ba0414002802901390016019800501ee002c0ae824700720ec42b88b2680730014035403382ba091c08e805b023e00cc0df873f01fa022c3bd883b051a17ec13685090bca3f3405b403382ba091c082808d023a016c25f847104fe03f2014c15d048e047450281bf051612fa013c15d07360474129802d10ad009680c879f1b29007e0ae814901520e5c02981431666048c5c140198f8e001e00e8006802302bc45a400f8bf6000e014800f004e05341d0839b0a6a00441278a4f0aca000c288811880230184007c14d00ae00a40078027150e067c127800305a21b342388282801f05341c680e9001e000c00c80291f5614c46c483a9004a039c021808902e216ac00840198a6e0e342b280192146035c0078829021a19fa00cc5370aca154c00c801f0476000a00cc5370aca154c0a68dc1071a00cc01481c70356006411d802503b900ce2bc8537071a15940ff85531b2a06cc11d824f0362000a00fc537049e05341c683e707c236540d98040803300cc01383b3007600e46298bfd18d200fc0a6838d0a6e0f8462d83e71896))) (q (q (ReplayFast.packedGroup 4 0x191c69c81ef180600045568031007631bc583802504f90056078800e8027060c007c007002601b2003c14d0026000c052802b003e09140cf8189001e006405e80070b362434829801500422d74646401984a2003e00c801f001e000c00980a5005609140c4801f1e7e3f842c980150042011c014838f071a00f4563401f8006004c052802b003e1b0401780210c8605cc32380bd0b3a129c01688e4803f000c00980a5005600bc122847b033e0624020864302e6191c01380bd000e166c183801f005a249200fc6170042173c2668c5f1c660fb400f4007814a00ac00380fd1efa0112017c013000602940158014803b000c00883fd0c8d000e009801d000601b2002c005006e00d45314007861e343c02181508007049400340018006000401740498342000a00dc0010035011e0008080808b000481c404380021aca020c0010f8d00fe0008dd0807b2c8c001403b812a000a01cc001012100de0508002806b026c001402d825e000a013c21b000500862048002802b040c00140138252000a008c003043601540d38022801b060c02a803b119e079413940098e7e33bc41d4005800601cc552400380020024002810d000602bc4694009800a04340ac801d0012115c06c80448013000400986eb1aa61ba43518005021a0564001801d00da) (ReplayFast.packedGroup 3 0x1ce400d8019000200fa00dc013077e00ec144401980262cb458f8a4d1636118c1de83b50e1d003600780030022097400d8b3100762b6a002c0151e7e38940024009801e001c00c40058006003c0038005003e10fc004800d034d002e00980070006003c103802d0015001600a800f000e009c7f08f3f003e008c0108025030a002401f86590aa60012012c00f004e007c01080230c7e004c003843f008600e403188568043005400780071e7e1c6c21f80091c4a003200fc015000601043218fe11e66170c010847f003d0086013801318cd007e0078223005a00ca00cc0e3001212fa000c003002a001c00780270022)) (q (ReplayFast.packedGroup 1 0x540038001008217d4103802d00910006001800f000e004c01382070082007c0028647003a16745e583ff0012002c008841d001a0d8c1c485b9002e) (ReplayFast.packedGroup 0 0x101e6003a000c0130006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26042 : (runProg 6 (evenMask 217) (s26042,get4 s26042 0) p26042).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 58] [60] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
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
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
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
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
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
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h56 h60 h64 h78 h79 h80 h84 h100 h103 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u127 (R u93 (R u79 Z1595 79) 93) 127)
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u79 Z2424 79) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u60 (R u56 (R u20 Z2646 20) 56) 60)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u75 := (R (R (R (R u79 (R Z773 u77 77) 79) u80 80) u95 95) u111 111)
  have u71 := (R (R (R (R u79 (R Z774 u77 77) 79) u80 80) u95 95) u111 111)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u7 := (R u71 Z300 71)
  have u11 := (R u75 Z512 75)
  have good : Claims4 f s26042 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4452,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u56 Z1205 56),Z5688,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2032,Z7575,Z2032,Z2032⟩,(R u127 Z3044 127)⟩,⟨⟨(R Z294 u78 78),Z4806,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1385 u11 11),Z6801,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2246,(R Z7699 u52 52),Z2246,Z2246⟩,Z3471⟩,⟨⟨(R u16 Z576 16),Z4974,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1507 29),(R Z6976 u52 52),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2490 49),Z3718⟩,⟨⟨(R u20 Z1003 20),Z5501,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u100 Z1851 100),(R Z7280 u52 52),(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2754,Z4016⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4545,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1230,Z5736,Z1230,Z1230⟩,⟨(R u45 Z2095 45),(R Z7606 u52 52),(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u16 Z370 16),Z4831,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u20 Z1418 20),Z6821,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u100 Z2283 100),Z7723,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3543⟩,⟨⟨(R Z617 u80 80),Z5003,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u16 Z1623 16),Z7009,(R u16 Z1623 16),(R u16 Z1623 16)⟩,(R u113 Z2519 113),Z3760⟩,⟨⟨Z1116,Z5537,Z1116,Z1116⟩,⟨(R u100 Z1869 100),Z7503,(R u100 Z1869 100),(R u100 Z1869 100)⟩,(R u56 Z2797 56),Z4066⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4631 u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1321,(R Z5823 u103 103),Z1321,Z1321⟩,⟨Z2165,Z7639,Z2165,Z2165⟩,(R u127 (R (R Z3259 u95 95) u125 125) 127)⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z4857,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,⟨Z1440,Z6839,Z1440,Z1440⟩,⟨Z2329,(R Z7803 u52 52),Z2329,Z2329⟩,Z3617⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5037,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7209 u52 52),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2557 113),Z3854⟩,⟨⟨Z1136,Z5587,Z1136,Z1136⟩,⟨Z1945,Z7523,Z1945,Z1945⟩,(R u113 Z2921 113),Z4099⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4737,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1348,Z6723,Z1348,Z1348⟩,⟨Z2191,Z7665,Z2191,Z2191⟩,Z3339⟩,⟨⟨(R Z506 u78 78),Z4952,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u29 Z1476 29),(R Z6877 u64 64),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2363 109),(R (R Z7836 u52 52) u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3675⟩,⟨⟨Z954,Z5445,Z954,Z954⟩,⟨(R u100 Z1754 100),Z7241,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u113 Z2616 113),Z3879⟩,⟨⟨(R Z1172 u7 7),Z5633,(R Z1172 u7 7),(R Z1172 u7 7)⟩,⟨Z1970,(R (R Z7556 u52 52) u64 64),Z1970,Z1970⟩,Z2991,Z4352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4496,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u56 Z1210 56),Z5700,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u56 Z2040 56),Z7579,(R u56 Z2040 56),(R u56 Z2040 56)⟩,(R u60 Z3062 60)⟩,⟨⟨(R Z299 u78 78),Z4813,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u75 Z1394 75),Z6806,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u60 Z2254 60),(R Z7706 u52 52),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3505⟩,⟨⟨(R u16 Z582 16),Z4982,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1527 93),(R Z6981 u64 64),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2507 113),Z3724⟩,⟨⟨(R u93 Z1070 93),(R Z5513 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u100 Z1856 100),(R Z7286 u64 64),(R u100 Z1856 100),(R u100 Z1856 100)⟩,Z2777,Z4024⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4591 u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1250 u84 84) u120 120),(R Z5789 u103 103),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R u109 Z2116 109),(R Z7620 u52 52),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3195⟩,⟨⟨(R u71 Z380 71),Z4838,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨(R u60 (R u20 Z1422 20) 60),Z6825,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u45 Z2299 45),(R Z7735 u52 52),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3572⟩,⟨⟨(R u16 (R u14 Z788 14) 16),Z5007,(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨Z1647,Z7017,Z1647,Z1647⟩,(R u49 Z2528 49),Z3764⟩,⟨⟨Z1120,Z5553,Z1120,Z1120⟩,⟨(R u45 Z1886 45),Z7507,(R u45 Z1886 45),(R u45 Z1886 45)⟩,(R (R Z2836 u103 103) u120 120),Z4078⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4655,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z1329,Z5845,Z1329,Z1329⟩,⟨Z2175,(R Z7646 u52 52),Z2175,Z2175⟩,(R u127 Z3293 127)⟩,⟨⟨(R u14 Z466 14),Z4871,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R Z1460 u84 84),Z6858,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z7807 u52 52) u64 64),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3633⟩,⟨⟨(R u20 Z894 20),Z5049,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1712,Z7216,Z1712,Z1712⟩,(R u49 Z2588 49),Z3860⟩,⟨⟨Z1141,(R Z5600 u103 103),Z1141,Z1141⟩,⟨Z1953,(R Z7533 u52 52),Z1953,Z1953⟩,(R u113 Z2934 113),Z4104⟩⟩,⟨⟨⟨(R u14 Z256 14),Z4742,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1353,Z6753,Z1353,Z1353⟩,⟨(R Z2212 u11 11),(R Z7673 u52 52),(R Z2212 u11 11),(R Z2212 u11 11)⟩,Z3353⟩,⟨⟨(R Z510 u78 78),(R Z4958 u103 103),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z6911 u52 52),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2393 45),(R Z7847 u64 64),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3682⟩,⟨⟨(R Z984 u84 84),Z5458,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1765,Z7245,Z1765,Z1765⟩,(R u49 Z2682 49),Z3975⟩,⟨⟨Z1178,Z5654,Z1178,Z1178⟩,⟨Z1974,(R Z7560 u64 64),Z1974,Z1974⟩,(R Z2995 u124 124),(R Z4391 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4524 u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u56 (R u20 Z1214 20) 56),Z5720,(R u56 (R u20 Z1214 20) 56),(R u56 (R u20 Z1214 20) 56)⟩,⟨(R Z2052 u36 36),Z7584,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R (R u71 (R Z349 u67 67) 71) u103 103),Z4819,(R (R u71 (R Z349 u67 67) 71) u103 103),(R (R u71 (R Z349 u67 67) 71) u103 103)⟩,⟨(R u75 Z1402 75),(R Z6812 u52 52),(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨(R Z2264 u36 36),(R Z7712 u52 52),(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3531⟩,⟨⟨(R u75 Z593 75),Z4986,(R u75 Z593 75),(R u75 Z593 75)⟩,⟨(R u93 Z1533 93),Z6988,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2511 113),Z3735⟩,⟨⟨(R u93 Z1083 93),Z5519,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u100 Z1860 100),Z7493,(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R Z2781 u120 120),Z4030⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4599,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1254,Z5796,Z1254,Z1254⟩,⟨Z2150,(R Z7629 u64 64),Z2150,Z2150⟩,Z3199⟩,⟨⟨(R u71 Z389 71),Z4843,(R u71 Z389 71),(R u71 Z389 71)⟩,⟨(R u60 Z1426 60),Z6830,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2306 45),Z7761,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3579⟩,⟨⟨(R u16 (R u14 Z792 14) 16),Z5023,(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨(R (R Z1655 u80 80) u95 95),(R Z7025 u52 52),(R (R Z1655 u80 80) u95 95),(R (R Z1655 u80 80) u95 95)⟩,(R u113 Z2549 113),Z3823⟩,⟨⟨Z1125,(R Z5561 u103 103),Z1125,Z1125⟩,⟨(R Z1920 u103 103),(R Z7511 u64 64),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u56 Z2856 56),Z4088⟩⟩,⟨⟨⟨Z178,Z4668,Z178,Z178⟩,⟨Z1337,Z6387,Z1337,Z1337⟩,⟨Z2182,(R Z7654 u52 52),Z2182,Z2182⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨(R u14 Z478 14),(R Z4878 u103 103),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R (R Z1464 u84 84) u124 124),Z6864,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u45 Z2337 45),(R Z7820 u52 52),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3642⟩,⟨⟨(R Z930 u84 84),Z5424,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1734 u36 36),Z7230,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u113 Z2602 113),Z3866⟩,⟨⟨Z1145,Z5606,Z1145,Z1145⟩,⟨Z1962,Z7542,Z1962,Z1962⟩,(R u60 Z2959 60),Z4314⟩⟩,⟨⟨⟨(R u14 Z264 14),Z4746,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1357,Z6759,Z1357,Z1357⟩,⟨(R u75 Z2219 75),(R (R Z7677 u52 52) u64 64),(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z3403⟩,⟨⟨(R u79 (R u75 Z544 75) 79),Z4964,(R u79 (R u75 Z544 75) 79),(R u79 (R u75 Z544 75) 79)⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),Z6948,(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125)⟩,Z2472,Z3688⟩,⟨⟨(R u20 Z990 20),Z5476,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1788 u36 36),(R Z7256 u64 64),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u113 Z2719 113),Z3992⟩,⟨⟨(R u71 Z1186 71),Z5673,(R u71 Z1186 71),(R u71 Z1186 71)⟩,⟨Z1982,Z7567,Z1982,Z1982⟩,Z2999,Z4403⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4532,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u56 (R u20 Z1219 20) 56),(R Z5727 u103 103),(R u56 (R u20 Z1219 20) 56),(R u56 (R u20 Z1219 20) 56)⟩,⟨(R u100 Z2074 100),(R Z7591 u52 52),(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z366,Z4826,Z366,Z366⟩,⟨Z1414,(R Z6817 u64 64),Z1414,Z1414⟩,⟨(R u100 Z2273 100),(R Z7719 u52 52),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3538⟩,⟨⟨(R u75 Z600 75),(R Z4994 u103 103),(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u29 Z1555 29),Z6996,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2515 113),Z3741⟩,⟨⟨Z1107,Z5533,Z1107,Z1107⟩,⟨(R u100 Z1865 100),Z7498,(R u100 Z1865 100),(R u100 Z1865 100)⟩,Z2785,Z4043⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4615,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1287 93),Z5805,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2158,Z7635,Z2158,Z2158⟩,(R Z3207 u125 125)⟩,⟨⟨(R (R Z429 u11 11) u13 13),(R Z4851 u103 103),(R (R Z429 u11 11) u13 13),(R (R Z429 u11 11) u13 13)⟩,⟨(R u20 Z1430 20),Z6834,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u109 Z2314 109),(R Z7797 u52 52),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3613⟩,⟨⟨(R u16 (R Z802 u15 15) 16),(R Z5030 u103 103),(R u16 (R Z802 u15 15) 16),(R u16 (R Z802 u15 15) 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7030 u64 64),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2553 113),Z3829⟩,⟨⟨Z1132,Z5570,Z1132,Z1132⟩,⟨Z1937,Z7517,Z1937,Z1937⟩,(R (R u56 (R Z2865 u52 52) 56) u64 64),Z4094⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z4702,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨Z1344,Z6603,Z1344,Z1344⟩,⟨Z2186,(R Z7661 u52 52),Z2186,Z2186⟩,Z3331⟩,⟨⟨Z499,Z4887,Z499,Z499⟩,⟨(R u29 Z1470 29),(R Z6871 u52 52),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2357 109),(R Z7826 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3649⟩,⟨⟨Z934,(R Z5435 u103 103),Z934,Z934⟩,⟨(R u100 Z1749 100),Z7235,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u113 Z2612 113),Z3875⟩,⟨⟨Z1155,(R Z5626 u103 103),Z1155,Z1155⟩,⟨Z1966,(R Z7546 u52 52),Z1966,Z1966⟩,Z2979,Z4334⟩⟩,⟨⟨⟨Z285,Z4801,Z285,Z285⟩,⟨(R Z1381 u11 11),Z6795,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨(R Z2236 u111 111),(R Z7681 u64 64),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3454⟩,⟨⟨(R u79 (R u75 Z551 75) 79),Z4970,(R u79 (R u75 Z551 75) 79),(R u79 (R u75 Z551 75) 79)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z6965 u52 52),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,(R (R Z2483 u80 80) u111 111),Z3708⟩,⟨⟨(R u20 Z995 20),Z5488,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u100 Z1846 100),Z7267,(R u100 Z1846 100),(R u100 Z1846 100)⟩,Z2734,Z4006⟩,⟨⟨Z1201,(R Z5680 u103 103),Z1201,Z1201⟩,⟨(R Z2000 u7 7),Z7571,(R Z2000 u7 7),(R Z2000 u7 7)⟩,(R u127 Z3037 127),Z4426⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4462,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z1206 20),Z5691,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u56 Z2033 56),Z7576,(R u56 Z2033 56),(R u56 Z2033 56)⟩,(R Z3049 u124 124)⟩,⟨⟨(R Z295 u78 78),Z4807,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1386 u11 11),Z6802,(R Z1386 u11 11),(R Z1386 u11 11)⟩,⟨(R u60 Z2248 60),Z7700,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3495⟩,⟨⟨(R u16 Z577 16),Z4977,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z6977,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,(R u49 Z2492 49),Z3719⟩,⟨⟨(R u20 Z1006 20),Z5509,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u100 Z1852 100),(R (R Z7282 u52 52) u64 64),(R u100 Z1852 100),(R u100 Z1852 100)⟩,Z2768,(R Z4019 u103 103)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4546,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1235,Z5738,Z1235,Z1235⟩,⟨(R u45 Z2096 45),(R Z7611 u64 64),(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u16 Z371 16),Z4832,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1419,Z6822,Z1419,Z1419⟩,⟨(R u100 Z2286 100),Z7725,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3564⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R Z5004 u103 103),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R Z1628 u64 64),(R Z7010 u52 52),(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u113 Z2521 113),Z3761⟩,⟨⟨Z1117,Z5540,Z1117,Z1117⟩,⟨(R u100 Z1870 100),Z7504,(R u100 Z1870 100),(R u100 Z1870 100)⟩,Z2803,Z4067⟩⟩,⟨⟨⟨Z141,(R Z4632 u103 103),Z141,Z141⟩,⟨Z1322,(R Z5830 u103 103),Z1322,Z1322⟩,⟨Z2166,Z7640,Z2166,Z2166⟩,(R u127 (R (R (R Z3260 u95 95) u111 111) u125 125) 127)⟩,⟨⟨(R u75 (R u65 Z447 65) 75),(R Z4868 u103 103),(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨Z1442,Z6841,Z1442,Z1442⟩,⟨(R u45 Z2330 45),(R Z7804 u52 52),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3619⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5040,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7210,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2558 113),Z3856⟩,⟨⟨Z1137,Z5593,Z1137,Z1137⟩,⟨Z1946,(R Z7525 u52 52),Z1946,Z1946⟩,(R u113 Z2927 113),Z4100⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4738,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1349,(R Z6725 u52 52),Z1349,Z1349⟩,⟨Z2194,(R Z7667 u52 52),Z2194,Z2194⟩,Z3341⟩,⟨⟨(R Z507 u78 78),Z4953,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u29 Z1477 29),(R Z6880 u64 64),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2381 u78 78),(R Z7840 u52 52),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3677⟩,⟨⟨Z962,Z5449,Z962,Z962⟩,⟨Z1755,(R Z7242 u52 52),Z1755,Z1755⟩,(R u113 Z2617 113),Z3881⟩,⟨⟨(R Z1173 u7 7),Z5638,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨Z1971,Z7557,Z1971,Z1971⟩,Z2992,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4519,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u56 Z1211 56),(R Z5717 u103 103),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u56 Z2044 56),Z7580,(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u60 Z3068 60)⟩,⟨⟨(R u79 (R u71 Z328 71) 79),Z4814,(R u79 (R u71 Z328 71) 79),(R u79 (R u71 Z328 71) 79)⟩,⟨Z1395,Z6807,Z1395,Z1395⟩,⟨Z2255,Z7708,Z2255,Z2255⟩,Z3506⟩,⟨⟨(R u16 Z583 16),(R Z4983 u103 103),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u93 Z1528 93),Z6984,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2508 113),Z3726⟩,⟨⟨(R u93 Z1076 93),Z5514,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u100 Z1857 100),(R Z7291 u64 64),(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z2778,Z4026⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4592 u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1251 u120 120),(R Z5790 u103 103),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2133,(R (R Z7622 u52 52) u64 64),Z2133,Z2133⟩,Z3196⟩,⟨⟨(R u71 Z382 71),Z4840,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨(R u60 Z1423 60),Z6826,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2300 45),Z7741,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3575⟩,⟨⟨(R u16 (R u14 Z789 14) 16),Z5010,(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨Z1650,Z7019,Z1650,Z1650⟩,(R u49 Z2530 49),Z3765⟩,⟨⟨Z1121,Z5554,Z1121,Z1121⟩,⟨(R u109 Z1905 109),Z7508,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u56 Z2843 56),Z4079⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4656,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z1330,Z5855,Z1330,Z1330⟩,⟨Z2176,Z7647,Z2176,Z2176⟩,(R u127 Z3294 127)⟩,⟨⟨(R u14 Z471 14),Z4874,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R (R Z1461 u84 84) u124 124),Z6859,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2334 45),Z7810,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3637⟩,⟨⟨Z908,Z5420,Z908,Z908⟩,⟨Z1729,Z7220,Z1729,Z1729⟩,(R u49 Z2589 49),Z3861⟩,⟨⟨Z1142,Z5601,Z1142,Z1142⟩,⟨Z1956,Z7539,Z1956,Z1956⟩,(R u113 Z2939 113),Z4114⟩⟩,⟨⟨⟨(R u14 Z261 14),(R Z4743 u103 103),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1354,Z6756,Z1354,Z1354⟩,⟨(R Z2213 u11 11),(R Z7674 u52 52),(R Z2213 u11 11),(R Z2213 u11 11)⟩,Z3355⟩,⟨⟨(R Z511 u78 78),Z4959,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1485 93),Z6912,(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2435,Z3683⟩,⟨⟨(R (R Z985 u67 67) u84 84),Z5459,(R (R Z985 u67 67) u84 84),(R (R Z985 u67 67) u84 84)⟩,⟨Z1782,Z7246,Z1782,Z1782⟩,(R u113 Z2708 113),Z3976⟩,⟨⟨(R u71 Z1180 71),(R Z5655 u103 103),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨Z1975,Z7561,Z1975,Z1975⟩,(R Z2996 u124 124),Z4395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4527,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u56 Z1216 56),Z5723,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u100 Z2067 100),Z7585,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R (R u60 (R Z3077 u52 52) 60) u64 64)⟩,⟨⟨Z353,Z4820,Z353,Z353⟩,⟨(R u75 Z1406 75),Z6813,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2269,Z7715,Z2269,Z2269⟩,Z3533⟩,⟨⟨(R u75 Z594 75),Z4989,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨(R u93 Z1535 93),Z6990,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2512 113),Z3737⟩,⟨⟨(R u93 Z1088 93),Z5521,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u100 Z1861 100),Z7494,(R u100 Z1861 100),(R u100 Z1861 100)⟩,(R Z2782 u120 120),Z4031⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4603,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1255 29),Z5797,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2151,(R Z7631 u64 64),Z2151,Z2151⟩,Z3202⟩,⟨⟨Z391,Z4844,Z391,Z391⟩,⟨(R u20 Z1427 20),Z6831,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2307 45),(R Z7762 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3589⟩,⟨⟨(R u16 (R u14 Z793 14) 16),Z5024,(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R (R Z1656 u80 80) u95 95),(R (R Z7026 u52 52) u64 64),(R (R Z1656 u80 80) u95 95),(R (R Z1656 u80 80) u95 95)⟩,(R u113 Z2550 113),Z3826⟩,⟨⟨Z1127,(R Z5564 u103 103),Z1127,Z1127⟩,⟨Z1924,Z7513,Z1924,Z1924⟩,(R (R u56 (R Z2861 u52 52) 56) u64 64),(R Z4090 u103 103)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4675,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1341,Z6403,Z1341,Z1341⟩,⟨Z2183,Z7655,Z2183,Z2183⟩,Z3319⟩,⟨⟨Z488,(R Z4881 u103 103),Z488,Z488⟩,⟨(R (R Z1465 u84 84) u124 124),Z6866,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z7821 u52 52),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3644⟩,⟨⟨(R Z931 u84 84),Z5426,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1735 u36 36),(R Z7232 u52 52),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u113 Z2603 113),Z3868⟩,⟨⟨Z1146,(R Z5617 u103 103),Z1146,Z1146⟩,⟨Z1963,Z7543,Z1963,Z1963⟩,(R u60 Z2962 60),Z4318⟩⟩,⟨⟨⟨(R u14 Z267 14),Z4749,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1358,Z6760,Z1358,Z1358⟩,⟨(R u75 Z2225 75),Z7678,(R u75 Z2225 75),(R u75 Z2225 75)⟩,Z3405⟩,⟨⟨(R u79 (R u75 Z545 75) 79),Z4966,(R u79 (R u75 Z545 75) 79),(R u79 (R u75 Z545 75) 79)⟩,⟨Z1500,Z6951,Z1500,Z1500⟩,Z2473,Z3689⟩,⟨⟨(R u20 Z991 20),Z5479,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1789 u36 36),(R Z7264 u64 64),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u113 Z2720 113),Z3998⟩,⟨⟨(R u71 Z1190 71),Z5674,(R u71 Z1190 71),(R u71 Z1190 71)⟩,⟨Z1983,Z7568,Z1983,Z1983⟩,(R u60 Z3002 60),Z4404⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4534,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u56 (R u20 Z1220 20) 56),(R Z5730 u103 103),(R u56 (R u20 Z1220 20) 56),(R u56 (R u20 Z1220 20) 56)⟩,⟨(R (R Z2080 u103 103) u120 120),Z7593,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u16 Z367 16),Z4827,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u20 Z1415 20),Z6818,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2275,(R Z7720 u52 52),Z2275,Z2275⟩,Z3539⟩,⟨⟨(R u75 Z601 75),Z4996,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u29 Z1564 29),Z6999,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2516 113),Z3756⟩,⟨⟨Z1108,(R Z5534 u103 103),Z1108,Z1108⟩,⟨(R u100 Z1866 100),(R Z7500 u64 64),(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R Z2786 u120 120),Z4044⟩⟩,⟨⟨⟨Z87,Z4616,Z87,Z87⟩,⟨Z1304,Z5809,Z1304,Z1304⟩,⟨Z2159,Z7636,Z2159,Z2159⟩,(R Z3208 u125 125)⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4852,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,⟨(R u60 (R u20 Z1431 20) 60),Z6835,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u109 Z2315 109),Z7798,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3614⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5031 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7034,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2554 113),Z3830⟩,⟨⟨Z1133,Z5572,Z1133,Z1133⟩,⟨Z1940,Z7518,Z1940,Z1940⟩,(R (R u56 (R Z2866 u52 52) 56) u64 64),Z4095⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4703,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1345,(R Z6651 u64 64),Z1345,Z1345⟩,⟨Z2187,Z7662,Z2187,Z2187⟩,Z3333⟩,⟨⟨Z500,Z4889,Z500,Z500⟩,⟨(R u29 Z1472 29),(R Z6872 u52 52),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2358 109),(R Z7833 u52 52),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3651⟩,⟨⟨Z936,Z5437,Z936,Z936⟩,⟨(R u100 Z1750 100),(R Z7237 u64 64),(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u113 Z2613 113),Z3876⟩,⟨⟨(R Z1169 u7 7),(R Z5627 u103 103),(R Z1169 u7 7),(R Z1169 u7 7)⟩,⟨Z1967,Z7547,Z1967,Z1967⟩,Z2982,Z4336⟩⟩,⟨⟨⟨Z286,Z4802,Z286,Z286⟩,⟨Z1382,Z6798,Z1382,Z1382⟩,⟨Z2242,(R Z7686 u64 64),Z2242,Z2242⟩,Z3455⟩,⟨⟨(R u79 (R u75 Z557 75) 79),(R Z4971 u103 103),(R u79 (R u75 Z557 75) 79),(R u79 (R u75 Z557 75) 79)⟩,⟨(R u29 Z1504 29),Z6971,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R (R Z2484 u80 80) u111 111),Z3710⟩,⟨⟨(R u20 Z997 20),Z5489,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u100 Z1847 100),Z7268,(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R u56 Z2748 56),Z4007⟩,⟨⟨(R u20 Z1202 20),(R Z5682 u103 103),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R Z2001 u7 7),(R Z7572 u52 52),(R Z2001 u7 7),(R Z2001 u7 7)⟩,(R u127 Z3038 127),Z4442⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4470,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z1207 20),Z5693,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2034,(R Z7577 u64 64),Z2034,Z2034⟩,(R u60 Z3055 60)⟩,⟨⟨(R Z297 u78 78),Z4808,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u75 Z1389 75),Z6803,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨Z2249,Z7701,Z2249,Z2249⟩,Z3498⟩,⟨⟨(R u16 Z578 16),Z4979,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u29 Z1509 29),Z6979,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2505 49),Z3721⟩,⟨⟨Z1042,Z5510,Z1042,Z1042⟩,⟨(R u100 Z1853 100),Z7284,(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z2769,(R Z4020 u103 103)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4547,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1241,Z5741,Z1241,Z1241⟩,⟨(R u109 Z2110 109),(R Z7612 u52 52),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z3182 u64 64)⟩,⟨⟨Z372,Z4833,Z372,Z372⟩,⟨(R u60 Z1420 60),(R Z6823 u52 52),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R Z2291 u124 124),(R Z7726 u64 64),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3566⟩,⟨⟨(R u16 (R u14 Z684 14) 16),Z5005,(R u16 (R u14 Z684 14) 16),(R u16 (R u14 Z684 14) 16)⟩,⟨Z1643,Z7011,Z1643,Z1643⟩,Z2522,Z3762⟩,⟨⟨Z1118,(R Z5551 u103 103),Z1118,Z1118⟩,⟨Z1871,Z7505,Z1871,Z1871⟩,(R u127 Z2828 127),Z4070⟩⟩,⟨⟨⟨(R u20 Z147 20),(R Z4643 u103 103),(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1323,Z5838,Z1323,Z1323⟩,⟨Z2170,Z7641,Z2170,Z2170⟩,(R u127 (R (R (R Z3261 u95 95) u111 111) u125 125) 127)⟩,⟨⟨(R u65 Z452 65),Z4869,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1445,Z6846,Z1445,Z1445⟩,⟨(R u45 Z2331 45),(R Z7805 u52 52),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3620⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5042,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7211,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2575,Z3858⟩,⟨⟨Z1139,Z5596,Z1139,Z1139⟩,⟨Z1948,Z7527,Z1948,Z1948⟩,(R u113 Z2928 113),Z4102⟩⟩,⟨⟨⟨Z247,Z4739,Z247,Z247⟩,⟨Z1350,Z6726,Z1350,Z1350⟩,⟨Z2197,Z7668,Z2197,Z2197⟩,Z3351⟩,⟨⟨(R Z508 u78 78),Z4955,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u29 Z1479 29),Z6905,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2383 45),Z7844,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3679⟩,⟨⟨Z980,Z5455,Z980,Z980⟩,⟨Z1756,Z7243,Z1756,Z1756⟩,(R (R (R Z2676 u84 84) u120 120) u124 124),Z3954⟩,⟨⟨Z1175,Z5641,Z1175,Z1175⟩,⟨Z1972,Z7558,Z1972,Z1972⟩,(R Z2993 u124 124),Z4364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4520,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z1212 20),Z5718,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u56 Z2046 56),(R Z7582 u52 52),(R u56 Z2046 56),(R u56 Z2046 56)⟩,(R (R u60 (R Z3073 u52 52) 60) u64 64)⟩,⟨⟨(R u79 (R u71 Z334 71) 79),Z4815,(R u79 (R u71 Z334 71) 79),(R u79 (R u71 Z334 71) 79)⟩,⟨(R u75 Z1396 75),Z6810,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u60 Z2258 60),Z7709,(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3527⟩,⟨⟨(R u16 Z584 16),Z4984,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u93 Z1530 93),(R Z6986 u52 52),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2509 113),Z3729⟩,⟨⟨(R u93 Z1077 93),Z5515,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u100 Z1858 100),Z7489,(R u100 Z1858 100),(R u100 Z1858 100)⟩,Z2779,Z4027⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4595,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1252 u84 84) u120 120),(R Z5791 u103 103),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z2136,Z7625,Z2136,Z2136⟩,Z3197⟩,⟨⟨(R u71 Z385 71),(R Z4841 u103 103),(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R u20 Z1424 20),Z6827,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2303 45),(R Z7747 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3577⟩,⟨⟨(R u16 (R u14 Z790 14) 16),(R Z5021 u103 103),(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨(R (R Z1653 u80 80) u95 95),Z7020,(R (R Z1653 u80 80) u95 95),(R (R Z1653 u80 80) u95 95)⟩,(R u49 Z2531 49),Z3767⟩,⟨⟨Z1122,Z5557,Z1122,Z1122⟩,⟨(R u109 Z1906 109),Z7509,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u56 Z2844 56),Z4080⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4666,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1335,Z6095,Z1335,Z1335⟩,⟨Z2178,Z7648,Z2178,Z2178⟩,(R u127 Z3300 127)⟩,⟨⟨(R u14 Z472 14),(R Z4876 u103 103),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R Z1462 u124 124),(R Z6862 u64 64),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2335 45),(R Z7811 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3639⟩,⟨⟨Z926,Z5422,Z926,Z926⟩,⟨Z1730,(R Z7221 u52 52),Z1730,Z1730⟩,(R u49 Z2590 49),Z3863⟩,⟨⟨Z1143,Z5602,Z1143,Z1143⟩,⟨Z1957,(R Z7540 u52 52),Z1957,Z1957⟩,Z2946,Z4115⟩⟩,⟨⟨⟨(R u14 Z262 14),Z4744,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1355,Z6757,Z1355,Z1355⟩,⟨(R Z2215 u11 11),(R Z7675 u52 52),(R Z2215 u11 11),(R Z2215 u11 11)⟩,Z3357⟩,⟨⟨(R u79 (R u75 Z539 75) 79),Z4960,(R u79 (R u75 Z539 75) 79),(R u79 (R u75 Z539 75) 79)⟩,⟨(R u93 Z1486 93),(R Z6916 u64 64),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u16 Z2453 16),Z3684⟩,⟨⟨(R (R Z986 u67 67) u84 84),Z5474,(R (R Z986 u67 67) u84 84),(R (R Z986 u67 67) u84 84)⟩,⟨Z1783,(R Z7247 u64 64),Z1783,Z1783⟩,(R u113 Z2713 113),Z3990⟩,⟨⟨Z1181,Z5658,Z1181,Z1181⟩,⟨Z1976,(R Z7563 u64 64),Z1976,Z1976⟩,Z2997,Z4399⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4528,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u56 Z1217 56),(R Z5725 u103 103),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u100 Z2069 100),Z7586,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩,⟨⟨(R u16 Z364 16),Z4821,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R Z1408 u95 95),Z6814,(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u100 Z2270 100),Z7716,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3534⟩,⟨⟨(R u75 Z595 75),Z4991,(R u75 Z595 75),(R u75 Z595 75)⟩,⟨(R Z1552 u78 78),Z6994,(R Z1552 u78 78),(R Z1552 u78 78)⟩,(R u113 Z2513 113),Z3738⟩,⟨⟨Z1091,Z5527,Z1091,Z1091⟩,⟨(R u100 Z1863 100),(R Z7495 u52 52),(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R Z2783 u120 120),Z4032⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4604,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1281 93),Z5800,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2156,Z7633,Z2156,Z2156⟩,(R Z3205 u125 125)⟩,⟨⟨Z395,Z4847,Z395,Z395⟩,⟨(R u60 (R u20 Z1428 20) 60),Z6832,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u45 Z2309 45),(R Z7781 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3591⟩,⟨⟨(R u16 Z795 16),Z5027,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R (R Z1657 u80 80) u95 95),Z7028,(R (R Z1657 u80 80) u95 95),(R (R Z1657 u80 80) u95 95)⟩,(R u113 Z2551 113),Z3827⟩,⟨⟨Z1128,Z5566,Z1128,Z1128⟩,⟨Z1930,Z7514,Z1930,Z1930⟩,(R (R u56 (R Z2862 u52 52) 56) u64 64),(R Z4091 u103 103)⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4676,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1342,(R Z6427 u52 52),Z1342,Z1342⟩,⟨Z2184,Z7656,Z2184,Z2184⟩,Z3320⟩,⟨⟨Z489,Z4883,Z489,Z489⟩,⟨(R u29 Z1468 29),(R Z6869 u52 52),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z7822 u52 52) u64 64),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3645⟩,⟨⟨(R Z932 u84 84),Z5429,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1736 u36 36),Z7233,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u113 Z2604 113),Z3873⟩,⟨⟨Z1147,Z5620,Z1147,Z1147⟩,⟨Z1964,Z7544,Z1964,Z1964⟩,Z2965,Z4326⟩⟩,⟨⟨⟨Z276,Z4799,Z276,Z276⟩,⟨Z1359,Z6793,Z1359,Z1359⟩,⟨(R u75 Z2231 75),Z7679,(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3433⟩,⟨⟨(R u75 Z548 75),Z4967,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u29 Z1501 29),Z6952,(R u29 Z1501 29),(R u29 Z1501 29)⟩,Z2475,Z3691⟩,⟨⟨(R u20 Z992 20),(R Z5482 u103 103),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R (R Z1817 u67 67) u103 103),Z7265,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,(R u113 Z2726 113),Z4002⟩,⟨⟨(R u71 Z1193 71),Z5675,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨Z1989,Z7569,Z1989,Z1989⟩,(R u60 Z3009 60),Z4415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4535,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u56 Z1221 56),Z5732,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2083,(R Z7599 u52 52),Z2083,Z2083⟩,Z3158⟩,⟨⟨(R u16 Z368 16),Z4829,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1416,Z6819,Z1416,Z1416⟩,⟨(R u100 Z2279 100),(R Z7721 u52 52),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3540⟩,⟨⟨Z605,Z4997,Z605,Z605⟩,⟨Z1606,(R Z7000 u64 64),Z1606,Z1606⟩,(R u113 Z2517 113),Z3758⟩,⟨⟨Z1111,Z5535,Z1111,Z1111⟩,⟨(R u100 Z1867 100),Z7501,(R u100 Z1867 100),(R u100 Z1867 100)⟩,Z2787,Z4062⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4623 u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1307,(R Z5818 u103 103),Z1307,Z1307⟩,⟨Z2161,(R Z7637 u52 52),Z2161,Z2161⟩,(R Z3209 u125 125)⟩,⟨⟨(R u65 Z440 65),Z4853,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 Z1432 60),Z6837,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2322 109),Z7799,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3615⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5034 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7203,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2555 113),Z3831⟩,⟨⟨Z1134,Z5575,Z1134,Z1134⟩,⟨Z1941,Z7519,Z1941,Z1941⟩,Z2893,Z4096⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4704,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1346,Z6719,Z1346,Z1346⟩,⟨Z2188,Z7663,Z2188,Z2188⟩,Z3335⟩,⟨⟨Z501,Z4892,Z501,Z501⟩,⟨(R u29 Z1473 29),(R (R Z6873 u52 52) u64 64),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2360 109),(R Z7834 u52 52),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3671⟩,⟨⟨(R u20 Z941 20),Z5438,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u100 Z1751 100),Z7238,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u113 Z2614 113),Z3877⟩,⟨⟨Z1170,(R Z5630 u103 103),Z1170,Z1170⟩,⟨Z1968,(R Z7552 u52 52),Z1968,Z1968⟩,Z2989,Z4344⟩⟩,⟨⟨⟨Z289,Z4804,Z289,Z289⟩,⟨(R Z1383 u11 11),Z6799,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨Z2243,Z7695,Z2243,Z2243⟩,Z3456⟩,⟨⟨(R u75 (R Z562 u67 67) 75),Z4972,(R u75 (R Z562 u67 67) 75),(R u75 (R Z562 u67 67) 75)⟩,⟨(R u29 Z1505 29),Z6974,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R (R Z2485 u80 80) u111 111),Z3715⟩,⟨⟨(R u20 Z1000 20),Z5494,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u100 Z1848 100),(R Z7271 u64 64),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u56 Z2749 56),Z4008⟩,⟨⟨Z1203,(R Z5685 u103 103),Z1203,Z1203⟩,⟨(R Z2003 u7 7),Z7573,(R Z2003 u7 7),(R Z2003 u7 7)⟩,(R u127 Z3042 127),Z4444⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4495,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u56 (R u20 Z1208 20) 56),Z5696,(R u56 (R u20 Z1208 20) 56),(R u56 (R u20 Z1208 20) 56)⟩,⟨(R u56 Z2038 56),Z7578,(R u56 Z2038 56),(R u56 Z2038 56)⟩,(R u60 Z3056 60)⟩,⟨⟨(R Z298 u78 78),Z4811,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1390,(R Z6805 u64 64),Z1390,Z1390⟩,⟨(R u60 Z2252 60),Z7703,(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3500⟩,⟨⟨Z580,Z4980,Z580,Z580⟩,⟨(R u29 (R u14 Z1510 14) 29),Z6980,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,(R u113 Z2506 113),Z3722⟩,⟨⟨(R u29 Z1044 29),Z5512,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u100 Z1854 100),Z7285,(R u100 Z1854 100),(R u100 Z1854 100)⟩,Z2770,Z4023⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4548,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1249 u84 84) u120 120),Z5745,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u109 Z2115 109),(R Z7618 u52 52),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3183⟩,⟨⟨(R u16 Z373 16),Z4836,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R u20 Z1421 20),Z6824,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u45 Z2297 45),Z7730,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3570⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z5006,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1645,(R Z7015 u64 64),Z1645,Z1645⟩,(R u49 Z2527 49),Z3763⟩,⟨⟨Z1119,Z5552,Z1119,Z1119⟩,⟨(R u45 Z1873 45),(R Z7506 u52 52),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u127 Z2831 127),Z4074⟩⟩,⟨⟨⟨(R u20 Z149 20),Z4651,(R u20 Z149 20),(R u20 Z149 20)⟩,⟨Z1328,Z5841,Z1328,Z1328⟩,⟨Z2174,(R Z7642 u64 64),Z2174,Z2174⟩,(R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127)⟩,⟨⟨Z459,Z4870,Z459,Z459⟩,⟨Z1451,(R Z6857 u52 52),Z1451,Z1451⟩,⟨(R u45 Z2332 45),(R Z7806 u52 52),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3632⟩,⟨⟨Z883,Z5045,Z883,Z883⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7215,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2587 49),Z3859⟩,⟨⟨Z1140,Z5599,Z1140,Z1140⟩,⟨Z1951,Z7531,Z1951,Z1951⟩,(R u113 Z2933 113),Z4103⟩⟩,⟨⟨⟨(R u14 Z255 14),Z4740,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1352,Z6752,Z1352,Z1352⟩,⟨(R Z2211 u11 11),(R Z7672 u64 64),(R Z2211 u11 11),(R Z2211 u11 11)⟩,Z3352⟩,⟨⟨Z509,Z4957,Z509,Z509⟩,⟨(R u29 Z1481 29),Z6906,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 Z2384 45),Z7846,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3680⟩,⟨⟨(R (R Z983 u67 67) u84 84),Z5457,(R (R Z983 u67 67) u84 84),(R (R Z983 u67 67) u84 84)⟩,⟨Z1763,Z7244,Z1763,Z1763⟩,Z2681,Z3974⟩,⟨⟨(R u71 Z1177 71),Z5645,(R u71 Z1177 71),(R u71 Z1177 71)⟩,⟨Z1973,Z7559,Z1973,Z1973⟩,(R Z2994 u124 124),Z4378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4523 u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z1213 20),Z5719,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u56 Z2050 56),Z7583,(R u56 Z2050 56),(R u56 Z2050 56)⟩,(R (R u60 (R Z3074 u52 52) 60) u64 64)⟩,⟨⟨(R u79 (R u71 Z340 71) 79),Z4817,(R u79 (R u71 Z340 71) 79),(R u79 (R u71 Z340 71) 79)⟩,⟨(R u75 Z1400 75),Z6811,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨(R u60 Z2261 60),Z7710,(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3528⟩,⟨⟨(R Z589 u11 11),Z4985,(R Z589 u11 11),(R Z589 u11 11)⟩,⟨(R u93 Z1531 93),Z6987,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2510 113),Z3733⟩,⟨⟨(R u93 Z1082 93),Z5516,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u100 Z1859 100),Z7490,(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z2780,Z4028⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4596,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1253 u84 84) u120 120),(R Z5794 u103 103),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z2144,(R Z7626 u64 64),Z2144,Z2144⟩,Z3198⟩,⟨⟨(R u71 Z386 71),Z4842,(R u71 Z386 71),(R u71 Z386 71)⟩,⟨Z1425,(R Z6828 u64 64),Z1425,Z1425⟩,⟨(R u45 Z2304 45),Z7749,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3578⟩,⟨⟨(R u16 (R u14 Z791 14) 16),Z5022,(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨(R Z1654 u95 95),(R Z7022 u52 52),(R Z1654 u95 95),(R Z1654 u95 95)⟩,(R u49 Z2532 49),Z3773⟩,⟨⟨Z1124,(R Z5559 u103 103),Z1124,Z1124⟩,⟨(R u109 Z1917 109),Z7510,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u56 Z2850 56),Z4087⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4667,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1336,(R Z6231 u64 64),Z1336,Z1336⟩,⟨Z2179,Z7652,Z2179,Z2179⟩,Z3306⟩,⟨⟨Z475,(R Z4877 u103 103),Z475,Z475⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z6863 u52 52),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z7816 u64 64),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3641⟩,⟨⟨Z929,(R Z5423 u103 103),Z929,Z929⟩,⟨(R Z1733 u36 36),Z7227,(R Z1733 u36 36),(R Z1733 u36 36)⟩,(R u49 Z2591 49),Z3864⟩,⟨⟨Z1144,Z5603,Z1144,Z1144⟩,⟨Z1960,Z7541,Z1960,Z1960⟩,(R u60 Z2958 60),Z4116⟩⟩,⟨⟨⟨Z263,Z4745,Z263,Z263⟩,⟨Z1356,(R Z6758 u52 52),Z1356,Z1356⟩,⟨Z2218,(R Z7676 u52 52),Z2218,Z2218⟩,Z3359⟩,⟨⟨(R u75 Z542 75),Z4961,(R u75 Z542 75),(R u75 Z542 75)⟩,⟨(R u93 Z1493 93),Z6947,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R Z2456 u64 64),Z3686⟩,⟨⟨(R Z988 u67 67),Z5475,(R Z988 u67 67),(R Z988 u67 67)⟩,⟨(R Z1786 u36 36),(R Z7251 u52 52),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u113 Z2714 113),Z3991⟩,⟨⟨(R u71 Z1184 71),Z5661,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨Z1978,(R Z7565 u64 64),Z1978,Z1978⟩,(R Z2998 u124 124),Z4402⟩⟩⟩,⟨⟨⟨⟨Z35,Z4531,Z35,Z35⟩,⟨(R u20 Z1218 20),(R Z5726 u103 103),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2071,(R Z7587 u64 64),Z2071,Z2071⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z365,Z4824,Z365,Z365⟩,⟨Z1413,Z6815,Z1413,Z1413⟩,⟨Z2272,(R Z7718 u52 52),Z2272,Z2272⟩,Z3536⟩,⟨⟨(R u75 Z599 75),Z4993,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u29 Z1554 29),(R Z6995 u52 52),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2514 113),Z3739⟩,⟨⟨Z1095,Z5530,Z1095,Z1095⟩,⟨(R u100 Z1864 100),Z7496,(R u100 Z1864 100),(R u100 Z1864 100)⟩,(R Z2784 u120 120),Z4042⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4614,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1286 93),Z5802,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2157,Z7634,Z2157,Z2157⟩,(R Z3206 u125 125)⟩,⟨⟨(R Z405 u80 80),Z4850,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u60 Z1429 60),(R Z6833 u52 52),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z7789,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3594⟩,⟨⟨(R u16 Z797 16),(R Z5029 u103 103),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1659,Z7029,Z1659,Z1659⟩,(R u113 Z2552 113),Z3828⟩,⟨⟨Z1131,Z5567,Z1131,Z1131⟩,⟨Z1936,(R Z7516 u52 52),Z1936,Z1936⟩,(R (R u56 Z2864 56) u64 64),(R Z4092 u103 103)⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4687,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1343,Z6527,Z1343,Z1343⟩,⟨Z2185,Z7660,Z2185,Z2185⟩,Z3325⟩,⟨⟨Z495,Z4884,Z495,Z495⟩,⟨(R u29 Z1469 29),(R Z6870 u52 52),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2356 109),Z7825,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3647⟩,⟨⟨(R Z933 u84 84),Z5434,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1737,Z7234,Z1737,Z1737⟩,(R u113 Z2605 113),Z3874⟩,⟨⟨Z1148,Z5623,Z1148,Z1148⟩,⟨Z1965,(R Z7545 u64 64),Z1965,Z1965⟩,Z2978,Z4327⟩⟩,⟨⟨⟨Z277,Z4800,Z277,Z277⟩,⟨Z1360,Z6794,Z1360,Z1360⟩,⟨(R u75 Z2235 75),Z7680,(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3452⟩,⟨⟨(R u79 (R u75 Z550 75) 79),Z4968,(R u79 (R u75 Z550 75) 79),(R u79 (R u75 Z550 75) 79)⟩,⟨(R u29 Z1502 29),Z6956,(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2478,Z3707⟩,⟨⟨(R u20 Z994 20),(R Z5483 u103 103),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u100 Z1845 100),(R Z7266 u52 52),(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R Z2731 u125 125),Z4004⟩,⟨⟨(R Z1196 u95 95),Z5678,(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨(R Z1999 u7 7),Z7570,(R Z1999 u7 7),(R Z1999 u7 7)⟩,(R Z3025 u63 63),Z4422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4536,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1229,Z5733,Z1229,Z1229⟩,⟨(R u45 Z2084 45),Z7601,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z3179 u64 64)⟩,⟨⟨Z369,(R Z4830 u103 103),Z369,Z369⟩,⟨(R u60 Z1417 60),Z6820,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2281,(R (R Z7722 u52 52) u64 64),Z2281,Z2281⟩,Z3542⟩,⟨⟨Z611,Z5000,Z611,Z611⟩,⟨(R u16 Z1612 16),Z7007,(R u16 Z1612 16),(R u16 Z1612 16)⟩,(R u113 Z2518 113),Z3759⟩,⟨⟨Z1114,Z5536,Z1114,Z1114⟩,⟨(R u100 Z1868 100),Z7502,(R u100 Z1868 100),(R u100 Z1868 100)⟩,(R u56 Z2793 56),Z4064⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4627 u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1315,(R Z5821 u103 103),Z1315,Z1315⟩,⟨Z2162,Z7638,Z2162,Z2162⟩,(R u127 Z3242 127)⟩,⟨⟨(R u65 Z441 65),Z4854,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u60 (R u20 Z1433 20) 60),(R Z6838 u64 64),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z7800,(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125)⟩,Z3616⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5036,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7207,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2556 113),Z3832⟩,⟨⟨Z1135,Z5579,Z1135,Z1135⟩,⟨Z1943,(R Z7521 u64 64),Z1943,Z1943⟩,(R u49 Z2895 49),Z4098⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4736,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1347,Z6720,Z1347,Z1347⟩,⟨Z2189,Z7664,Z2189,Z2189⟩,Z3337⟩,⟨⟨Z505,Z4896,Z505,Z505⟩,⟨(R u29 Z1474 29),Z6876,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2361 109),(R Z7835 u52 52),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3672⟩,⟨⟨Z953,Z5441,Z953,Z953⟩,⟨(R u100 Z1753 100),Z7240,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u113 Z2615 113),Z3878⟩,⟨⟨(R Z1171 u7 7),Z5632,(R Z1171 u7 7),(R Z1171 u7 7)⟩,⟨Z1969,(R Z7554 u52 52),Z1969,Z1969⟩,Z2990,Z4351⟩⟩,⟨⟨⟨Z292,(R Z4805 u103 103),Z292,Z292⟩,⟨(R Z1384 u11 11),(R Z6800 u52 52),(R Z1384 u11 11),(R Z1384 u11 11)⟩,⟨(R u60 Z2245 60),Z7697,(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3458⟩,⟨⟨Z565,Z4973,Z565,Z565⟩,⟨(R u29 (R u14 Z1506 14) 29),Z6975,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,(R (R Z2486 u80 80) u111 111),Z3716⟩,⟨⟨(R u20 Z1001 20),Z5497,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u100 Z1850 100),Z7273,(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R u56 Z2750 56),Z4015⟩,⟨⟨Z1204,Z5687,Z1204,Z1204⟩,⟨Z2030,Z7574,Z2030,Z2030⟩,(R u127 Z3043 127),Z4451⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26042 ok26042)
