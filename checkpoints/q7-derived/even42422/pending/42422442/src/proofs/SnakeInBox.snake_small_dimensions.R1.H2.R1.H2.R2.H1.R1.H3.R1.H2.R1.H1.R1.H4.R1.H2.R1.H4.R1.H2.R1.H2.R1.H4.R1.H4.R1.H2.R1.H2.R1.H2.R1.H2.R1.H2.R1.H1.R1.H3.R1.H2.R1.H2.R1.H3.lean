import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s34385 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359067) (lf 108864805060676) (lf 57349)) (node (lf 3557105701) (lf 1008923970718318659) (lf 3557105701) (lf 3557105701)) (node (lf 97926681079912863791333380) (lf 8264952085320225423400) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449944167) (lf 138001057775664) (lf 7449944167) (lf 7449944167))) (node (node (lf 9740205152082650513412) (lf 107212988088350) (lf 1153040263003439142) (lf 9740205152082650513412)) (node (lf 15772016811) (lf 1008901983707070510) (lf 15772016811) (lf 15772016811)) (node (lf 1958087) (lf 963875879145537600) (lf 1958087) (lf 1958087)) (node (lf 16040943791) (lf 1071984265065775208) (lf 16040943791) (lf 16040943791))) (node (node (lf 10671480967) (lf 900805692213452828) (lf 1153056759033544792) (lf 10671480967)) (node (lf 134702591025317) (lf 9297942723055982067736) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116164759) (lf 10403020812) (lf 135804116164759) (lf 135804116164759)) (node (lf 2056435) (lf 8707754990291166740488) (lf 2056435) (lf 2056435))) (node (node (lf 7895918115861830975622) (lf 1080959575597277230) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2056383) (lf 9298023790048298139676) (lf 2056383) (lf 2056383)) (node (lf 6510338135) (lf 1130537656955863062) (lf 6510338135) (lf 6510338135)) (node (lf 3522845) (lf 135249863294996) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7158066364012550996100) (lf 3309923) (lf 135254426697816) (lf 7158066364012550996100)) (node (lf 10847144904496058220550) (lf 1135039060579942512) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1646665) (lf 9298167911833444024360) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 882806692436803640) (lf 16040911015) (lf 16040911015))) (node (node (lf 110512261177481) (lf 117660831580246) (lf 1098987168514752560) (lf 110512261177481)) (node (lf 26941189316623) (lf 109960827076680) (lf 26941189316623) (lf 26941189316623)) (node (lf 16174882961) (lf 9298122893429356281928) (lf 16174882961) (lf 16174882961)) (node (lf 141303419363561) (lf 9002641686692668473352) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14161207443) (lf 756694358199435294) (lf 14161207443) (lf 14161207443)) (node (lf 16577355943) (lf 8855337958876459368472) (lf 16577355943) (lf 16577355943)) (node (lf 53332287234073) (lf 1130533258238197772) (lf 53332287234073) (lf 53332287234073)) (node (lf 210014103650366) (lf 9395634188) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 101715094462613) (lf 1008913530995081268) (lf 101715094462613) (lf 101715094462613)) (node (lf 499741) (lf 6641584558137745408030) (lf 499741) (lf 499741)) (node (lf 193520556818524) (lf 14496235547) (lf 193520556818524) (lf 193520556818524)) (node (lf 3457321) (lf 108861718052886) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11074117765) (lf 3506545) (lf 747687701318516772) (lf 11074117765)) (node (lf 57728185999399) (lf 810733704497758236) (lf 57728185999399) (lf 57728185999399)) (node (lf 110514274869385) (lf 963865983540887598) (lf 110514274869385) (lf 110514274869385)) (node (lf 8855486620552901755048) (lf 1130522266879852612) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7453250302387237781643) (lf 783709901133471768) (lf 8707908139066776682552) (lf 7453250302387237781643)) (node (lf 35737416622121) (lf 6198808653873847435288) (lf 35737416622121) (lf 35737416622121)) (node (lf 16443482329) (lf 698136016694919176) (lf 16443482329) (lf 16443482329)) (node (lf 7852679221) (lf 127552476479496) (lf 7852679221) (lf 7852679221))) (node (node (lf 10537345173) (lf 1134993975838007326) (lf 10537345173) (lf 10537345173)) (node (lf 35737953443865) (lf 7379409283991684235292) (lf 35737953443865) (lf 35737953443865)) (node (lf 761931) (lf 972862741193359374) (lf 761931) (lf 761931)) (node (lf 3260675) (lf 8707836057283482812428) (lf 3260675) (lf 3260675))) (node (node (lf 1286299) (lf 1008913531800387648) (lf 1286299) (lf 1286299)) (node (lf 516127) (lf 7379508364282998194206) (lf 516127) (lf 516127)) (node (lf 1925351) (lf 137999715532836) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 127554355527716) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4765048839) (lf 3539325) (lf 7969885242734605287460) (lf 4765048839)) (node (lf 128104447402149) (lf 1080950781652107294) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262138234951729288) (lf 9298059832039456702516) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139104396091627) (lf 1071965573368102982) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1171471) (lf 1008913529116033048) (lf 1153052359644790852) (lf 1171471)) (node (lf 31339638579237) (lf 8855148807692109463576) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106488855) (lf 891797947497889800) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986913385) (lf 882780298319101960) (lf 7986913385) (lf 7986913385))) (node (node (lf 87421443301523) (lf 1080971124227833896) (lf 87421443301523) (lf 87421443301523)) (node (lf 499755) (lf 783712102170083356) (lf 499755) (lf 499755)) (node (lf 1663131) (lf 891797948303196180) (lf 1663131) (lf 1663131)) (node (lf 3293455) (lf 1153029266276384782) (lf 3293455) (lf 3293455))) (node (node (lf 10551960982613777399822) (lf 1080973874818842696) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115624304824) (lf 963857187447865374) (lf 106115624304824) (lf 106115624304824)) (node (lf 7315693637) (lf 137999849750566) (lf 7315693637) (lf 7315693637)) (node (lf 3342663) (lf 13288128560) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204357) (lf 3539291) (lf 134153572876356) (lf 1204357)) (node (lf 88255274414891845003001860) (lf 1135024762163740707) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15369543813) (lf 9298023796645367906344) (lf 15369543813) (lf 15369543813)) (node (lf 7986864231) (lf 138001997414448) (lf 7986864231) (lf 7986864231))) (node (node (lf 84122371432583) (lf 107214061830190) (lf 1153051258119880742) (lf 84122371432583)) (node (lf 2885984269) (lf 900818891184865332) (lf 2885984269) (lf 2885984269)) (node (lf 16040681671) (lf 8265105220901695832128) (lf 16040681671) (lf 16040681671)) (node (lf 62129856946281) (lf 1130534364192292972) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 79724190736521) (lf 107212853313564) (lf 1153055660595642472) (lf 79724190736521)) (node (lf 6936804533563976614036) (lf 7896017195049270280216) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8191327264458147414166) (lf 747682759690207244) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1711436585662906428) (lf 8707836055084459556872) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 48929945346069) (lf 878307492533633076) (lf 48929945346069) (lf 48929945346069)) (node (lf 1400987) (lf 9298059818845317169180) (lf 1400987) (lf 1400987)) (node (lf 6376054815) (lf 11141341222) (lf 6376054815) (lf 6376054815)) (node (lf 3490079) (lf 1044916484390125588) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483101701) (lf 3309929) (lf 134155988795496) (lf 2483101701)) (node (lf 11745419399) (lf 783709907710230552) (lf 11745419399) (lf 11745419399)) (node (lf 57730333745223) (lf 8264952088618760306734) (lf 57730333745223) (lf 57730333745223)) (node (lf 1908841) (lf 1130522266074546232) (lf 1908841) (lf 1908841))) (node (node (lf 7379454313395251101828) (lf 123158389719136) (lf 1062968266563715120) (lf 7379454313395251101828)) (node (lf 91277957943850287122169894) (lf 1135017066924834888) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12470512451469747699730) (lf 1008923970718318668) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16175177961) (lf 6051198663690790535176) (lf 16175177961) (lf 16175177961))) (node (node (lf 15944596496389) (lf 864780749256523806) (lf 15944596496389) (lf 15944596496389)) (node (lf 1107989974287270054) (lf 1080947480969445400) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 15101272279) (lf 140747891376140) (lf 15101272279) (lf 15101272279)) (node (lf 141303419248833) (lf 127552744914956) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 101715094446217) (lf 1135014320561684532) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559197) (lf 7895963155152276619294) (lf 12953559197) (lf 12953559197)) (node (lf 17248821471) (lf 16846225512) (lf 17248821471) (lf 17248821471)) (node (lf 3522861) (lf 134150485868566) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13221798021) (lf 3424633) (lf 1153012775078117412) (lf 13221798021)) (node (lf 57727649128485) (lf 963856091828633628) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107668906183) (lf 8265105211006091182126) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449976939) (lf 1071964473856475204) (lf 7449976939) (lf 7449976939))) (node (node (lf 1946263557) (lf 864780748853870616) (lf 7969885260326791331908) (lf 1946263557)) (node (lf 7583703081) (lf 7895909108658213191704) (lf 7583703081) (lf 7583703081)) (node (lf 16443449493) (lf 10402988040) (lf 16443449493) (lf 16443449493)) (node (lf 16980549875) (lf 17180983304) (lf 16980549875) (lf 16980549875))) (node (node (lf 99516339626117) (lf 864783498371137576) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953526453) (lf 8855148809891132719132) (lf 12953526453) (lf 12953526453)) (node (lf 1810643) (lf 1130534357884059662) (lf 1810643) (lf 1810643)) (node (lf 3416479) (lf 1153051256375050252) (lf 3416479) (lf 3416479))) (node (node (lf 1286173) (lf 1135012670153392192) (lf 1286173) (lf 1286173)) (node (lf 1564847) (lf 9297969747952281223198) (lf 1564847) (lf 1564847)) (node (lf 1990891) (lf 891802896575283236) (lf 1990891) (lf 1990891)) (node (lf 3473729) (lf 17181212708) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13355786375) (lf 3441023) (lf 1153040262869221412) (lf 13355786375)) (node (lf 101716168319113) (lf 864783497096069160) (lf 101716168319113) (lf 101716168319113)) (node (lf 1663115) (lf 1135006070465986612) (lf 1663115) (lf 1663115)) (node (lf 131957302051044) (lf 1107994370387132486) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 87420906365067) (lf 734173611149213724) (lf 1153040265150922822) (lf 87420906365067)) (node (lf 64324987412517) (lf 7379454317788934766616) (lf 64324987412517) (lf 64324987412517)) (node (lf 103366625961301253300994070) (lf 1130533257969762312) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986815033) (lf 1062924286098276360) (lf 7986815033) (lf 7986815033))) (node (node (lf 10671562903) (lf 864786796906020910) (lf 10671562903) (lf 10671562903)) (node (lf 516123) (lf 9297942725255005323292) (lf 516123) (lf 516123)) (node (lf 8389402717) (lf 1071941933398343700) (lf 8389402717) (lf 8389402717)) (node (lf 3277077) (lf 1153051256509267982) (lf 3277077) (lf 3277077))) (node (node (lf 999903581552459926) (lf 117653516156995) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140750441922744) (lf 8265105202209998159902) (lf 140750441922744) (lf 140750441922744)) (node (lf 15906709733) (lf 891803996086911014) (lf 15906709733) (lf 15906709733)) (node (lf 3375437) (lf 15972810800) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1204359) (lf 3440993) (lf 127556637229126) (lf 1204359)) (node (lf 1026919682362613922) (lf 1080987063388209187) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 12027736542807803314182) (lf 9298059825442386935848) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986798631) (lf 138004279394352) (lf 7986798631) (lf 7986798631))) (node (node (lf 110511187370119) (lf 105562780491840) (lf 1098979471933243440) (lf 110511187370119)) (node (lf 7315169293) (lf 1080962876280012852) (lf 7315169293) (lf 7315169293)) (node (lf 1071978770662473870) (lf 9298167925027583557696) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1657386792662171752) (lf 1130538762373087342) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 79724123619464) (lf 1008895937198424092) (lf 1153055660998295662) (lf 79724123619464)) (node (lf 9002857884217955877012) (lf 864774696439644184) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798001593970114710) (lf 828747552983023628) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224653501) (lf 1153049057083326472) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 31337759285257) (lf 98966985867316) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548349) (lf 1134992876326453276) (lf 1548349) (lf 1548349)) (node (lf 15101321375) (lf 12349300792) (lf 15101321375) (lf 15101321375)) (node (lf 3260709) (lf 9076626827968315326484) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483200005) (lf 3244399) (lf 134156257230956) (lf 2483200005)) (node (lf 26940786663461) (lf 83572548010008) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933166948361) (lf 7896071250339426730030) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047028777) (lf 1071957876786708536) (lf 7047028777) (lf 7047028777))) (node (node (lf 1138699) (lf 138549405024380) (lf 1062977062656868400) (lf 1138699)) (node (lf 1071961176664260774) (lf 138548129792076) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309215443) (lf 1135030259721961548) (lf 16309215443) (lf 16309215443)) (node (lf 7986913395) (lf 1153003977105915912) (lf 7986913395) (lf 7986913395))) (node (node (lf 10182836929063844724740) (lf 900827138461597726) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1107989973884518550) (lf 9298122867041077215256) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 123709622509721) (lf 747682759824424974) (lf 123709622509721) (lf 123709622509721)) (node (lf 1157563658807279808) (lf 6789140486433576091660) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 828746454143238280) (lf 105564055633984) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16980091037) (lf 6641611579735509680158) (lf 16980091037) (lf 16980091037)) (node (lf 1153045214564942040) (lf 16846274670) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195187) (lf 1153030366324899862) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1543577607) (lf 3187075) (lf 1062939679261065252) (lf 1543577607)) (node (lf 31339370061833) (lf 756691608480841758) (lf 31339370061833) (lf 31339370061833)) (node (lf 15638012101) (lf 9298167915131978907694) (lf 15638012101) (lf 15638012101)) (node (lf 1941613) (lf 1130538759554515012) (lf 1941613) (lf 1941613))) (node (node (lf 86321394720907) (lf 83567984271384) (lf 1153030369411907652) (lf 86321394720907)) (node (lf 1466419) (lf 6198817661073102192664) (lf 1466419) (lf 1466419)) (node (lf 1098999269854691524) (lf 747682759421771784) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16980549813) (lf 8781388844198808289288) (lf 16980549813) (lf 16980549813))) (node (node (lf 6641530511650192507012) (lf 92369916100648) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953526425) (lf 7379454319987958022172) (lf 12953526425) (lf 12953526425)) (node (lf 1827027) (lf 9932333076) (lf 1827027) (lf 1827027)) (node (lf 3547567) (lf 118756785979406) (lf 3547567) (lf 3547567))) (node (node (lf 85837127663780156267462668) (lf 109956263641155) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35738356228145) (lf 8265006123018195828766) (lf 35738356228145) (lf 35738356228145)) (node (lf 1990819) (lf 1130533259848810532) (lf 1990819) (lf 1990819)) (node (lf 3178821) (lf 127554489745446) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208417415) (lf 89620399390744) (lf 1153052357497307172) (lf 11208417415)) (node (lf 828755251310133384) (lf 1008898685172187176) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12249124496039062568972) (lf 8855446060660679245876) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1957999) (lf 1130531064315183192) (lf 1957999) (lf 1957999))) (node (node (lf 9731956871) (lf 783712101566103580) (lf 1153056757825585222) (lf 9731956871)) (node (lf 64324987297813) (lf 9297915701458217795608) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441748167) (lf 1130537656016338952) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852466233) (lf 7305793433487435923464) (lf 7852466233) (lf 7852466233))) (node (node (lf 14429659287) (lf 95662612439086) (lf 14429659287) (lf 14429659287)) (node (lf 1564861) (lf 8264952078723155656732) (lf 1564861) (lf 1564861)) (node (lf 8389369885) (lf 747682760361295894) (lf 8389369885) (lf 8389369885)) (node (lf 3277079) (lf 90169885884436) (lf 3277079) (lf 3277079))) (node (node (lf 319523) (lf 123158389325900) (lf 319523) (lf 319523)) (node (lf 614467) (lf 9298167906335885885470) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 1130531060959739942) (lf 16443613413) (lf 16443613413)) (node (lf 3539277) (lf 107764488110136) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1335435) (lf 3539297) (lf 17181491270) (lf 1335435)) (node (lf 1368103) (lf 1135030262339436640) (lf 1368103) (lf 1368103)) (node (lf 118210990497927) (lf 1134999473396219944) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257863) (lf 138005084799024) (lf 15638257863) (lf 15638257863))) (node (node (lf 110511187370117) (lf 9664299075) (lf 1044942872669356080) (lf 110511187370117)) (node (lf 11068532865974057385996) (lf 963875883037933632) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 1974497) (lf 1080973869248512072) (lf 1974497) (lf 1974497)) (node (lf 1657386792527921200) (lf 140754334679156) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 3422740499) (lf 1080971123422527516) (lf 3422740499) (lf 3422740499)) (node (lf 12819308695) (lf 9298023787849274884120) (lf 12819308695) (lf 12819308695)) (node (lf 5973401673) (lf 1130512367516958732) (lf 5973401673) (lf 5973401673)) (node (lf 9335178535360133824700) (lf 1153052355618258952) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10330428896601853558792) (lf 963869282075697204) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8389140541) (lf 8855446047466539712540) (lf 8389140541) (lf 8389140541)) (node (lf 1843297) (lf 16845930564) (lf 1843297) (lf 1843297)) (node (lf 3227943) (lf 1153051256911921172) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000343173) (lf 3375473) (lf 17181818990) (lf 10000343173)) (node (lf 31339370061863) (lf 1134990678645768216) (lf 31339370061863) (lf 31339370061863)) (node (lf 99135754527523827993837576) (lf 7896107279136445759534) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 128108474212521) (lf 140754334187576) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 13624254603) (lf 702645109250031640) (lf 140753863868464) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 1080987065535823968) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14564352149) (lf 9298239994716249522262) (lf 14564352149) (lf 14564352149)) (node (lf 16577880275) (lf 101164197019656) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516339626131) (lf 963877533244899358) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362543157) (lf 6198817663272125448220) (lf 4362543157) (lf 4362543157)) (node (lf 14564270233) (lf 882790748645785614) (lf 14564270233) (lf 14564270233)) (node (lf 3187075) (lf 972854491231944716) (lf 3187075) (lf 3187075))) (node (node (lf 972878684850667656) (lf 963875879145463872) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362592287) (lf 7895990176750040891422) (lf 4362592287) (lf 4362592287)) (node (lf 1925349) (lf 2097307) (lf 1925349) (lf 1925349)) (node (lf 3424565) (lf 101166076067876) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617368583) (lf 3416479) (lf 8707691955289546227748) (lf 2617368583)) (node (lf 89464347826477860678582308) (lf 900806796556959774) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 15638143177) (lf 900818886621462580) (lf 15638143177) (lf 15638143177)) (node (lf 7584194637) (lf 1130522267014070342) (lf 7584194637) (lf 7584194637))) (node (node (lf 79174300680324) (lf 963853888912908312) (lf 1153040265016705092) (lf 79174300680324)) (node (lf 16308936883) (lf 7379409281792660979736) (lf 16308936883) (lf 16308936883)) (node (lf 1098999269451923604) (lf 828747552714588168) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 974951) (lf 7305658325498614562824) (lf 974951) (lf 974951))) (node (node (lf 47830836387863) (lf 1008898686447255592) (lf 47830836387863) (lf 47830836387863)) (node (lf 101716973658265) (lf 8855193845887406506012) (lf 101716973658265) (lf 101716973658265)) (node (lf 1728715) (lf 137998641790996) (lf 1728715) (lf 1728715)) (node (lf 3326217) (lf 17181032462) (lf 3326217) (lf 3326217))) (node (node (lf 990895282651873420) (lf 1008916274136809507) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1441187619047702576) (lf 7896107270340352737310) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852597349) (lf 1130537657895387172) (lf 7852597349) (lf 7852597349)) (node (lf 3162439) (lf 135251071254566) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1122313) (lf 85771571191836) (lf 140748628820006) (lf 1122313)) (node (lf 1044936279962452104) (lf 864786795630952494) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1663175) (lf 7896107289032050409536) (lf 1663175) (lf 1663175)) (node (lf 13503521126143666995246) (lf 1130537661385048152) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 96217938911371) (lf 864780749122306076) (lf 9003074076237361938520) (lf 96217938911371)) (node (lf 93091568025198314593222676) (lf 783709903146827800) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311441649815) (lf 140754333794312) (lf 119311441649815) (lf 119311441649815)) (node (lf 1693418338862694456) (lf 8781532959386884407304) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 10671546503) (lf 1008901980485607470) (lf 10671546503) (lf 10671546503)) (node (lf 2056381) (lf 864776895462899740) (lf 2056381) (lf 2056381)) (node (lf 2072797) (lf 891797948437413910) (lf 2072797) (lf 2072797)) (node (lf 3391773) (lf 118757188632596) (lf 3391773) (lf 3391773))) (node (node (lf 1368227) (lf 138546787221539) (lf 1368227) (lf 1368227)) (node (lf 1663171) (lf 8264925063722461151272) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 1130537658029604902) (lf 16443547813) (lf 16443547813)) (node (lf 3424599) (lf 129754720993336) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 118760409858116) (lf 77978150488493595035746308)) (node (lf 3557072901) (lf 1008923977362178134) (lf 3557072901) (lf 3557072901)) (node (lf 11953940559313576148996) (lf 7379562412976084877352) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7986815079) (lf 107762541953072) (lf 7986815079) (lf 7986815079))) (node (node (lf 79791760605869319544422404) (lf 92369916657704) (lf 8707908129171172032550) (lf 79791760605869319544422404)) (node (lf 1053937981793255562) (lf 1080959577745129518) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1630351) (lf 1008911876090331200) (lf 1630351) (lf 1630351)) (node (lf 16040911023) (lf 1130534363923857512) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222791) (lf 900827138327379996) (lf 8781713156148537688168) (lf 11745222791)) (node (lf 134702591025301) (lf 7084360455804573614104) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804653068487) (lf 16845471756) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056427) (lf 8781541966586139164680) (lf 2056427) (lf 2056427))) (node (node (lf 1253401) (lf 1135002774548742190) (lf 1253401) (lf 1253401)) (node (lf 1466539) (lf 900805692481929244) (lf 1466539) (lf 1466539)) (node (lf 794719) (lf 11006148635) (lf 794719) (lf 794719)) (node (lf 3359007) (lf 17181081620) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1089541) (lf 3342691) (lf 17181638744) (lf 1089541)) (node (lf 10847144907794593103878) (lf 702645114417414168) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933166964805) (lf 9298239969427482083368) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781959) (lf 1130511270958104632) (lf 16577781959) (lf 16577781959))) (node (node (lf 110512261243017) (lf 123154966773795) (lf 1107994367903711280) (lf 110512261243017)) (node (lf 61026184060967) (lf 963880281084444744) (lf 61026184060967) (lf 61026184060967)) (node (lf 16175079569) (lf 8855446071655795523656) (lf 16175079569) (lf 16175079569)) (node (lf 16175194345) (lf 7305550239107557474312) (lf 16175194345) (lf 16175194345))) (node (node (lf 7748434236364146507923) (lf 810737553727979550) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16577454247) (lf 9298059816646293913624) (lf 16577454247) (lf 16577454247)) (node (lf 6510288921) (lf 1071941932861472780) (lf 6510288921) (lf 6510288921)) (node (lf 141304224686305) (lf 107761535320076) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 101715094462601) (lf 1080962877555081268) (lf 101715094462601) (lf 101715094462601)) (node (lf 1024061) (lf 7084306415907579953182) (lf 1024061) (lf 1024061)) (node (lf 193520556818520) (lf 14496784472) (lf 193520556818520) (lf 193520556818520)) (node (lf 3375405) (lf 118757322850326) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221601413) (lf 3252619) (lf 6789149506826970382372) (lf 13221601413)) (node (lf 57727112241161) (lf 864776900026302492) (lf 57727112241161) (lf 57727112241161)) (node (lf 14564270279) (lf 1008901980485681198) (lf 14564270279) (lf 14564270279)) (node (lf 1049465172316979368) (lf 1044942876092203076) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1155085) (lf 783715955561054232) (lf 9003074058645175894072) (lf 1155085)) (node (lf 62125695688745) (lf 6420169582758764707864) (lf 62125695688745) (lf 62125695688745)) (node (lf 14832836757) (lf 1130481580922486792) (lf 14832836757) (lf 14832836757)) (node (lf 8389566565) (lf 129751499767816) (lf 8389566565) (lf 8389566565))) (node (node (lf 99516071190661) (lf 1135014319085289502) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362543145) (lf 711654508132024348) (lf 4362543145) (lf 4362543145)) (node (lf 778315) (lf 1044920335231418382) (lf 778315) (lf 778315)) (node (lf 3293443) (lf 9002983962463372509196) (lf 3293443) (lf 3293443))) (node (node (lf 1302683) (lf 1080969471201902627) (lf 1302683) (lf 1302683)) (node (lf 1581247) (lf 810734799445983262) (lf 1581247) (lf 1581247)) (node (lf 1990887) (lf 828752501791981604) (lf 1990887) (lf 1990887)) (node (lf 3375425) (lf 129753378816036) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9597689991) (lf 3359103) (lf 9002902910864219226148) (lf 9597689991)) (node (lf 101716168335497) (lf 1134993977180651550) (lf 101716168335497) (lf 101716168335497)) (node (lf 1663051) (lf 963869282075770932) (lf 1663051) (lf 1663051)) (node (lf 139104396091621) (lf 1130534361642156102) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 25840603750411) (lf 1134996726496591896) (lf 8560262136579375169606) (lf 25840603750411)) (node (lf 31339638579221) (lf 9297870665461944008728) (lf 31339638579221) (lf 31339638579221)) (node (lf 65426915254295) (lf 1130512367248523272) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986913369) (lf 891787497708060680) (lf 7986913369) (lf 7986913369))) (node (node (lf 10268893331) (lf 1134999476013858856) (lf 10268893331) (lf 10268893331)) (node (lf 499739) (lf 7895990175650529263644) (lf 499739) (lf 499739)) (node (lf 9224371956932425629850) (lf 1130512368053829652) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3326223) (lf 8707836058382994440206) (lf 3326223) (lf 3326223))) (node (node (lf 86441664369572064459407374) (lf 1135017065582231619) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1153027620231151800) (lf 1008893184392658974) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564549) (lf 1130504672680280102) (lf 7852564549) (lf 7852564549)) (node (lf 3375433) (lf 14496235568) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 135253084520516) (lf 1335429)) (node (lf 99517145063557) (lf 1135024764781297750) (lf 99517145063557) (lf 99517145063557)) (node (lf 1026930679425286276) (lf 7896107275837910876200) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449927751) (lf 118757658394672) (lf 7449927751) (lf 7449927751))) (node (node (lf 92918464454791) (lf 98966986424372) (lf 972878680487821360) (lf 92918464454791)) (node (lf 3288637453) (lf 98965710798900) (lf 3288637453) (lf 3288637453)) (node (lf 13624729743) (lf 8855401031261475225664) (lf 13624729743) (lf 13624729743)) (node (lf 62129856946225) (lf 1130537662727225452) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 9731956877) (lf 963859940924637212) (lf 1153056760107286632) (lf 9731956877)) (node (lf 9002857885867424759972) (lf 8264952076524132401176) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061571222) (lf 1130494775330652172) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1711436585126035516) (lf 8781623031379431981064) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 31337759301641) (lf 900818892459933748) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056363) (lf 963856087936237596) (lf 2056363) (lf 2056363)) (node (lf 778271) (lf 16845684774) (lf 778271) (lf 778271)) (node (lf 3522847) (lf 1098959680723877908) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630585349) (lf 3342697) (lf 135255500439656) (lf 4630585349)) (node (lf 15503581351) (lf 810731505474502680) (lf 15503581351) (lf 15503581351)) (node (lf 48933166964745) (lf 8855247898978539700270) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584161865) (lf 1044936279022436408) (lf 7584161865) (lf 7584161865))) (node (node (lf 7379454317793297612932) (lf 131952335257712) (lf 1071975465952673840) (lf 7379454317793297612932)) (node (lf 91277957943850287122169870) (lf 117657408553036) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1761491) (lf 1080981565829988428) (lf 1761491) (lf 1761491)) (node (lf 17248952557) (lf 8707529810309797806088) (lf 17248952557) (lf 17248952557))) (node (node (lf 29139004497941) (lf 864777994370547742) (lf 29139004497941) (lf 29139004497941)) (node (lf 1107989974287270038) (lf 1134990677303197720) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 14564384969) (lf 698140415144149006) (lf 14564384969) (lf 14564384969)) (node (lf 141304157569248) (lf 129751768203276) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 119307280490633) (lf 900825483422752832) (lf 119307280490633) (lf 119307280490633)) (node (lf 16980123837) (lf 8264898036627138740254) (lf 16980123837) (lf 16980123837)) (node (lf 15101305049) (lf 15838961772) (lf 15101305049) (lf 15101305049)) (node (lf 3359023) (lf 135249997512726) (lf 3359023) (lf 3359023)))) (node (node (node (lf 7231862348606289805445) (lf 3449251) (lf 828752495148138532) (lf 7231862348606289805445)) (node (lf 31338833158153) (lf 1008892088102420508) (lf 31338833158153) (lf 31338833158153)) (node (lf 119310502125705) (lf 8855401021365870575662) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040960235) (lf 1098986071620747332) (lf 16040960235) (lf 16040960235))) (node (node (lf 42333143932933) (lf 878307490654584856) (lf 8560181070686570725444) (lf 42333143932933)) (node (lf 7583834161) (lf 8264843990133075312664) (lf 7583834161) (lf 7583834161)) (node (lf 16443482309) (lf 16845438984) (lf 16443482309) (lf 16443482309)) (node (lf 139104664576181) (lf 7305649318299359805448) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10537312389) (lf 900812289282998307) (lf 10537312389) (lf 10537312389)) (node (lf 12416622761) (lf 9297870667660967264284) (lf 12416622761) (lf 12416622761)) (node (lf 1810635) (lf 1130537656418992142) (lf 1810635) (lf 1810635)) (node (lf 3449251) (lf 90169483231246) (lf 3449251) (lf 3449251))) (node (node (lf 10478020865789331144716) (lf 1135012667535679552) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564831) (lf 7379562407478526738462) (lf 1564831) (lf 1564831)) (node (lf 1925315) (lf 1130512369127571492) (lf 1925315) (lf 1925315)) (node (lf 3506497) (lf 11140464678) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10134610055) (lf 3473791) (lf 8707908128071660404772) (lf 10134610055)) (node (lf 128105521160357) (lf 900812294115098664) (lf 128105521160357) (lf 128105521160357)) (node (lf 59928551661581) (lf 8265105214304626065460) (lf 59928551661581) (lf 59928551661581)) (node (lf 138554573168874) (lf 1130538759688732742) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 96216999387275) (lf 711654507528044572) (lf 8707908146763358076998) (lf 96216999387275)) (node (lf 31339638464533) (lf 756688305382555672) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151126) (lf 1071941932593037320) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986683961) (lf 1098953083654111240) (lf 7986683961) (lf 7986683961))) (node (node (lf 118208171548823) (lf 900827139535339566) (lf 118208171548823) (lf 118208171548823)) (node (lf 417835) (lf 7379508363183486566428) (lf 417835) (lf 417835)) (node (lf 6510321693) (lf 1130538756333289492) (lf 6510321693) (lf 6510321693)) (node (lf 3293461) (lf 1153052356020912142) (lf 3293461) (lf 3293461))) (node (node (lf 999903581552459918) (lf 117660831105100) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 140750441906360) (lf 8855401012569777553438) (lf 140750441906360) (lf 140750441906360)) (node (lf 16443580645) (lf 1130512369261789222) (lf 16443580645) (lf 16443580645)) (node (lf 3391821) (lf 16375513136) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1335431) (lf 3473761) (lf 129755660517446) (lf 1335431)) (node (lf 1026913085091496068) (lf 1080987066810892384) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 98531217821732469624815622) (lf 963862685006004264) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 138004547862576) (lf 6912794663) (lf 6912794663))) (node (node (lf 110512261111943) (lf 107215269789760) (lf 140749836845104) (lf 110512261111943)) (node (lf 11068316686594471133196) (lf 1135006071808557108) (lf 11068316686594471133196) (lf 11068316686594471133196)) (node (lf 1843401) (lf 9298239982621621616704) (lf 1843401) (lf 1843401)) (node (lf 13577312605488510992432) (lf 140753461534830) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1204243) (lf 1008892084880957468) (lf 1153056760912593012) (lf 1204243)) (node (lf 9002857885867424645268) (lf 7896071238244798824472) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1777753) (lf 1130504670935449612) (lf 1777753) (lf 1777753)) (node (lf 9445872513900345131196) (lf 8781713103371979554824) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 48929945329673) (lf 98961147322420) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362575925) (lf 8265105201110486532124) (lf 4362575925) (lf 4362575925)) (node (lf 1827031) (lf 16845832248) (lf 1827031) (lf 1827031)) (node (lf 3309861) (lf 1153040261795479572) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630683653) (lf 3285391) (lf 135255768875116) (lf 4630683653)) (node (lf 31338833174565) (lf 963853892805378072) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259970569) (lf 8265006131814288850990) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807456308923179341512744) (lf 1130534360702631992) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1006739467) (lf 138548129792067) (lf 140753058463792) (lf 1006739467)) (node (lf 1071952929991475342) (lf 1008923973939626070) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14430134419) (lf 1135039055815114828) (lf 14430134419) (lf 14430134419)) (node (lf 7986896979) (lf 90169080578056) (lf 7986896979) (lf 7986896979))) (node (node (lf 86321931657363) (lf 86866519416862) (lf 86321931657363) (lf 86321931657363)) (node (lf 1515577) (lf 8855446045267516456984) (lf 1515577) (lf 1515577)) (node (lf 119311441666201) (lf 1130494775464869902) (lf 119311441666201) (lf 119311441666201)) (node (lf 141303352131776) (lf 7969732107153134878732) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 972861642219094152) (lf 105558217089088) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1135012671898681500) (lf 7084333437505344225310) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 843877) (lf 16846323828) (lf 843877) (lf 843877)) (node (lf 3277107) (lf 1153040261929697302) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2617319431) (lf 3219847) (lf 1098968476816900132) (lf 2617319431)) (node (lf 57728186064937) (lf 783713206245113886) (lf 57728186064937) (lf 57728186064937)) (node (lf 13490495625) (lf 864790089602433076) (lf 13490495625) (lf 13490495625)) (node (lf 8389501035) (lf 140750642962500) (lf 8389501035) (lf 8389501035))) (node (node (lf 86321394720901) (lf 89620398833688) (lf 8560262135479863541828) (lf 86321394720901)) (node (lf 11289920812058490978322) (lf 6420178589958019465240) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 990910679371776148) (lf 1130494775062216712) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 1135041812513980596) (lf 9002749773083725561864) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1237015) (lf 107213658619944) (lf 1237015) (lf 1237015)) (node (lf 12416524441) (lf 756690504405811228) (lf 12416524441) (lf 12416524441)) (node (lf 1827019) (lf 10403086356) (lf 1827019) (lf 1827019)) (node (lf 3178761) (lf 129751902421006) (lf 3178761) (lf 3178761))) (node (node (lf 846763051944411276) (lf 109964249628744) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11806208975238779568176) (lf 8855301933377975222302) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8929278100447367282850) (lf 1071946881670430756) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195205) (lf 129753513033766) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355901063) (lf 83572547936280) (lf 828753594659766310) (lf 13355901063)) (node (lf 1044936279962468516) (lf 1080956279210246184) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12249124504285601153036) (lf 9298167918430513791028) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7584210991) (lf 1130533263338471512) (lf 7584210991) (lf 7584210991))) (node (node (lf 96217938927759) (lf 810737553593761820) (lf 8707908156658962727000) (lf 96217938927759)) (node (lf 93089501971846011145191444) (lf 6641611576436974796824) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 122610110881991) (lf 1107970729612066824) (lf 122610110881991) (lf 122610110881991)) (node (lf 7047159865) (lf 7969876220142187741192) (lf 7047159865) (lf 7047159865))) (node (node (lf 10671546515) (lf 963865983540641827) (lf 10671546515) (lf 10671546515)) (node (lf 1548467) (lf 8855247889082935050268) (lf 1548467) (lf 1548467)) (node (lf 1843421) (lf 85222217875478) (lf 1843421) (lf 1843421)) (node (lf 3375385) (lf 91269397528596) (lf 3375385) (lf 3375385))) (node (node (lf 352291) (lf 131952334995532) (lf 352291) (lf 352291)) (node (lf 680003) (lf 9298239963929923944478) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 1130533259983028262) (lf 15906676933) (lf 15906676933)) (node (lf 3342675) (lf 108863999754296) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1597579) (lf 3162467) (lf 127557845188696) (lf 1597579)) (node (lf 10846892702916925472774) (lf 1135030259721961539) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 15503909063) (lf 8265105207707556298792) (lf 15503909063) (lf 15503909063)) (node (lf 15638257831) (lf 138005219033136) (lf 15638257831) (lf 15638257831))) (node (node (lf 110512261111941) (lf 13087408204) (lf 1098986069003108400) (lf 110512261111941)) (node (lf 11068532865973654683660) (lf 1008911879311720512) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 1843345) (lf 1135017065582264392) (lf 1843345) (lf 1843345)) (node (lf 132507192107241) (lf 140754334695542) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5570224147) (lf 1134996726765027356) (lf 5570224147) (lf 5570224147)) (node (lf 12416508055) (lf 900803493458673688) (lf 12416508055) (lf 12416508055)) (node (lf 48934106505241) (lf 972862741059141644) (lf 48934106505241) (lf 48934106505241)) (node (lf 210014640652382) (lf 1153055654153191432) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10330573028832560988180) (lf 963877534721294388) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 499765) (lf 9298167905236374257692) (lf 499765) (lf 499765)) (node (lf 1585320401457348696) (lf 13288128539) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3309863) (lf 1153055654958497812) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074084997) (lf 3408241) (lf 135256305746036) (lf 11074084997)) (node (lf 26940786663433) (lf 711654512695427100) (lf 26940786663433) (lf 26940786663433)) (node (lf 13490512069) (lf 8265042160611307880494) (lf 13490512069) (lf 13490512069)) (node (lf 132506789159081) (lf 891820488761327684) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 11476787339) (lf 878287699444989976) (lf 140753998102576) (lf 11476787339)) (node (lf 3288719401) (lf 1135030261064368224) (lf 3288719401) (lf 3288719401)) (node (lf 16443400389) (lf 9298240000213807661152) (lf 16443400389) (lf 16443400389)) (node (lf 9224480056519836713138) (lf 107761266884616) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537312403) (lf 1008893184392585246) (lf 10537312403) (lf 10537312403)) (node (lf 31339638497305) (lf 6420178592157042720796) (lf 31339638497305) (lf 31339638497305)) (node (lf 1008925627905540248) (lf 1130511268139532302) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3195139) (lf 1098955282677366796) (lf 3195139) (lf 3195139))) (node (node (lf 972878684850651272) (lf 963877535526600768) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 532543) (lf 8264925058224903012382) (lf 532543) (lf 532543)) (node (lf 1990885) (lf 2097403) (lf 1990885) (lf 1990885)) (node (lf 3359035) (lf 107763145932836) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4764852231) (lf 3441021) (lf 9002839860469435924516) (lf 4764852231)) (node (lf 89464347826477860678565896) (lf 86871082893342) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14564270217) (lf 7896107282434980642868) (lf 14564270217) (lf 14564270217)) (node (lf 8389501029) (lf 1044943975603830854) (lf 8389501029) (lf 8389501029))) (node (node (lf 85771571798154) (lf 963877532842246168) (lf 8707908145663846449220) (lf 85771571798154)) (node (lf 1466515) (lf 711652309108768792) (lf 1466515) (lf 1466515)) (node (lf 1098999269854576788) (lf 1130504670667014152) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 974935) (lf 7969741112153366380552) (lf 974935) (lf 974935))) (node (node (lf 47830836371475) (lf 1008898681950724136) (lf 47830836371475) (lf 47830836371475)) (node (lf 106115288604825) (lf 9297915703657241051164) (lf 106115288604825) (lf 106115288604825)) (node (lf 2056403) (lf 1130504671472320532) (lf 2056403) (lf 2056403)) (node (lf 3162383) (lf 1153012773601722382) (lf 3162383) (lf 3162383))) (node (node (lf 8117414155484147122316) (lf 1008916278633300040) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1441187619047669808) (lf 8265042151815214858270) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7047258181) (lf 1107975678689460260) (lf 7047258181) (lf 7047258181)) (node (lf 3211591) (lf 17181229094) (lf 3211591) (lf 3211591)))) (node (node (node (lf 40134926082057) (lf 107212853870620) (lf 8560118003799113007142) (lf 40134926082057)) (node (lf 1400875) (lf 900815592649981998) (lf 1400875) (lf 1400875)) (node (lf 1958091) (lf 8265042170506912530496) (lf 1958091) (lf 1958091)) (node (lf 132507192090799) (lf 1130538760896692312) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10671480971) (lf 864776894858919964) (lf 1153051261475323992) (lf 10671480971)) (node (lf 99517816152213) (lf 7895990173451506008088) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415255) (lf 698136016963354636) (lf 135804250415255) (lf 135804250415255)) (node (lf 1693418338057388088) (lf 1153029265873731592) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 118208171532423) (lf 1008913530592428078) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564851) (lf 7896071240443822080028) (lf 1564851) (lf 1564851)) (node (lf 1810589) (lf 972862741730230294) (lf 1810589) (lf 1810589)) (node (lf 3440925) (lf 127553281785876) (lf 3440925) (lf 3440925))) (node (node (lf 1400995) (lf 138549404860492) (lf 1400995) (lf 1400995)) (node (lf 1728707) (lf 8855220874082240544808) (lf 1728707) (lf 1728707)) (node (lf 15369543845) (lf 1130538757541249062) (lf 15369543845) (lf 15369543845)) (node (lf 3490135) (lf 134152767569976) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 1106053) (lf 3440987) (lf 127556503011396) (lf 1106053)) (node (lf 6778429477) (lf 1080981565829988387) (lf 6778429477) (lf 6778429477)) (node (lf 11953940561512599404548) (lf 7896071247040891846696) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047274567) (lf 138001863180336) (lf 7047274567) (lf 7047274567))) (node (node (lf 9740205152083657170950) (lf 95668451541038) (lf 1153049059096592422) (lf 9740205152083657170950)) (node (lf 3288686629) (lf 1135002773273673774) (lf 3288686629) (lf 3288686629)) (node (lf 1958111) (lf 1080969471202000960) (lf 1958111) (lf 1958111)) (node (lf 1080995317913796782) (lf 140753058881640) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 11745353871) (lf 89620667269148) (lf 9003074085033454960744) (lf 11745353871)) (node (lf 103915996881045) (lf 7379508360984463310872) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804116066455) (lf 738675560435449868) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072701) (lf 1153030365385375752) (lf 2072701) (lf 2072701))) (node (node (lf 13745439023113) (lf 1135002771931029550) (lf 13745439023113) (lf 13745439023113)) (node (lf 1466523) (lf 8265042150715703230492) (lf 1466523) (lf 1466523)) (node (lf 6510338079) (lf 11007123492) (lf 6510338079) (lf 6510338079)) (node (lf 3408159) (lf 738671705970737172) (lf 3408159) (lf 3408159)))) (node (node (node (lf 872488965) (lf 3178857) (lf 129757942218856) (lf 872488965)) (node (lf 11745435815) (lf 711652313672171544) (lf 11745435815) (lf 11745435815)) (node (lf 57729259987013) (lf 810743595539005486) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 891813891691561016) (lf 16577781927) (lf 16577781927))) (node (node (lf 6198790635083801870468) (lf 123156242235488) (lf 140750776483888) (lf 6198790635083801870468)) (node (lf 61026184060943) (lf 1008916277358231624) (lf 61026184060943) (lf 61026184060943)) (node (lf 131956429357200) (lf 9298167929425630068808) (lf 131956429357200) (lf 131956429357200)) (node (lf 17248952559) (lf 8707502788712033533960) (lf 17248952559) (lf 17248952559))) (node (node (lf 1220629) (lf 810734798842003486) (lf 1220629) (lf 1220629)) (node (lf 16577257623) (lf 963853888912982040) (lf 16577257623) (lf 16577257623)) (node (lf 5973286937) (lf 1098963530625744908) (lf 5973286937) (lf 5973286937)) (node (lf 141304224686273) (lf 108861046964236) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 119307280507017) (lf 1135006073083625524) (lf 119307280507017) (lf 119307280507017)) (node (lf 8389107741) (lf 7379454321087469649950) (lf 8389107741) (lf 8389107741)) (node (lf 193520556802136) (lf 16846094424) (lf 193520556802136) (lf 193520556802136)) (node (lf 3391789) (lf 127553416003606) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074183301) (lf 3375481) (lf 8560036937906308562980) (lf 11074183301)) (node (lf 31339370061861) (lf 900805697045331996) (lf 31339370061861) (lf 31339370061861)) (node (lf 15638012103) (lf 1080959575597350958) (lf 15638012103) (lf 15638012103)) (node (lf 1080992019110232232) (lf 1130531062973005892) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1946263563) (lf 810737553325326360) (lf 1153051259327840312) (lf 1946263563)) (node (lf 62126769446959) (lf 7084252369413516525592) (lf 62126769446959) (lf 62126769446959)) (node (lf 16443449541) (lf 1130484879457419272) (lf 16443449541) (lf 16443449541)) (node (lf 8389566517) (lf 134149546344456) (lf 8389566517) (lf 8389566517))) (node (node (lf 10268876933) (lf 783718705078321192) (lf 10268876933) (lf 10268876933)) (node (lf 4362543129) (lf 7895918118056491204636) (lf 4362543129) (lf 4362543129)) (node (lf 12765570287955020955674) (lf 1130531059349127182) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3318163) (lf 1153040261258608652) (lf 3318163) (lf 3318163))) (node (node (lf 1269907) (lf 1080969474624847936) (lf 1269907) (lf 1269907)) (node (lf 12953575599) (lf 8264952079822667284510) (lf 12953575599) (lf 12953575599)) (node (lf 1892547) (lf 882795697320525860) (lf 1892547) (lf 1892547)) (node (lf 3408193) (lf 134151425392676) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10134560903) (lf 3383707) (lf 1153030367264423972) (lf 10134560903)) (node (lf 128105521160359) (lf 783718703803252776) (lf 128105521160359) (lf 128105521160359)) (node (lf 5167996939) (lf 1008905279020564532) (lf 5167996939) (lf 5167996939)) (node (lf 1135039063399416036) (lf 1098987171132375110) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 25840603750407) (lf 1134990677303123992) (lf 8707836089169320017990) (lf 25840603750407)) (node (lf 64325255864371) (lf 6641584554839210524696) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426780905495) (lf 1130522262853320712) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986913337) (lf 972852292208689160) (lf 7986913337) (lf 7986913337))) (node (node (lf 118207768879251) (lf 1135014319756378152) (lf 118207768879251) (lf 118207768879251)) (node (lf 516147) (lf 8264925057125391384604) (lf 516147) (lf 516147)) (node (lf 1810525) (lf 1044920335634071572) (lf 1810525) (lf 1810525)) (node (lf 3178773) (lf 1153040261392826382) (lf 3178773) (lf 3178773))) (node (node (lf 855771350710796430) (lf 1135017070347386952) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1153027620231151800) (lf 1080950779504328734) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564517) (lf 882796796832153638) (lf 7852564517) (lf 7852564517)) (node (lf 3490121) (lf 15570108464) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 17181474884) (lf 1597573)) (node (lf 125906229469349) (lf 1135024762163740739) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 8265042157312772997160) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 138003205521456) (lf 7449927719) (lf 7449927719))) (node (node (lf 110510650499207) (lf 107214464483380) (lf 1044936275599491120) (lf 110510650499207)) (node (lf 7315267621) (lf 963869285968166964) (lf 7315267621) (lf 7315267621)) (node (lf 14966907023) (lf 9298122889031309770816) (lf 14966907023) (lf 14966907023)) (node (lf 62129856913457) (lf 140754334613612) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9731956873) (lf 963856087936163868) (lf 1153052362329145452) (lf 9731956873)) (node (lf 9002857885867424759956) (lf 8855247886883911794712) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076770979996205891734) (lf 85221546786828) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14020088509751603462204) (lf 1153040260990173192) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 48929945346057) (lf 900827139937992756) (lf 48929945346057) (lf 48929945346057)) (node (lf 2056347) (lf 1008892084881031196) (lf 2056347) (lf 2056347)) (node (lf 15101321431) (lf 1269808) (lf 15101321431) (lf 15101321431)) (node (lf 3178789) (lf 8781478922788425629716) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409392645) (lf 3162479) (lf 17181769832) (lf 1409392645)) (node (lf 8486285992611741450374) (lf 864774701003046936) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729259986953) (lf 9297969756748374245422) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584161833) (lf 1130531062167699512) (lf 7584161833) (lf 7584161833))) (node (node (lf 7379454317793767399558) (lf 131951059927107) (lf 1098997064119550000) (lf 7379454317793767399558)) (node (lf 131403384938639) (lf 123154966773836) (lf 131403384938639) (lf 131403384938639)) (node (lf 1990867) (lf 1135024762163740748) (lf 1990867) (lf 1990867)) (node (lf 17248952553) (lf 1153002877594271752) (lf 17248952553) (lf 17248952553))) (node (node (lf 29139004465157) (lf 878307491057238046) (lf 29139004465157) (lf 29139004465157)) (node (lf 1107986675349635222) (lf 8265105198911463276568) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 14564384921) (lf 10403037198) (lf 14564384921) (lf 14564384921)) (node (lf 141304157569216) (lf 135249326424076) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 119309428007061) (lf 900827140743299136) (lf 119309428007061) (lf 119309428007061)) (node (lf 12685058205) (lf 8855193846986918133790) (lf 12685058205) (lf 12685058205)) (node (lf 17248821469) (lf 16846258284) (lf 17248821469) (lf 17248821469)) (node (lf 3457327) (lf 17181098006) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1105927) (lf 3506553) (lf 972867685371478052) (lf 1105927)) (node (lf 57728185999397) (lf 1080949682140479516) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595147913) (lf 9298122879135705120814) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726091) (lf 1130537660042870852) (lf 15906726091) (lf 15906726091))) (node (node (lf 5167489029) (lf 900803493190197272) (lf 8707755023276515573828) (lf 5167489029)) (node (lf 62126769446953) (lf 8855139800492854706200) (lf 62126769446953) (lf 62126769446953)) (node (lf 14832672917) (lf 738675560167014408) (lf 14832672917) (lf 14832672917)) (node (lf 16980549861) (lf 7969732104954111623176) (lf 16980549861) (lf 16980549861))) (node (node (lf 12147990677) (lf 900812295390167080) (lf 12147990677) (lf 12147990677)) (node (lf 12416622745) (lf 6641584557038233780252) (lf 12416622745) (lf 12416622745)) (node (lf 2056413) (lf 698140415546802196) (lf 2056413) (lf 2056413)) (node (lf 3482023) (lf 91268994875406) (lf 3482023) (lf 3482023))) (node (node (lf 10478164998020038606868) (lf 1135014321366990912) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12819226783) (lf 864777994974527518) (lf 12819226783) (lf 12819226783)) (node (lf 1925283) (lf 972867689868099620) (lf 1925283) (lf 1925283)) (node (lf 3522881) (lf 101166210285606) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208351879) (lf 3506559) (lf 1153049058962374692) (lf 11208351879)) (node (lf 128104447385737) (lf 92368641032232) (lf 128104447385737) (lf 128104447385737)) (node (lf 12249124504285601153092) (lf 8855401024664405458996) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 138554371817700) (lf 140754334302278) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 87420906365063) (lf 756694358065217564) (lf 1153049061244076102) (lf 87420906365063)) (node (lf 64325255864357) (lf 7895963151853741735960) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038939215052822) (lf 1130534357481406472) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7852597337) (lf 1107960283043069960) (lf 7852597337) (lf 7852597337))) (node (node (lf 10268893319) (lf 95662612267043) (lf 10268893319) (lf 10268893319)) (node (lf 417819) (lf 810733699934355484) (lf 417819) (lf 417819)) (node (lf 8389369933) (lf 16845553686) (lf 8389369933) (lf 8389369933)) (node (lf 3162391) (lf 82473304375316) (lf 3162391) (lf 3162391))) (node (node (lf 8191210140077751713934) (lf 123156241842252) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 565315) (lf 9298122870339612098590) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 1130522264866586662) (lf 15638241477) (lf 15638241477)) (node (lf 3457357) (lf 16509747248) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1597575) (lf 3490145) (lf 134153707094086) (lf 1597575)) (node (lf 8412526037914533249156) (lf 1080987063388209219) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14430052551) (lf 1008898681950797864) (lf 14430052551) (lf 14430052551)) (node (lf 16040927463) (lf 130852286480432) (lf 16040927463) (lf 16040927463))) (node (node (lf 84122371432581) (lf 109960827043907) (lf 891820483057057840) (lf 84122371432581)) (node (lf 11068532865974057386020) (lf 900825488254632000) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 1974473) (lf 963880277192048712) (lf 1974473) (lf 1974473)) (node (lf 1657386792662171696) (lf 140754334629998) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1543675923) (lf 1008913529384468508) (lf 1543675923) (lf 1543675923)) (node (lf 12416606375) (lf 8265006119719660945432) (lf 12416606375) (lf 12416606375)) (node (lf 6510288983) (lf 882790748511567884) (lf 6510288983) (lf 6510288983)) (node (lf 9445872513900345000124) (lf 9003074032256896827400) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 48932092846101) (lf 107214463926324) (lf 48932092846101) (lf 48932092846101)) (node (lf 532541) (lf 8855401011470265925660) (lf 532541) (lf 532541)) (node (lf 14967038111) (lf 13153894427) (lf 14967038111) (lf 14967038111)) (node (lf 3162407) (lf 8707908119275567382548) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630814725) (lf 3309935) (lf 17181802604) (lf 4630814725)) (node (lf 22542605918217) (lf 1008889889079164952) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333745161) (lf 9298023799943902789678) (lf 57730333745161) (lf 57730333745161)) (node (lf 128108608430249) (lf 1130537659237564472) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9597722763) (lf 138551552508028) (lf 140753326932016) (lf 9597722763)) (node (lf 1071961176664260750) (lf 1080981567977685078) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14564352197) (lf 8855446079352376918102) (lf 14564352197) (lf 14564352197)) (node (lf 7986896947) (lf 91268592222216) (lf 7986896947) (lf 7986896947))) (node (node (lf 99516071190675) (lf 107212987531294) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737953542185) (lf 9298167903037351002136) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101272265) (lf 85221681004558) (lf 15101272265) (lf 15101272265)) (node (lf 1157563658807279808) (lf 9002749775282748817420) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 972878684850667668) (lf 107215269232704) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564735) (lf 7379481342685233922078) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 16510050422) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309875) (lf 91270471270436) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4764803079) (lf 3375485) (lf 140748494602276) (lf 4764803079)) (node (lf 57727649128457) (lf 810734804009386014) (lf 57727649128457) (lf 57727649128457)) (node (lf 119310502109321) (lf 8265006135112823734324) (lf 119310502109321) (lf 119310502109321)) (node (lf 68727060930637) (lf 140754334285892) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 702640716170477700) (lf 83567984533528) (lf 8707836088069808390212) (lf 702640716170477700)) (node (lf 1482931) (lf 6641539518842936737816) (lf 1482931) (lf 1482931)) (node (lf 1098999269854691476) (lf 85221278351368) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 2023543) (lf 1153011673687425032) (lf 2023543) (lf 2023543))) (node (node (lf 17044108140563) (lf 963862690173468712) (lf 17044108140563) (lf 17044108140563)) (node (lf 106115288703145) (lf 7895963154052764991516) (lf 106115288703145) (lf 106115288703145)) (node (lf 2056415) (lf 738675560972320788) (lf 2056415) (lf 2056415)) (node (lf 3211529) (lf 130851414065166) (lf 3211529) (lf 3211529))) (node (node (lf 990878240020267148) (lf 963880277192015939) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11806208975238779568176) (lf 9298023791147809767454) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876069) (lf 1130534359360454692) (lf 1876069) (lf 1876069)) (node (lf 3293509) (lf 130853024677926) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13356032135) (lf 107212585435160) (lf 972868784883105830) (lf 13356032135)) (node (lf 1044928033423917192) (lf 1134999474738790440) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344827939107644646129676) (lf 9298239976024551850036) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449960495) (lf 1071975468972752984) (lf 7449960495) (lf 7449960495))) (node (node (lf 10671497359) (lf 878300893853155356) (lf 1153049062452035672) (lf 10671497359)) (node (lf 93091568025198314593337380) (lf 7084333434206809341976) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804653084887) (lf 1130538755527983112) (lf 135804653084887) (lf 135804653084887)) (node (lf 1693418338862825560) (lf 8560172030501967134728) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 118208171532435) (lf 963865983540813870) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548459) (lf 9297969746852769595420) (lf 1548459) (lf 1548459)) (node (lf 16980386013) (lf 1130504671606538262) (lf 16980386013) (lf 16980386013)) (node (lf 3424537) (lf 9932505108) (lf 3424537) (lf 3424537))) (node (node (lf 417827) (lf 131948912148547) (lf 417827) (lf 417827)) (node (lf 1614019) (lf 7379481348182792060968) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 1071947981182058534) (lf 15906676901) (lf 15906676901)) (node (lf 3359063) (lf 118759604551736) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335443) (lf 3195235) (lf 129756868477016) (lf 1335443)) (node (lf 10847144907794660253730) (lf 1135030264486920288) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 14430036103) (lf 9298122875837170237480) (lf 14430036103) (lf 14430036103)) (node (lf 16577847527) (lf 17181138992) (lf 16577847527) (lf 16577847527))) (node (node (lf 92919001391241) (lf 117657408552995) (lf 140750642249776) (lf 92919001391241)) (node (lf 11068532865974057336844) (lf 1080969473349779520) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 1974417) (lf 8265105225299742343240) (lf 1974417) (lf 1974417)) (node (lf 141303419363565) (lf 630578717843881992) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10134659219) (lf 1134992876326379548) (lf 10134659219) (lf 10134659219)) (node (lf 16577405095) (lf 7896107267041817853976) (lf 16577405095) (lf 16577405095)) (node (lf 5973401625) (lf 1044920335097200652) (lf 5973401625) (lf 5973401625)) (node (lf 210014640652350) (lf 90169349013516) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 10330573028832560971784) (lf 1008905283517022260) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4094074909) (lf 9298239962830412316700) (lf 4094074909) (lf 4094074909)) (node (lf 1585320401457348696) (lf 13288824902) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3326247) (lf 101165136543766) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221568645) (lf 3457393) (lf 17181868148) (lf 13221568645)) (node (lf 57727649128487) (lf 756690508969213980) (lf 57727649128487) (lf 57727649128487)) (node (lf 119310502125765) (lf 8855337970971087274030) (lf 119310502125765) (lf 119310502125765)) (node (lf 1080992019110461640) (lf 1130512371275055172) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13624270987) (lf 711652308504789016) (lf 8560262128882793775160) (lf 13624270987)) (node (lf 4362477615) (lf 1135039057157390448) (lf 4362477615) (lf 4362477615)) (node (lf 14161584277) (lf 698134917183275016) (lf 14161584277) (lf 14161584277)) (node (lf 2007157) (lf 108860778528776) (lf 2007157) (lf 2007157))) (node (node (lf 12147925139) (lf 1008913529518686238) (lf 12147925139) (lf 12147925139)) (node (lf 3825639465) (lf 6641539521041959993372) (lf 3825639465) (lf 3825639465)) (node (lf 778333) (lf 891797947900542990) (lf 778333) (lf 778333)) (node (lf 3219847) (lf 8707691942095406694412) (lf 3219847) (lf 3219847))) (node (node (lf 237595) (lf 1008911880586788928) (lf 237595) (lf 237595)) (node (lf 4228243487) (lf 8855220868584682405918) (lf 4228243487) (lf 4228243487)) (node (lf 1876163) (lf 747687708499165220) (lf 1876163) (lf 1876163)) (node (lf 3391803) (lf 108862657576996) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2617434119) (lf 3473789) (lf 1153022670682914852) (lf 2617434119)) (node (lf 101716168335525) (lf 963857191340261406) (lf 101716168335525) (lf 101716168335525)) (node (lf 15638012041) (lf 8265042163909842763828) (lf 15638012041) (lf 15638012041)) (node (lf 7315693645) (lf 1130531063107223622) (lf 7315693645) (lf 7315693645))) (node (node (lf 85771370446980) (lf 1008895936929988632) (lf 1153049061109858372) (lf 85771370446980)) (node (lf 1990835) (lf 7895918115857467949080) (lf 1990835) (lf 1990835)) (node (lf 1761367) (lf 882790748243132424) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 8707610875103090622472) (lf 16577781975) (lf 16577781975))) (node (node (lf 47830836371463) (lf 1008913530189774888) (lf 47830836371463) (lf 47830836371463)) (node (lf 864792845361676440) (lf 6641611578635998052380) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1728667) (lf 882790749048438804) (lf 1728667) (lf 1728667)) (node (lf 3211535) (lf 972855590743572494) (lf 3211535) (lf 3211535))) (node (node (lf 1302559) (lf 1008916274136809539) (lf 1302559) (lf 1302559)) (node (lf 1441187618913452080) (lf 8855337962174994251806) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7047258149) (lf 140748495478820) (lf 7047258149) (lf 7047258149)) (node (lf 3227975) (lf 12348489776) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9740061028098481635332) (lf 89620802043934) (lf 1153029267886997542) (lf 9740061028098481635332)) (node (lf 385067) (lf 95667175915566) (lf 385067) (lf 385067)) (node (lf 1663119) (lf 8855337980866691924032) (lf 1663119) (lf 1663119)) (node (lf 132507192058031) (lf 140751985139800) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11745222795) (lf 878307490923020316) (lf 1153052360986968152) (lf 11745222795)) (node (lf 134702859493557) (lf 8264925054926368129048) (lf 134702859493557) (lf 134702859493557)) (node (lf 135804116164807) (lf 698139315498287116) (lf 135804116164807) (lf 135804116164807)) (node (lf 1693417238545760312) (lf 7969885227341442498568) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 14429708439) (lf 1080959575597105187) (lf 14429708439) (lf 14429708439)) (node (lf 1564843) (lf 8265006121918684200988) (lf 1564843) (lf 1564843)) (node (lf 16980353181) (lf 1044920335768289302) (lf 16980353181) (lf 16980353181)) (node (lf 3473693) (lf 129752305074196) (lf 3473693) (lf 3473693))) (node (node (lf 1466531) (lf 138546787221571) (lf 1466531) (lf 1466531)) (node (lf 1613893) (lf 7084360464600666636328) (lf 1613893) (lf 1613893)) (node (lf 9003074085041038983332) (lf 140754334040102) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3539287) (lf 135252279214136) (lf 3539287) (lf 3539287)))))) (node (node (node (node (node (lf 1138821) (lf 3490139) (lf 129755526299716) (lf 1138821)) (node (lf 6778298373) (lf 1080981571400237142) (lf 6778298373) (lf 6778298373)) (node (lf 13490495621) (lf 8265006128515753967656) (lf 13490495621) (lf 13490495621)) (node (lf 7047274535) (lf 108862053597232) (lf 7047274535) (lf 7047274535))) (node (node (lf 9740205152083657170948) (lf 95667175841838) (lf 8781713119864653971494) (lf 9740205152083657170948)) (node (lf 3288686605) (lf 864790094165835828) (lf 3288686605) (lf 3288686605)) (node (lf 1958031) (lf 1135012667535753280) (lf 1958031) (lf 1958031)) (node (lf 1974385) (lf 140754334580840) (lf 1974385) (lf 1974385))) (node (node (lf 6420178585566483398790) (lf 85767007789084) (lf 1153051262549065832) (lf 6420178585566483398790)) (node (lf 134702322458773) (lf 810731500911099928) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061571270) (lf 1130493675819008012) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1711436585663037500) (lf 8560262102494514708488) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 31337759301653) (lf 864790095440904244) (lf 31337759301653) (lf 31337759301653)) (node (lf 2056371) (lf 8855337961075482624028) (lf 2056371) (lf 2056371)) (node (lf 778327) (lf 16845668388) (lf 778327) (lf 778327)) (node (lf 3440927) (lf 972858889278455828) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409359877) (lf 3211625) (lf 130857453863016) (lf 1409359877)) (node (lf 96218610196615) (lf 756688309945958424) (lf 96218610196615) (lf 96218610196615)) (node (lf 40136939708425) (lf 7896017207143898185774) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 1130512370469748792) (lf 15503777959) (lf 15503777959))) (node (node (lf 7379382255801213173892) (lf 123154966773827) (lf 1044953867785797680) (lf 7379382255801213173892)) (node (lf 61026049777679) (lf 1080973871396290632) (lf 61026049777679) (lf 61026049777679)) (node (lf 1728595) (lf 9298239987019668127816) (lf 1728595) (lf 1728595)) (node (lf 141303419347177) (lf 81372987424776) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 29139004465171) (lf 878300893987373086) (lf 29139004465171) (lf 29139004465171)) (node (lf 855785096216887446) (lf 1008889885857775640) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 12691792317210438467608) (lf 1107970729880502284) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 141304224555201) (lf 118756651761676) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 119309428007063) (lf 1135006070465912884) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953559221) (lf 756691603917439006) (lf 12953559221) (lf 12953559221)) (node (lf 15101321433) (lf 15570526312) (lf 15101321433) (lf 15101321433)) (node (lf 3457325) (lf 129752439291926) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221666949) (lf 3408249) (lf 8707610890496253411364) (lf 13221666949)) (node (lf 26940786647049) (lf 85771571265564) (lf 26940786647049) (lf 26940786647049)) (node (lf 13490512009) (lf 1135002771931103278) (lf 13490512009) (lf 13490512009)) (node (lf 1080992018976014504) (lf 1130533261996294212) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 42333143932939) (lf 878300893584719896) (lf 1153055657374416952) (lf 42333143932939)) (node (lf 4362477609) (lf 702645109854011416) (lf 4362477609) (lf 4362477609)) (node (lf 14564237461) (lf 1130485978969063432) (lf 14564237461) (lf 14564237461)) (node (lf 7852564533) (lf 135249057988616) (lf 7852564533) (lf 7852564533))) (node (node (lf 12147957909) (lf 810740302842593320) (lf 12147957909) (lf 12147957909)) (node (lf 3825541145) (lf 8264852999531353325596) (lf 3825541145) (lf 3825541145)) (node (lf 1827037) (lf 1071941932995690510) (lf 1827037) (lf 1827037)) (node (lf 3326211) (lf 9003074034455920082956) (lf 3326211) (lf 3326211))) (node (node (lf 1269899) (lf 1135012667535654947) (lf 1269899) (lf 1269899)) (node (lf 12953575583) (lf 8855247890182446678046) (lf 12953575583) (lf 12953575583)) (node (lf 1892515) (lf 1130511269615927332) (lf 1892515) (lf 1892515)) (node (lf 3440961) (lf 135250937036836) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208302727) (lf 3408255) (lf 8707836070477622345764) (lf 11208302727)) (node (lf 128104447402121) (lf 810740301567524904) (lf 128104447402121) (lf 128104447402121)) (node (lf 1925323) (lf 1080962874132234292) (lf 1925323) (lf 1925323)) (node (lf 1135039063399416036) (lf 1130537660177088582) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1215997189164187654) (lf 1135014318682636312) (lf 8781623065464292442182) (lf 1215997189164187654)) (node (lf 29140480991253) (lf 7084306412609045069848) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038939215151174) (lf 1130531058946473992) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986815065) (lf 1044909887320358920) (lf 7986815065) (lf 7986815065))) (node (node (lf 87421443301511) (lf 810743601377476654) (lf 87421443301511) (lf 87421443301511)) (node (lf 516139) (lf 8855220867485170778140) (lf 516139) (lf 516139)) (node (lf 6510321741) (lf 1130531059751780372) (lf 6510321741) (lf 6510321741)) (node (lf 3195157) (lf 8707908115977032499214) (lf 3195157) (lf 3195157))) (node (node (lf 999886538786652302) (lf 117658683621452) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 140750441922748) (lf 1134993975838081054) (lf 140750441922748) (lf 140750441922748)) (node (lf 6778560549) (lf 1130511269750145062) (lf 6778560549) (lf 6778560549)) (node (lf 3539273) (lf 15838576688) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 1138823) (lf 3408225) (lf 118760544075846) (lf 1138823)) (node (lf 810740302977712260) (lf 1135024766928781398) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 12027664485213765386246) (lf 8855337967672552390696) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7986798663) (lf 127553751547952) (lf 7986798663) (lf 7986798663))) (node (node (lf 92919001325703) (lf 105564056191040) (lf 1062950674377408560) (lf 92919001325703)) (node (lf 7315267597) (lf 1008905282241953844) (lf 7315267597) (lf 7315267597)) (node (lf 16040648847) (lf 8855446067257749012544) (lf 16040648847) (lf 16040648847)) (node (lf 62129722695729) (lf 1130537662861443182) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 9731940489) (lf 963877533110681628) (lf 1153055660864077932) (lf 9731940489)) (node (lf 9002839869819446395028) (lf 9297969744653746339864) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061472918) (lf 137998104920076) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141304224719085) (lf 8707908112678497615880) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 48932092846103) (lf 98961147199523) (lf 48932092846103) (lf 48932092846103)) (node (lf 9224227824150015983770) (lf 1080949679992700956) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843423) (lf 2056240) (lf 1843423) (lf 1843423)) (node (lf 3195173) (lf 9002839851673342902292) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630618117) (lf 3211631) (lf 130857722298476) (lf 4630618117)) (node (lf 1384489) (lf 900803498022076440) (lf 1384489) (lf 1384489)) (node (lf 57730333745221) (lf 864786791067549742) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129453998121) (lf 1130533261190987832) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7379454317793767399556) (lf 131954482741360) (lf 140751984590896) (lf 7379454317793767399556)) (node (lf 855780147877691534) (lf 131951059927116) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1728659) (lf 1080987063388209228) (lf 1728659) (lf 1728659)) (node (lf 1153054011731837160) (lf 82472499068936) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 83417800140907063963435012) (lf 900806791725080606) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1107989974287171734) (lf 8855401009271242670104) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 123709622509769) (lf 738675560569667598) (lf 123709622509769) (lf 123709622509769)) (node (lf 141304157438144) (lf 17181016076) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 119309428007049) (lf 105558217064483) (lf 119309428007049) (lf 119309428007049)) (node (lf 16980091061) (lf 9297915704756752678942) (lf 16980091061) (lf 16980091061)) (node (lf 17248821465) (lf 15973179502) (lf 17248821465) (lf 17248821465)) (node (lf 3178801) (lf 140747555078166) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1006706695) (lf 3539321) (lf 1044925280483147812) (lf 1006706695)) (node (lf 57727112224777) (lf 1134992877669023772) (lf 57727112224777) (lf 57727112224777)) (node (lf 14564270277) (lf 8855446057362144362542) (lf 14564270277) (lf 14564270277)) (node (lf 15906726059) (lf 1107993270875504708) (lf 15906726059) (lf 15906726059))) (node (node (lf 5167620109) (lf 900827138058944536) (lf 8781541999571487998020) (lf 5167620109)) (node (lf 11216124835161333678120) (lf 9297861658262689251352) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 16443285653) (lf 1130493675550572552) (lf 16443285653) (lf 16443285653)) (node (lf 139104664461493) (lf 8707601867903835865096) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12147925125) (lf 900827139132686376) (lf 12147925125) (lf 12147925125)) (node (lf 12953526441) (lf 7084306414808068325404) (lf 12953526441) (lf 12953526441)) (node (lf 1810587) (lf 1130485979774369812) (lf 1810587) (lf 1810587)) (node (lf 3514795) (lf 9529851918) (lf 3514795) (lf 3514795))) (node (node (lf 10478164998020038606860) (lf 109956263641123) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1581121) (lf 7896071241543333707806) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 1044925283906158628) (lf 1990851) (lf 1990851)) (node (lf 3547567) (lf 118758396592166) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355835527) (lf 3539327) (lf 1153051257985663012) (lf 13355835527)) (node (lf 128105521160329) (lf 963862688898400296) (lf 128105521160329) (lf 128105521160329)) (node (lf 12249052438445024641036) (lf 9298122882434240004148) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 138554573168868) (lf 1044953871208480856) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 96216999387271) (lf 783715955829489692) (lf 1153051260267364422) (lf 96216999387271)) (node (lf 64325255864341) (lf 8264898033328603856920) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038389123694614) (lf 1098963530357309448) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7852597305) (lf 140746615554056) (lf 7852597305) (lf 7852597305))) (node (node (lf 118207768879239) (lf 95668450983982) (lf 118207768879239) (lf 118207768879239)) (node (lf 11584834534455200006170) (lf 7896017197248293535772) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6241755165) (lf 738675561106538518) (lf 6241755165) (lf 6241755165)) (node (lf 3211543) (lf 1153003977911222292) (lf 3211543) (lf 3211543))) (node (node (lf 303139) (lf 123151745384515) (lf 303139) (lf 303139)) (node (lf 581699) (lf 8855446048566051340318) (lf 581699) (lf 581699)) (node (lf 15638241445) (lf 1044926383417786406) (lf 15638241445) (lf 15638241445)) (node (lf 3490125) (lf 2097200) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 135253218738246) (lf 1204363)) (node (lf 1026919682161262724) (lf 1080987068958376032) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 127008023060679) (lf 1080956277062467624) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577798375) (lf 138004682096688) (lf 16577798375) (lf 16577798375))) (node (node (lf 92919001325701) (lf 109964250185800) (lf 972885277557686320) (lf 92919001325701)) (node (lf 11068532859376584917004) (lf 105562780565568) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 1646737) (lf 1008916274136842312) (lf 1646737) (lf 1646737)) (node (lf 1657386792662138928) (lf 1130538762775740532) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 3422724115) (lf 1080953531236483100) (lf 3422724115) (lf 3422724115)) (node (lf 12416606359) (lf 8855301930079440338968) (lf 12416606359) (lf 12416606359)) (node (lf 53332287348761) (lf 891797947766325260) (lf 53332287348761) (lf 53332287348761)) (node (lf 9445872513899808129212) (lf 1153051256106614792) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 48932092846089) (lf 963869287243235380) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362575901) (lf 9298122869240100470812) (lf 4362575901) (lf 4362575901)) (node (lf 1826975) (lf 13154607172) (lf 1826975) (lf 1826975)) (node (lf 3211559) (lf 1153049057888632852) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9463472261) (lf 3342703) (lf 135255903092846) (lf 9463472261)) (node (lf 57727112241189) (lf 1080947483117223960) (lf 57727112241189) (lf 57727112241189)) (node (lf 12101532535098123534404) (lf 900815588086579246) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 132506789388457) (lf 1130538758749208632) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11476770955) (lf 734172511369134104) (lf 140753461166128) (lf 11476770955)) (node (lf 1071961176664227982) (lf 1135024763506229334) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443449555) (lf 9298167937122211463254) (lf 16443449555) (lf 16443449555)) (node (lf 16577896691) (lf 9127198728) (lf 16577896691) (lf 16577896691))) (node (node (lf 10268876947) (lf 963857187447791646) (lf 10268876947) (lf 10268876947)) (node (lf 35737953542169) (lf 9298239960631389061144) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101272217) (lf 1130504671069667342) (lf 15101272217) (lf 15101272217)) (node (lf 3162371) (lf 828739301008605196) (lf 3162371) (lf 3162371))) (node (node (lf 7969822186296669536392) (lf 963875884313002048) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4362592303) (lf 783713201681711134) (lf 4362592303) (lf 4362592303)) (node (lf 1892581) (lf 16846340214) (lf 1892581) (lf 1892581)) (node (lf 3391797) (lf 11006246948) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1543626759) (lf 3391869) (lf 8560118002699601379364) (lf 1543626759)) (node (lf 57728185999369) (lf 864777999537930270) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595131529) (lf 9298023803242437673012) (lf 128106595131529) (lf 128106595131529)) (node (lf 8389533805) (lf 972886381565771846) (lf 8389533805) (lf 8389533805))) (node (node (lf 702640716170477700) (lf 107212584878104) (lf 8781623064364780814404) (lf 702640716170477700)) (node (lf 12148170899) (lf 7084261376612771282968) (lf 12148170899) (lf 12148170899)) (node (lf 1098997070428668052) (lf 137997836484616) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 974963) (lf 747672308155727880) (lf 974963) (lf 974963))) (node (node (lf 17044108140551) (lf 963862685005930536) (lf 17044108140551) (lf 17044108140551)) (node (lf 106115288703129) (lf 8264898035527627112476) (lf 106115288703129) (lf 106115288703129)) (node (lf 1826971) (lf 85222083657748) (lf 1826971) (lf 1826971)) (node (lf 3293449) (lf 135249460641806) (lf 3293449) (lf 3293449))) (node (node (lf 990895282651873428) (lf 963880284506996808) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1441187619047702584) (lf 900806791993557022) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315726437) (lf 1098968479434702884) (lf 7315726437) (lf 7315726437)) (node (lf 3342661) (lf 134151559610406) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7305658333200028598407) (lf 89620667826204) (lf 1044926379994775590) (lf 7305658333200028598407)) (node (lf 1044936279962468488) (lf 810743600102408238) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12249124504285601103884) (lf 900825483691229248) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7449927727) (lf 1130534362850115672) (lf 7449927727) (lf 7449927727))) (node (node (lf 11745239183) (lf 864776894657355804) (lf 8781713147352444665944) (lf 11745239183)) (node (lf 93091568025198314593337364) (lf 7379481339386699038744) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804250415303) (lf 140747891343368) (lf 135804250415303) (lf 135804250415303)) (node (lf 1693418338862825528) (lf 8707745983091911983112) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 14429642899) (lf 1008901984982138926) (lf 14429642899) (lf 14429642899)) (node (lf 1548443) (lf 7379562406379015110684) (lf 1548443) (lf 1548443)) (node (lf 15101304989) (lf 882790749182656534) (lf 15101304989) (lf 15101304989)) (node (lf 3375389) (lf 101165002326036) (lf 3375389) (lf 3375389))) (node (node (lf 1351843) (lf 131954482479180) (lf 1351843) (lf 1351843)) (node (lf 1630403) (lf 7895990182247599030312) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 1130534359494672422) (lf 16443547845) (lf 16443547845)) (node (lf 3408215) (lf 127555697705016) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1597587) (lf 3260771) (lf 134154915053656) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 1135039058432458864) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466154191170060422) (lf 8855446054063609479208) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911047) (lf 17181925424) (lf 16040911047) (lf 16040911047))) (node (node (lf 110511187435657) (lf 117657408553027) (lf 972886377069330480) (lf 110511187435657)) (node (lf 1433647) (lf 1135012668878323776) (lf 1433647) (lf 1433647)) (node (lf 15101141137) (lf 8855401035659521736776) (lf 15101141137) (lf 15101141137)) (node (lf 16175194349) (lf 8707493781512778776584) (lf 16175194349) (lf 16175194349))) (node (node (lf 12013707411) (lf 1135014318951071772) (lf 12013707411) (lf 12013707411)) (node (lf 16577405079) (lf 8265042148516679974936) (lf 16577405079) (lf 16577405079)) (node (lf 6510288969) (lf 1130531059214909452) (lf 6510288969) (lf 6510288969)) (node (lf 210014640521278) (lf 91268860657676) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 84122774184073) (lf 1008905279020490804) (lf 84122774184073) (lf 84122774184073)) (node (lf 8389107765) (lf 6420223629252828135454) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457348696) (lf 16845946950) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3424553) (lf 107762206408726) (lf 3424553) (lf 3424553)))) (node (node (node (lf 10000375941) (lf 3482023) (lf 17181884534) (lf 10000375941)) (node (lf 31338833174537) (lf 783712106733486108) (lf 31338833174537) (lf 31338833174537)) (node (lf 128106595147973) (lf 9298059828740921819182) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080992019110461608) (lf 972885282054144068) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 13624500363) (lf 878288798956634136) (lf 8707836081472738623544) (lf 13624500363)) (node (lf 7583703087) (lf 5829873772398985314328) (lf 7583703087) (lf 7583703087)) (node (lf 14832836805) (lf 1130480481410842632) (lf 14832836805) (lf 14832836805)) (node (lf 8389566579) (lf 118756383326216) (lf 8389566579) (lf 8389566579))) (node (node (lf 99516339658901) (lf 1134996726899245086) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825639449) (lf 7084261378811794538524) (lf 3825639449) (lf 3825639449)) (node (lf 761939) (lf 1130512367651176462) (lf 761939) (lf 761939)) (node (lf 3227907) (lf 9002893890470824935436) (lf 3227907) (lf 3227907))) (node (node (lf 253979) (lf 1008911876090257472) (lf 253979) (lf 253979)) (node (lf 516143) (lf 9297942726354516951070) (lf 516143) (lf 516143)) (node (lf 1876131) (lf 90170355744804) (lf 1876131) (lf 1876131)) (node (lf 3522875) (lf 118758262374436) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4764917767) (lf 3506557) (lf 1153029267752779812) (lf 4764917767)) (node (lf 92919941079177) (lf 1008893187614048286) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107668906121) (lf 8855337974269622157364) (lf 128107668906121) (lf 128107668906121)) (node (lf 8389501005) (lf 1130533262130511942) (lf 8389501005) (lf 8389501005))) (node (node (lf 85771571798148) (lf 1008889885857701912) (lf 1153051260133146692) (lf 85771571798148)) (node (lf 1482805) (lf 8264852997332330070040) (lf 1482805) (lf 1482805)) (node (lf 65426915254343) (lf 1130511267736879112) (lf 65426915254343) (lf 65426915254343)) (node (lf 135805928259798) (lf 1153012773199069192) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10256777027746147745798) (lf 1080956280485314600) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 516157) (lf 7084333436405832597532) (lf 516157) (lf 516157)) (node (lf 2056395) (lf 1130511268542185492) (lf 2056395) (lf 2056395)) (node (lf 3244303) (lf 140747018207246) (lf 3244303) (lf 3244303))) (node (node (lf 10551960982613777399830) (lf 1008916280780783688) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 141300197728441) (lf 9298059819944828796958) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852630117) (lf 91269867372582) (lf 7852630117) (lf 7852630117)) (node (lf 3293511) (lf 13153894448) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9740205143286557491204) (lf 86871082819614) (lf 8707836071577133973542) (lf 9740205143286557491204)) (node (lf 11745452171) (lf 963865987433283630) (lf 11745452171) (lf 11745452171)) (node (lf 1827015) (lf 9298059838636526469184) (lf 1827015) (lf 1827015)) (node (lf 16175194287) (lf 1130533264412213352) (lf 16175194287) (lf 16175194287))) (node (node (lf 96217938911367) (lf 900809546141335580) (lf 1153055659521900632) (lf 96217938911367)) (node (lf 101716973625493) (lf 8855220865286147522584) (lf 101716973625493) (lf 101716973625493)) (node (lf 118211661586583) (lf 698140415009931276) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072827) (lf 8560181037701221892104) (lf 2072827) (lf 2072827))) (node (node (lf 14429642887) (lf 1080959579020197934) (lf 14429642887) (lf 14429642887)) (node (lf 1564827) (lf 8855301932278463594524) (lf 1564827) (lf 1564827)) (node (lf 1826911) (lf 1071941933532561430) (lf 1826911) (lf 1826911)) (node (lf 3490077) (lf 130851816718356) (lf 3490077) (lf 3490077))) (node (node (lf 1351717) (lf 138551552344140) (lf 1351717) (lf 1351717)) (node (lf 42336097181701) (lf 7379508369780556333096) (lf 42336097181701) (lf 42336097181701)) (node (lf 1892455) (lf 101165472088112) (lf 1892455) (lf 1892455)) (node (lf 3211609) (lf 17181376568) (lf 3211609) (lf 3211609)))))))
set_option maxRecDepth 524288 in
private def p34385 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x185c31f47d38ab2154c28347af87060aba3cac7d310a6018492a42cf843e0b3c3d78794a4db184c030850ea4d70dd4157526987860c9c1b983e0a4cf186c133925788ae495a3b6c8510ed949961fa80430815498e08a815ea44318641fb8449244149862e285c7004148e691c87dea4a317b4928525f89fa158a92ec60b08210c8e02a841086430c84191838ea4b70c641c752598c3210fc92bc5ed0c8549563ed91e0810f192c3344085810a00040435253854619e2928c43f0c79493e30991d0a49b0fb4923524b85020e3a8ead1d50fa549260159230a48f00ac201461183e21844110524583e2184c11052438542087a920c7c10fc2478291fc3ef0c1e137c209523d8956144291dd1830fb5143e287879ca473202c3cd52378b921a1291ad1c5104948ce151821ea4630fb42f184028a1f1f043f084108a1b14342a8850ea45f14b4265522d8c1e1394209522b905248a6041875790161d5a913c1a500ca02aa197c62300d2107a196c32d06f60cba912c5eb0c85037e0f780dea43b07c490e52238f321d7e421875ea44313e420f521f800a060290ec60700ba08823b8c8330ee10c4e137845f0159053e105814f061f0c4c1b9830ea43706fc2c183c10e3e448c0ef52198b261054283521782d616542855215828215ec26a521388a217b431e5211a4223ddc0c98ff4a42306440cb8f78a07b40f47e482f11f05483e7538ec505e23aca581c1f70082083a337c3b90b0a1502335c34706862c0a2dcc66f0b7219aa906c85d0f4f20fc3d3514f90c2453c3d4c7cf0f51482e2fd8216a41315ec0ea44bd897a158a903c64b0d09481635b85f70da503ee07d8020a4070f241935201823a06028ffc5b90d0944ce89982aa83b307040ec482b8f8220aa39cc739104907662bd81d8a3fb053418651fb8b26158a8fcc0b501b147de37f872ea3eb04ec8f851f390de1efe1b787cf0f7d47c62bd83dc83d70f340f551ef8dbe0c9428451ed838207628f5c1c70382035a8e8c05523a147a688e835b02a1479e1e283e0a3cb015401491d08fb31d4c39cc7390fb210428f1c4ad0d754786309841187de10428efc04709a947761f780610825476e16a838ea3b307e431085d2a3af44e43a9478f8f1e47564298754a3a718cc10f913910491ebe42887aea3a30fbc2088081239f1f644288752a39b1b846d946b98ba61c0435c8562a3971c3c33251c98c2a18fa42bc3b707a91d2642b8749101e167a8e3c39707ad212642d86f90e971d2c424440187da10028e2c8510fb1470e8e191c51fa208c47e051c5849208f47da51c39f6e3f9411b8fcaa383019405344b7896e158a8dfc39f0e0d46f630a863ca3770c0c26940df85d61774018820881b71b4438a400781b6001c06f513d879644f22a0c5410b3d46961db91a4a3731b3436485d2a36f1b6c38d51b58746197c38551b38b4215061ec8477902a205c3e541e9838607a2238c4710a8211da39ec4eb07d745f43c343e983ee00ec2fc830104d20852057c3eb06e20fa2056c0af000a02b239dc0030e7a1cea8d8c0b901b146be2808562a35b16848d5c721235344844065199833a20443bac84b0ee91dae1fb91988e8b1d143b544cb8956142a25dc4bb0996158a8d3c2d5065146961cc83d8a3470ebc10b482d87ea07dc02480208ecf214c3b344ff90a220b223fc47908fe13fc2b151a19a92351c2b1519fa336209a8cec5fb0092102a3eac80b0fa9466e429878ea33313e4221841ea32f047c1c740c1838e03028c8c48309020ad23a8c78b0b421d4440c4783a3221e0a8cac6710569464e2fa8668a3232194406518f829604ec010518d826e051401041d78af6075a8c5c33307c546268bf85a083d7165c0e1810503d5461e1d483e6a30b0eac1f3517b838245ea3b4c8330ed11c5e37f8716a307214c3e947f590ca1fd28c0c779101d1e9642c87a4a2ff44a440747fb902e1fea8bec74b0ff145de0e09176a2f70ea40ec47ff8fa6214c3ff51778afa45da8bcc2c514f545de1d881d8a2eb1b141cf8708a2e718b4100904e907b192c3334695907a1a528b8c7b91096216a8b7c6170c79191e32386ed0dde3fd2323cff70de2406a322c6450b6e191a7fdcffb203e1bcc814516d8e9e217a431c8570cae1d2441d8698907b218c43288388e9b1d3441e514d874245328b5d12110a945a64339167a252456e1ce915aa2cb0d5c88d516386620e0c15c516183f607f41c7515f82e206ca553c2cb154d457637186e12035456e2b886c50e1145668a383d6a2af1f143bcc8590ef145568a383d48f6f21643db515387f20fec2b1512ba2561a628a8c1250d7a13528a7c657053145362b886570e15452e0de85710399452619c86c507aa1c1c8a3d1290f8945161d6813f07b9450e1a981b8a28315c4384513f828e06ea89ec1c302d207a289dc78d227321443ca51378efe0f6a89ac86f07aa1f363a887cc90371ce440d85b4a2671c8443587ad907e1eb23d5c8650f5544c608e8020a25f070c0f5512d89561352895c83b2253216442b51278f8644964328782a24721b43c4c8170f1144864328862a23f0dcc194511d86aa446e1d383e0a2330f643bfc86310ca1f0a3a7c74f0efd445e1d8857d03af07040a081d687bb07040eb43db87ba0d7c1ed5115837a15ac1cb81cc8b4b06fc2c283b903bd168e2d2853d0b45) (ReplayFast.packedGroup 6 0x13c42b15301a60208229a2c2a725d54d0e21d9264a68317b42289264891b098497f443f8bda10fa245c48b091948ce3069232a67f09ac2f7933d85fe085299dc60d10114cde1769336a67317ac31e532b8c1a009499553378bca082299ac2eb17fd4cce3059331804a4742997c2d506554cb608e81e8a6570a9c0409329a3ae087a993d27901054c962f78642a647116432244498c3211243215279a4f21d5221fc43f08154c86313822ca39f013c92e91cf00fd4c7e03380aaa38306948e05299a532104298cc05926314c7601982eb04114c6e22f803b04da489a98cc0b31ff54c5e2fc8214a62b0b541e4832a8a8f151c28553138bde113430c8642a623051c896530f82ca048a986c23d05422fd2985c065034602aa984c26d00764bfa3cac3c52239178e2f180330f2947ee25591faa60f00d42f39278a60b01843099232a60712bc09153018f221da409852ff8bde084a97ecaa3145e056452c52fb807a114c05452f98076083a97bc5930a0d4bd68cd82088f2b1e5420152f38b2e07a2978c33306594bbe9409222a5db00d420152eb8c0e090c10f48658c260184151886490b30ab442c44b9898612e2974c35107c14b9e1e183e2a5cb167c3d9880ea5c7016c92e82a50fb94b8616a8308a3c7189411642dd85ba478a96fc2810ba54b762e08664a5b702dc14152d9878e0f9a96bc5230a2a2cba96ac6150bd21a6c31f52d38bd218fa968c79b04454b3e3bc9114a59b0dd48f652cb86061342964c3c507c94b1e2b984d2a58b148c28a8a32a58744e411052c1a38a4782574cae9181605645d252bf8bb6205a95ec2a1043d1cfe39f80e69ff70a847fd52bb87520f7295cc3c703c9410e01992308ebf094c7db42418482415c821823d20951cfe3af873ea47748ec20952b7881617dc26a52b581661cea959c06910614ac601e92429b9737246e58562a2c70f248b152a38b2e079a943d2230bb600cc940c82724f3460c20152438bda102a91cc5150a462c72916c0590542181c10f52238bb618ca8f7d23924890b8e171836ea09f016c827486590ca47828e9c5f3081546de0688020a09f478430982a110c9411639480aea08316448974ffb81ce488c10f48658fc21e7410f42418482413c11c904484830904129904090b3188411648538066100a428c7690005212e0c083cb107f165c89748338c4e107a418c619083d208e31291ee90430164418481f847649e240bc60723a520562eb9280899b187426646478c8e3fea405c04f250d20260299242900f0fbc91640db8dfe036a401c587236d07360de81cc83c306fc0f0420983de08220e7c1bd039d07460de81d0839706f40e5440587da10120f1c1bf03c5077e0df81de844707c4111421b83e2086a209c3ef0825087e0f8821e843b07c410e47cf885e4a8a3c5c7cf0f151e063e787808f6b205c3da47ef902e20523f2c8170fdd1f0640b87e48e8f1f043a347638f821d8a3acc7c10eb11d0e40587428fbf202c3ef476190161d823f6c83f0fd91e8641f87a08f73212c3dc479f90961e7a3d9c8590f650dbe42c836e8fd721643f547bd90ca1ef23a0c8330e811ec642987b08e6f214439b45b5904616d2400c8210b691fce40f85b48a8b20242a247bd900215123dac8070a891ece401854489531fcc254436f8f7a0dba169c7b505a51ec63d882d28e831ecc16940038e82000a39fc73f00051cde39b80028e871d0c00147478e8e000a2e4c5c90ccd48260e09208a4bb016c92e4313835e0c4a922c06124890cbe1fb832ea41707dc90551e38e02478a8f0c06123c1037e12680dea34707dc8d1476b80e61daa091c1c502451aee38086ba850707ec141422d83f208b20e9c1c103a507560e081d483b707040ed421783ee085a10ac1f7042908460fb8210842707dc10947158dfe1c52389c6ff0e25107e1fb841e841f07dc10741e78386079a0f6c1c303d907960e181e48e331bfc38c5141874a4502205c3f5081514163118504a33b0fd48ce52af87060df419452ad8956141a955c16100414aa62f891caa54f10bc94452a58166039a951c0332511474e11e91d2a543112c1fb84f7065d4a7e2f992648f3b1f043ce528184a64a0294ec315071d4a6e30e86dea3a707c4151868d23a5143e302850ea35b160c8d65299a46a18ca94bc5590a214a56387920505be04c2949d15707a5133691b86de897b133425e529183e20a9c10f440387da100a923c3ed0bb6491a110c1f104414a3e3028410a51b009c0c98082a51703f4010523383e248ca944c3ed0bb6100a402c4e70ff315143fc884b10094a1e3039242817302e42b152858bb61804346863290571d644158632a50720ac3ac52818d1e18ca93dd1d50105497e08a818902bd48860d4927a9087475c03e45038a06497a417c073244112e625c8562891b12342b1450587ee01cc282841e903b19e42da882f10a62072418c2a10c2607c4940883110861e6411152818c921a2c33c475b90a21d6a93fc84310610b3e0f882cea4fb06ac93dc039015520de3ce87c1106d1eee43287bb06dd494630c9250a4f307c4150808523ae086a921c1f10476490a93bc6b70dbd49d62f4864b0d3619a2939c7590f821f84207c3ef081d49c60d5926f8072029a920c0612482491226dc19f0155135e26b854909b54906920879c8fbb039c3af87dca4ab)) (q (ReplayFast.packedGroup 6 0xac9a992470fa2460c8e28827250a39a4a6594c710460154a64851d0105208e4118e64a997014c0404e699b1a4d4c9239183104e4a1437383fd0a26153c2ae86050c0e1344a6388238aae15747348de90d6e208a9a9c02b26a5532602a8412a98f12042418d232692351aa62c64b23b14b2e26981c50382153c2ae92cb02a1530e0e281c309f20602a60c05300a2377c18d8d72a67b08bc12b824f1bfe4cf46df54bf8be652f6227840aa973015412594b8a97708fca5cc197010549860e281c724c1387670e863ea96f1aa499154b58d521912a59c5e90d52116431e4e1d8d4e38723c7c78f00f9529ea538d8ca9630954a4654a7a94e36aaa57c051030a01f2a56c03d0072134aa55cd9d084a369aa54c54f0aba134aa53c28f1a0120ae02a868f0bae095421686051055529618d8e24a94700ec6c248358fbe20d2a50cd7706363882a4fd283010152762c28360a4c70614931548f838e070ca47549b8c3608b2a4cc37f070a108421684351c7638fc41986270ed613dc195549787ee1242a4ad495054a0a846fa54958ac2155c2a7855d1a620a8c8d05493838a071c10981f70b7a0082a48c3b907ad3346a488231048e3342a48cdbd04763332a47c10d020d523630291d0a91716f410940db8af20ebc06d548986020842a43c0cf039d5216112835304ed520e0a38359036d52060fd81f9055d02f62bd80bd016a158c1bc91eca8ff15ac9d5417ba2ee00fca23417582ea05ec010547d8b0606f42b587b2a8f712ac29584d2a8f309fc15a54778cc619842e946cf8d961b3c2e95475879616540be81e8a8e70f2c0b481e4a8e316540b581e6a8df16540b581e8a8db0f2c0bc81e48f0746042d0436183c20a763c1859e852f0a741b08296a8d714b4a295469a24244941e0942903c219c40708490a52f164c94b8490a43712ac2c984150a56486428486d502a6486a043c69f010d519e11282b2a8cb0ec438a41e38782078a9f9c57d27e5511e2be9446a8c70dd4a2e545b872a0af4a2d50479d9e41ac1219046a89317e410b42b78afa5122159c2b706fa0acaa30c0c328bf0504904541f875a507aa2ec0f70cfe0ad28dac5670e9246d2a2dc27d0531516624c872ca8af089419654558daa0ca29ebd3d70e15514e0a084d2a8a30894a27d2af056151363e68544a89715dc8a25449827e511a64acc9f0cb23252a23c3b107b9511636283a30cae1c1c42d885d0f721e9ca0453ef8efe1c7a8a4c6c50cbe4fd48a4885510b61eec3dc93eea83715d4a0d5443878a0ac2a20c1ff052950fe2b49174896712cc091543d807202a2a1dc3ab0e4e4dc2a1cc58f286f14dc2d8543587561c5aa19c3a903ad50c615f827d0cb2033c14c542f8d8a1be2a16c50510660ca2a15c67328530f042c58720a84f18b416490b2a84b0f0c1c754238736080419e82f8a84311a4060541f827e074aa00c5710cae500438553c3824a4f0aa0ec3c522c9506e3938716a46f170c91b54198ada1c2aa0bc3030da54d8e13e9362a2e70b248b953bb857e4eeaa0ac6db109245020f1d12303c5504e061829aa32b03848ca54118f761e8c14a540fa0aa42d48b8c5f504210bd68b882f4a72715cc9c9540d875247c2a05c4730a86166aa04c2c904020a54a03c36b05e950168d884b8a8070894158540184fa215442e87ab0f4e1d341548295046e1a4a9ffc6c5237d4ff639280aea7f708449fcc5f90bea1c629fbc27d057e0a629fac65f0ada1c329f9c3b10e2d4fc62b691b4a7df0dac14282f4a7db0d9417a53eb8452480a9f4c74310014f362c393cca7cf1b6c9f2c3bb0e3d4ba61e192e8a7c703dc15753e18ff613aa9efc34f07c14f763168698a7b7186c31e53d98ce61c829ebc7b510bd45568aa8708a7ab1b540a9832ca7a7451c385538ba71611b29e4c39f27914f462fb840aa79f19fc158484f8f9a213a9e6c6db0e3d4f2e42a9174a7930bdc3dc885b0e114f1e3a68696a78b12ac28453c38d7a0c329e0c58d0a6216c29dfc14706194ef60368020a77719cc34a53b98b1e16c29c6c26927191a5634a8720a76f164489e53b5a41a0a529d9c3ab27394e5e1e69396a76314542d153afa24607829d6d1210e3d4eae09581cca75344a48ba53a78a8611ca9d2c14d07b94e8e32f8b9ca74345ac384539f8e9621a29cec3c507cd4e6e1e282b4a73315dc95d53938b1a4e4a9cbc0f320814e561ad80aea72714a42d8539181e60ad29c7c74b10b54e3601d80aa8ff71fec436538b8fca217a9c4c5f904214e1e42d874b0df94e1642e87ed08e54e0e1fe846ca703011c8e9511b87860d2488d537f808a083a9bec15326f71b541955379844a0aba9bbc5ef04214dd62bb917aa6e715dc8f6537187860d441f2529d87924a7415c536f8076084a959c44d25654db6027807ca6d7064498e878f010944c60359130a6d3184c10f53678c0e014c11053658d46190293dc02b032e49ec91852a7804e4a348ea92a690b301b442c52c38c0e013c9618752a6c71eec3d18298a6b3009c9ac53618082084a9afc2470bca0bc403e935d8f1e082299fc045267d4bb62f392eca6b7165489753598862100a9abc5fb0092084a9aac0450bf20c1c10a53538bb649e29a8c3c322c94d3e302842d00521774415534d85060e3a9a5c02b01054d260129347809e0202415c82b010113ce23c84f189e6) (q (ReplayFast.packedGroup 6 0x782a0bc571074a1c2a9a9d12707ad395e04380051b4e10cc21a842d1c7652fc72b534f9c1e10b47034e3f886610d471f532180ea4c826bdc7a70f91146e28d81591af54bbe6c68da7047a3622971d2e31bbe09546f752e38476090c707485190a204c294ac6a90c7d0c8e1f08cbc810f0c8c94a8086a4c74b8c9318425085e395a971ce3b1c8610a471f5263a4c6396a043c1c5038e021c7fdc5bd0b7e0082043c1c7038a021c01085cb294e19a43558db892df01647fd4087a94e0c8c6c6838903820dfc0fc85cd0cd2021c35582b1291e5254477896f019e34a294cc5f3007a114c20552959b1a528c1458d00a50752ac6cb5263884639ba927c03b2925345668e828b1b9d25b64b68d14a37b1a9c31f4e759b0a09146c84dcb8ac2155c2a7855d1b96345a734cd43054237ba732caa1019e2912715c38906fe071c0e18107091e0ac2710c23b249d376e2f4869b2379375e04091d72465210e02988432465370e0888a649aff07140e0804505fe06b40a8476784a238aa191c3230ece369a6aacd091bea37a44118d309a9b498431e4d05804a00ac68a4cff8c363552670cd97084e3672660c37706fe0f8265eccbd057a0afc54e4cbd95060b2c53c4767a94e153c3b38ce10aba33fc22c84d08ecf071c0e294a70d5217a433485cb0b9a008401185c10b72338465e8cc11b1a0e241bf870f19fe10842228d051a9a0ac43b38d551afe370c6e98dc91b9b182c8e84dc3851634a26bfc24704a2370a6aac2650c7d35360e381c3092e041a682ccff088a155c6608561092133fea5386a919e717a433485c10c79338635485e90cd217049094cbd997a529c3548d8d0b7233cc67b870f03ee153c2ae8ce119d7011426c4ce18d5217a40e281c70042172c33447678c361d9a660d4a724ea330266eccdd0856109c71f4cdd9c7610c472b4cd9805200946824cc18646369a4c0c38906fe25f624382af0d091d9e130863e8647529c19187671c4220b6240882d086610b466c482d99c2109466e4767864610846c694a7105a25f421a8433085a1d9c68d8d051a2a345c0149381090633f42628cfb1a4a013c9af8183030a33fa3b3ce651b5e25b43b38dcc92db0a2c6e2476786ee0e14a5f8047098a0c443b3828b1aa91d9e346838906fe120c15a802504aa07041458d2f0166013c1528971019e30944b6812b0ecd25c651f849d16cd25b6067812712da25c439d497d905a36346798cbc905b0c8c6c68389038a0dfc0e3882d12fa32f46758cdd0d1a1094670848319820ad415281c113022d9c0678c449303070424e8a3f019e29f24bec1c7038a20b40fb8d8d07120dfc12a8433085a34547248e3b0d1a18041fb802109060ad469c897d0166013c152849d1ff629946f2825d293125f60228d5d004a39241c481c106fe0ad469c80b3009e0a944c08bfb16ce25f41058c2b024e04ac39d87678eaa01f2191cd8d0ece332412a8dd7064600946ed8d4d291a39a26a6cddb199236343b38dd70646071c0e2882d03ee35341fb8021008a09541c4837f0906464494187530eae44e43b688291cea110c9318d47009e202c6fa862710661dac26e8d7ea4c71a349428c3d054a34e26bfcd6924c635fa73ace75250a38fa6a0c04f00a235043b58d2aa507009404293490102060c6a08051298634aa734c025038e071441682551cc238ec729d2850bb64a026edccc91b1a1d9c6eb8323004a071c0e2882d04aa376c66c85db090e120469e92792691376e6648d8d0ece375c7298323838e07144168d8d1a3634541918e691a450c8e0e381c5105a345401585db1b1a09543468601250a376c4128d17238a0c8a734c02b2505375e6c68cc91bae1a347348d051a4600a4941c4812962345a710c5f3010d375e6a68d8d199209543b39283004a375c7328e211b9b0a2c6e64e218382110c5c380cf1931375e30280551c4202046e68757105218cc91185d91b8a13146eb52839b1a095468d8d050bba00a46ed8d170c0a015494c4ddb9b1a09542408d230c0218cc9418ddaa48f530c6bb4e699b1a0a2c6c24e658ac2155c2a7855d1b95393e71d8e211b89376e04280810306014467fd4c319fd35366648d4d0d0e363412a85610aae153c2ae8ddb1c9e394c6e5c28b1b95394e01294b09c9f341468b8e2180aa4d3a6edd4a70d3e363412a81c5038e20b46ed8d151a46345c015928500aa527a6edc1c7038a20b434382551c42392473086051bb5388601281c7038a20b434382550c02376c8e88e3a9bb700946b7c5db25dd35366c68cc904aa1d9c6d194a70d3e127424184431b1a0e241bf8385056a29ac53d94950c4e20cc3b584f706560d3c15e8a949a4f018440b482381664b8a3b3cd8d038a071c4118767197a33744168cf38516333266cc4811c751d9e6c68513294e07140e386f30dda1b9c66c882d19e61d9c692828b1bad33ce693828b1bb51d9e0e381c5105a1d9c694828b1bb91d9e26786b7038e071441685f304aa0ddc1c2870f0da60c242dc86870d3a33bc3b38085031a064c18f8d4c8ecf18043aa87570ece20a431985dd1a0a35540128193252a045418f8d6e99df348c1458dd299b3153c2ae8e211c96394c7328e4e9047144c6c694a707fa1bcc37686e719b209544114cd98a9e157466c8cef19ee33cc732c5f10d6e1c3ca0b84d29047363437386ed0a26) (ReplayFast.packedGroup 6 0x52cc66e421f9b5649d40384107820e25b400280871b5601c43b3838903820dfc10f8615105a0abc07b8006843f001404380431bca37a421380231b9a37d2083c96d000a021c02180710ece36ac10c80531a0233744c08107292a34243a991392466087c3098e609a13008c04049818d52192c30a89809a0336ac4b68071043233ee00285610aae52cc30a89718922041e1c4837f0562021c0e381c30216041a4b6c0710eda36aa416c64b0d361a12405c5e726d51f662f3931c8edb18642f486a90a9f111431e407180f21d9c6d5838903820dfc038854f08424a7c6a38da7085a10cc71f8e3b29560014011803f008220b46ae8dc51c92120c15a85dd0d1a34e402782a512e21f6403e88430eaa1d4c6f2919b0eda189c41982090ed61374093815f1aed1f660c18185248d153e6d3807100f236ac3ec83f70a9e008c0158029004e528c686880a8a9f1f6424080710fb2153c1fb876719f6528c021803f0082380c724868d12d933ee03887d90a9e33ec3b38dab1a1a379468080531a120202686c5f32685342670194951a1133ee6d58767000a013403a806f19de02046f292c31a71153e03881c1038e153c668c00501b9153e3ec848119f6176c1fe87d900e201e43b3838906fe0ac42a78ddf1c2a014ca55803f0082355c13a92a71c16110c2418cd117e9153e68094950a9e013c0408d098ea61d5c89c882925d6370a2a7cd310a9e014c40b4d01821638aa67dc0710fb20fdca51803f0bb61d9c9408cfb1aae4a142408d6899f71d9c3ec85db24f2176c94086270102021402781931a82123c2a792851b19153e2b085570a9e157424191a092db37146ae85dd1c92180431988271052466c3ab80df295e5282405cdc51aba17d46c8821705fe09da3ecc0710fb2202ca558dab0c96010401f80430ece25b43aa808100aa014c0288e3b1ac237246f48d790bb64daca52496d8ece36ac8cd88231aba393c6e286870bba082433482f10be2392a411d18325111f6603887670fb2202c4118e611ca638ec02194aa90471d9ca46480b804652aa3ecc0710ece07040e3896d00460372038c7671b56021c405807100da1f6472b88231a1237a49998df490471d9c043807100da1f646d5880b1cae208c67d8d05004a009c6868d171a4633f469385d9099e349267dc607010e01343b380810ea644e49758cfb054647447034cfb8ece181c8e88e609047021c0268e0f1a3a37bc74080251bad1f6624380719016021c02687671a2a01c472d8e071a7a345c05987d926921d4c89c875b245a37a4073829f054a39846d585f5010e005432591d90d3e48da3ecc4210866467471d4071810e01343b38071085a18149988605085a1d9c67d87d91a0101c6043804d000a1d9c6d58e0f1a3a350c0128d3501021d4c89c88231afa01c46f786131011208e6d58e0f1a86347404380051a6a208c740880b00f2054c03b86211aca0a7c34f92069b7b192c34e86849acb36ac0028d35009a1d9c01280810ea61d6c9524d15901634546e58e069a2b1d9c66c8dab10163594a468d151c1d35960438005269e372c69ac42d0856109c73794bf1c8534be697925d1ba525b69a78e071c1e385430091d09017021c03a880b00de00143b38dab090233bc4b68dbd1bbe0a2c6844cef8876474a4b6c96d19de38524b6ccd9010e013469a879b0eae02046a3896d086634526a3ce0f0866380a69ac60d2466087c668c2a71a69202e043806f00ea01cc02680790ece334413b84811afe202c70a8e031bbe34d47078d0d08664caa405c7671aca202c6a38d431a624afc69c480b9a021d4c3ab91391052370c405933b1d01370e6f78df5250a37926bfc43b233935963b38421233a34146e18d65086638fc6f28d771afe202c6ae879b0eae52ba6b2cd051afa37bc7348e43086235926e1cd43086634e26b2d4931cde1d4c6bf94af1ac934069a48d0099a333447078d0d010e01bc69a80751bbe01343b38dc32656120470a4dc3884210cc8ce8e029b7f46243854cd1810e01bc03a876719a21204a4a4cd186fe021c037838900ea0abc03c8dc28ecf36ac1178cd1296a4b8c9658d91010e01d41178cd1296a4b2c6c8808725c601b4a5a85610aae12443258cd1045e0e142ae92e30ece0c6c6df8255048e373c2fa8d91010e005400291d9042a0c0418e86ba9b7f33443b3822f269e35cc7038e0f2982093c3028dbf082217d46c887e1010e34343ac8005004a01fc99e81851aad1d9e3b3825704aa37fa3b3c7671c1d35566aa8dde99a333441178d91010e001497f4d91808239d2668cd91045e334430d8ddd237a33da6eecd9119a208bc70e861b1bba46f62f491bc9c3b186c2f4822f048e3872668ccd11bbe36fc11a8cd4a99f011426b54b59b223322965cd85049e369a927c171036902960cf80a49ceb17d41094d919b22362403392cb045e36349278e749b234b2c6c882391b194a5630d9294a953042404352cba59606bc0d4929929514b2e96592ef800a00dc0434ffb838a071c7fd52cba596043c043808d00ce08bca5a92eea5974a64117854f0aba02b422d92caa99b475494653018bca0bc498054cb84d61122a63c23b0542062c9b691d70435530e0678a8aa963109c20854ab8382071c06e54a7821e00dc05454a3838a071c0fc8075004152662f78448a92744e410d548f8b16)))) (q (q (ReplayFast.packedGroup 6 0x3c42724c1251c914cce1cc8708a6631ccc7f7532b8daa3472993c0fb225d4c762bc8718a61b14b497fc34d249d4bf62fa83109af735eca2d52ef86862d5a975c34d05aa345a971c3431fb94b7e39980daa597082c18452c38ca21c3c14a92bf83fe0c2a955c579075e4aaa95ec62d1fc94ac6112882ca5571b4438c52a78e5e3fba949ce1d10dd4a2e68e9289a246077a940cd1d26fa077a93cc7c507b14656a149195291d498e8b68750a4c31cc47f7524982ce4aaa923c0630151058632b827d052904060b0930281f7040407d523b837606d403280a8a42b14b42559214a473040c94540ff8ae20e9491c81cc81f303fc07c5239a2da450291bc7a70ef948b60a38308827304e40a48020a453455c1ec520b87720d149a98cfa9c5718ec7155203861e4d5c26b51fd875a47f28f5c343068a2bba8e7c147061d46860ba81e8a3130e0c1ba83891c853a061c18375061503e607c80209ceb04d40104e6987f2525a730c2d90d75396e185830d008a084a72bca13142e174a729c56d0ae22e32727d3c70f91392e6c883109c931af41884e3f87ba38fc8f64e43a2c24b7c1c74e3f807e036271dd1ed07ba00fc8fc40bb81760a0a718c14d03b5348e2bd8d229c57089405182769c4b12b42684e1d8f9a0f5a70ac1250d7a135a707c53928a5382e1dc81e09c0f0f2c1c74e038f4e516a6ffc34507ad35a61d68d689beb1954a0c4def84fe2ba21a0c34107b537a632b90349bcb1054286467d8cf619f42e94ddf877e4eea6eec03126bd146e212851a908708ec4214ddb80a6531a05ec1c10179375e02994ba9ba710aca5c481f80a6207a6e7c3bf27b1022e2f2808a9b970154a584dc9895651aa6e2c33d2889370e1ce93aa9b7b014c9a24d9d8a3e48e26c4c059257912a61f984a885a707d4169474183ea1d023d8c1f50f6135f61d08d349a3b162c68e4751874a1d421c2c069070935e630e8dbc9aef17e4a444d73886249226b8c3a327e935a62bd93a49acb08f4916480780be201a6b0c3c72081182e345860b054a3576324867883db165c0f645578bea155a6abc3ab283535562be94649a9b115c958483380ea20ca6a3c049241535061e09125224235026a1c3c728dd35062c58d1d03be1b540a9850a9a7b159c2d04d39a80e0a4a69ac56f290d34c62b79293290d34be2c894369a5b15bc1eb9157290d34ae2b5839d0a46167c8c0947e9a4b47b40bd80d89a470f748f680b5231d34761e0871e9a370e942b88779225207349e191409a2f0ebc0a386d10619345611292029a23161c1dd86db27de34120f6c3cd020a07b2686c5830b3d3426406859e9a0b0d141ed4d0182fa4a8a39ec73d03bd33f61d681d690a302cc016885099f716240ac81de99c31c948c24cdd8b2e336607a912e99ab167c664d1a90e3d2ba61e4937892e30eec33982c50d2925b629f853d07761b6c9f0871e905b05a41e583268ecf0ac415a80b527791d462b881ce8ac31d440f045578082085a2a7c5f12989146e01585db264e181401585db0a3a48ec201444b80a64baa1c2c447294d0dde229803d0155082638781078b5e1caa045c2f1041101c6038808b1991024e1ad82708117024c04580632951022e6d5810701160ddc034929906fd0dde977837686ff365c6d184231b39022e04992ef020e1d9c045837792da021a045c3890aae0dfc2ae81c300d20234033806501160224157850917ea2ba41bb4093a5de024c10fd1eb010d024e10f81070ece155c2ae806900ce024c048806300ca14241bf8389055e070c5328a2714a229bc0ac83778a3635ca10fc1071b56155c2ae8377010e01a40328509043e0e147038d731c16112c2708aa2870b1d9c0838377010e0dfc033838900c60abc1c2821f00d2155c2ae80650a1236ac0e1844b0a3629ac04792fc8a3735c41508d2a88974a64931438580d2155c2ae80650a12070c53d8a6514fe294c047851b1451087e1bb80871b56376c034821e86ef4bbc8f54107905a041c034844b07ee4bbca519261083e13e4950838506fe0cc2191c0a7015206bc139410780e2332497783770646041c6d5838906fe4a644b6808700ce018c15785610a9e36322b0c0631a59153e03392831b124c34150808b14f50dde0838da68647116c416410780e2041c22f8cc8820f36ac2f4810727b636ac6ed810700e20e241bf82b10a9e1584416837706fe1914045826f064525b608791ea905b01c466445619b5633ec6d581070bd235322a7c5610aae33544b8821f8ac2155c0318490820f1aa46d540719b56041c2a7896d00e2087c670454f9b5601c42f486a9105a18642a7482d9b3a01c466e882d004a009c67e8d05098e346c66c933f1a22133c3788d2499bb041ca55498184c23642416c107295636ac038927500aa1d9c0408753238a44e46c68dab00e217a441689810c3647443058d23051634bc130863f0d4e3a4a4c0c40d1aaa52549b4482d80aa02043a99139010e01b46d792331b11087e22891d2820f36340028087008200fc021802300e21d9c6d5838906fe25b4083861b043e20b44c082b5045a099466e80551a1234340c88d15010634043a991c51a5d345672491cf1a7134360028087007e008c6e68d689a1337347184d018fb20644914879299bb38ec6b08dc9101638924c0c1c1000a021c0858006905b186c00280870086) (ReplayFast.packedGroup 6 0x54e4a1392d321695686a948c0118e631c416486570b7242d2acdd4a118d5500633983a12801452e8a5951d86a202ba8a5d14b0756503a8c2c20105924152389c673058642dc38990b2a2974614a94914b2b41503e1e183e6a297452c10082c929c6503a8a5c39d15de3084095959b229546161e191852a39568e2bc91b90e291a0e115868305655686ad08b9aaa8355043d155a19b8a2d5aa8ecb992a3a32ea8ffd529157247fc1e283e707562aec5478dc514e147fe55c8a810ce629c4161862d216e42cc8e4861523fd1e1e28e81590f0e33eaacfcdcf22d637d266cc597078e3362acec4ab1a81566e8b6914cab3308949f15597a2d61c2aa83c5712a0e4532acacb0326fe074aac9c38f062a0aba41ec5e9107956462fc86d29b9315ec6e4558f8af6134aac6c27304e2028c31e4f8b85da0bac7c5420b86b2082c04b82708207040c159558b837a06fc5a35589a242200aac3c57909a156163168baaaa57058ca955583a28e215aac0d39f0df54cf62cb933ca34316548d04713a5aa47242f58712aaff080460f47bf84023f22144c39b05120bb417087beaafb4e248b887128177193c05d557b84023eda383c6570e0d55e61539078aaef164c6a0557582fa07b2a51d4a305ed55ce1cc870a9a4b45dc0bd8d2523f251e20b3c57b23f503ee07d816700411ae631186b8aae30d6c9fe556f84fa0e6c1b7556d8ada45d2383c6c50e0d55ae22d92708e1b0e7c38654a1878252849e654f78b2653da96cc3b125b1552e070954aa5170f2411283c10b163454945832885d31e941b782e90529538ea718cb10cb232eaa71c65729c5459e1ce9166aa170e74095950b1b8555a60a99510aacf049417954db8776536aab2c447014d52061e681052901465689291212329558e338871aaac30e4caaa555f872e0f629efc3c327bd557619b94071b85556e0fb81f904e554961b582d12a4955662db8684aa1f15c4a875557aa421f0aaaac3bb2a59506e289941aaaa71f0c89093ccaaa33474a47942903be1b54070867102a654daaa7c595245d55268929121291e50a40709548aa9b028c0db554b82a61b543389162aa9319c415c554782563dd2aa2c3c527bd54f61d587250d8f0f0ca9e46c18d821b1c2da55438c32174aaa0d1211b9d54fe0708d009a6b4fdc91b8d34aa7b0d3c1f1553b878e3382a9cc65918c954de1129162aa6b0f24112834f2a6a1e244368d1d28521b54338944eaa6b0d3c1e0858b291e077c07081532a6354c4574553385620d4ca98c3831a2954be33f9466aa3f0f24a8f54b9a9721dea8b3d1670f8a54b619c83d6aa570b6c68a5529869e02baa93c37507c15496194821905511d1e093812d0e8d1efe3df88610e0d548e3388802aa434494a47551fa24a44849408383232954762b8950f1665546e8ad9519a2d64f32a8bc5eb0c7e170c36955158f0221848ad551382e254462c9922eaa1f541c8ad519587824652a86c5b70da5542e3bd87b905e554262f586d2aa0f217c3a78dc2a6fb15c41d2937d0ea154160209316aa07111c28455018032002c06b4e5b87f60fd426843e58da2396a181c3af06060f92a7fd4970f8553f61e28ce0a9f70e5414a54f98b2e454aa7bc491082a1292a7ac39505314ac61ac92b09cb70ebc72d8718a9e70c34022830aa9e3003c00280d8a9df006c00680d4a9db162c1e081dea91f0f04a475361875a4d82109c21300760c229b0c13f26c2507aa75c72f1ffd53a61d391e6a9cf1cc4a72c5b92069538e32f8cae89d714fc27554dd81865372a70c5ef0bd60c3aa6fc3a5229621443a854dd824a076a9f5c67101c20aca0bcc17927d5536e9498720a84309fca1054d9844a09caa6bc1fb03f20ac2a6ac74d0d2552c623391faa41b48343834f37a11e412c1488f36a75f50a41e0858b275d084e18494b10425534e906829aa9a317d4333524b8e06492a340c6810d06174aa63c17902e60082958c2d5256153162348e3e86070c0c6aa4b2da79a2cb26bdcd7b29814b2e25584d909aa14ac94f47fb8ff6139a0a4c3ad02924b2a993c59722a64c9aa60c39507b152ee36891fc8f0f1e1ca5cc775033552d64f689f100414d86a58936106114a062c583c1224a448494054b1861217e418654af8b723f9aa54c6d50a2152961e583289c0f0b5470354a3824a511a72dc30b0bea396aa50c86d0f1233eaa4bd1211a39525691b8298a92717d441e548d87760f62a44c27d0525521e2c384eaa8d7451c1ec5465a28e4502155c3bf0ce60aaaa2dc3c7225d1a663158698a8a7165c89e5445a46e0a4a83bc24d20ed4df63c0937ca86f156c2a684d2a837054c0cd5419868a2382181c303288d501e8ab83d68e7b162439e53f58afa511c181871882cf059c95153ef83d62f429f0c16d27d547ae8f58c07068e2c52945c6d502a64a2a9edc72501b54f6633f82b2a78f0e948a553c38e5602ba9dec56d19054a261e0858b251250a29ddcf1104923b529d5c2d5064d4e960c48eaca6fb2184386406b83d201ac89753799f963d3c1538fe8a6d74da466d825319cd4da666b8e0104ae38429afc72f20454d3e01b80a6a6774cec76f4fb5a69e092c11f8fb4a69f3ad41198eb2a6930efc9e642fb85f60e3a9a2c46308e501b60b4882d06561894116806d03c94d0e2c38dcea67b054c0f44e318af638c299dced5046e)) (q (ReplayFast.packedGroup 6 0x1764413918322721c0c2af838d0aaa15340fb80011bc237dc1fb86230d7220542fc8d3b1bce48c46fc4d3b9aca08741518e051a7648c46a54e05890e36c26fbc25f1b3e01846c54de1870e0e0412f8269065135e637486e71c51356689c8de11c021ba470d86f31c1a4a849228e089a6f09a413687d11a6e384470086ef1c321bcc70684c51c0a176c20184c90066356269bc82504d2097c136822f0bb236a240ac7030e0207dc1fa85fb0ba51766381855f071a15542a681f70bb20fdc40a85fb0d7237da40ac70307160e0440a8de31c46181c94292231c661a1c30f91910d0920561fb87030abe1c041c685550a9a07dc40a86b90ba6187c69b86e91ca134de94286e91d2120562fa85f9102a181c3778df8902b20543778e8a8bb30e2c1c085d91cee34dc24382ae9a6f39ec6bc8e271bc6121c8278d369cf718143038dea9af31c0c40a8e7b0c3a1a1434392231c8e35e472a4e7b8dde205437490331d2e1bcc73d82091d3539de381870103ee0fd42fd85d30c3a37da6fdc6e91bf537de6fb86f30dce38da6fbcdf71c5238dc26286e11c6937de3778d499a921ba473d4d49898a1ba474b45d98bb2389c73192850dde1bcc71e8e67098a39622ecc6050bb238cc40a86ef1d123a3c3798e7704123a522ecc6050d1a4a1431985d91a9221946f34d4990ca378c6fc86f3098a37b269fcdf71a7e34cc6938d489bef471489c8d651bee49746f556658bb61764726563b875658ea799c28d1e65598e033803b04be02a2278c5ab09e159862fb912cacbf19546df565dacba2af432f8aaeacbb196432b8ab083a70ea40e9565b906611e48fd5633877615a4b1956598ce646b2b2bc3b90b0a46cab2ac3a30cae36fab29c591078e07a2b28c02b0bc2100ab27c45b294d04be0c38115006604baa82c3012a0948ae01582570c0a48ac91144db80ca00e426d564dac9a3c14868843121d15936b268f0d084e4362b26c42308563beab25d1392489477601291dcac93014c8eec23b010120d630991dc8c1720d43055647806a4cdab22cfb91f9a08d475c5229a4524452b00d60127c955feabf8c70ac8715cc26856418b0a16848d48d1c83b30ea40ec563f8b1a4f12664c583199158f629185a2a3430f1c8d0563b8e4e1c52896c5730a5244b2b1cc3ab2c6f1c9c1f35557aaae0f6ab1ac2cb298158ce1cc8d0d19aa203c40c91290f9a4cccb18c6e507ad4efe16a834d277d58be4249332ac5b0e64165865727a74f4ca6056298fde58a2b15d62707ad58a628f85a2ac4f56843e556258b4611dcaaa5135867244d2b11c3c1279954b61c9952ca3e709f48f98dceac43160428a859eac3f0e740e644ed8db613b2a95c3bf19a9383e2bd8e0e9c570d4c71542098d56082228dc0550a35374e0148dd2a8ff0d4ca954101826e0402729c5691ca534be2b98d2e811700c40454cff8bd633faa10c39d28fd03f607e9420a2930e8c8a44767a9ae1d9a69cc39b1a714f5e1cc93d6a8d3162ca34540987365022978c15325e136fe2b48dbea85b01cca165407872e501ab0ec6a7255546ae2c191ab0b3d586e28a852315b958661d18708ac2f0e840e74cd1801e3342a03d407039d12be09a84aeac2b44849a45613a2da4fc2b08c70b10be1fbc686560f877233eab06d32b2479471e1dc91c6ac170a94a4755a58b2614222a8c5512b495826039841e8c4f189c2e94efd9de63bf478356078d564aaab02c3a10399580e1d78718ac0356d44364cc999921682affc58327c957f61bd8371061557ee2c183bb072a46caafcc5a32bef11dc1ed55f58afa1c629b4c3bb235938b67169368abe715a42b38c18abe315a42b58b889c630eb47184a2f8a3e148c517536b8ad6159c5234eb79d6e3f941218fca9c0f070c7034d2d874234b2716d36b04a2095471655ef9a36203a167c2a3059d438e2c185a0a1a70e5c0e750c9a192434c21390e2abdb43247798efd884a3bf2864c42d08664322ae3d5c714a152361cc948cabd717d433655e9872a0eec15e83d8abcf147c48155e58a3e2e0aaf1c51f16a157860b893aaabbf160c8da42cf8c1a0b3a9fac3af27e957761aa872eabb745fc3844d3187420b1c69855d9875e1b3c38c4cd58b063352aebc395292157569e283250a0d4c3e1de829c895f12bc98755c383ee570aae9ca3b1afa296aae8c2bd110931e628f8c78ab9f2f34ae6cd7d167d572e2df85cd0cd94c3e16b930eab9315a42b585671721571e1638a56898315a42b38ab0896f130425b55c5872e0e6428a8b96ab8707e413855c18ef235f273ac0391cea02aaadfc069007602a214ec585053a077a27ec4fd091505ae0b585330a1156f61198fb6ab7715a42b38be6ab7315a499955a7895647ec23c850894cb2994ad355b78ad2159c6434fd5854a0a847ea55b58fde168260ec5151839569ead38a78a8d70e64a359332ab673ce4148904cab6316141dc8560ab5f4d4c0f055ad877a5272ad5c93527e2250aad4d3f114c5569e15d8a6886c316141dc8360ab4b156424855a18fde168a532c2bd058e2992aa0c5230df551c607a9470aa7303d4a3951579afa455ca605135877644d49e654d5aa824fda66ec3cb19b934d606786591a6947fe7dc93771fed13ae2759174a297535443547138e260ea4a074713a3fe54a48a58c71180256841d5862d0e2630a407b86830592) (q (ReplayFast.packedGroup 6 0x153426886b9810a4d54a1b407580ea20540428645010a17bc35c804d0e060e2c380838103ee1ab4428894f0ba6387c30d82b10abe37f2428c6ad10a2186c6fe823b1c3d205604285ef0d7236c22afc2a317e901d698485ef010a59ac03a8cf10c8a18fc22c861719ca1b8c67a4075810a4d549919436809b108402680750abe46746fb88150c4e38125fbc6a90cc921460429324902b01d4210919d009a157c6fb87399cda189e2d786268d7318549b246278dfe1ab4395455f8abe36a22dace7b19c6109466f455f809a34da287c6ff0e5501d602680851b3e01d421293571b3113ee042935680eb013403a8063002a1554381855f0e0207dc6d485ef0ba61854248407580760214a458074871b1aa432040758842021401d80a90716157c03a94a7021a030203ac0850076108405583870ab607dc010838d1cea058c091404d8842013403a8085007601a427bc0ab2b7e0fdc1c5855f07020e1c2ad81f7070a120408682b501824c84010838d1cea12bc091832f034635621c6c085041d01360268307071a35fc722438d809a10d404293570e023904111924d1ca1088e37486e11c4659a47264075809a35fc66f404d83ee1c0438183f7009a174c30f85550a9a157c1c686b90442113c219808507160e0403a8cd319ea33b420d84830572330c1538cd7047a1b6c5fb4075810a4dba026c44f085e10cc21085f90bea176c1f6848309ee013403a806919a633946748cf11986181c2408ced0c920a9c111850f19e9088e0f886b10b6a1e7411144f78bf20ff42a6855b19d616dc20f84830bf213ec6728cf109ee1b8467a44fb87ee02141c5855f03ee0e1405580c1004212bc107444f860e36a2089c1f105be02ac0c183ed0716157c086810f1a8a347c0608059004239d408988511acd0c1e0fb85ef2a850216042844f04ba09840fb82210bf236a46d986ef1b2502160428d9e84431c0c38083f70c4d0216227825d04c208840428ce719b64a84042822109f6337c39c844f04c2339c302825d19b608bc38086ff0dde33c467c9591060e37ec6628687250d13ee227825d06f20e1c27d4739889e0984110808519ce09741bc8387084a10a466f8ce509f71314263830d1a8d0216042844f04c236a2208c379070216bc1f091f6832f49cc0414085889e021440a8625032e1bbc3798d48832f113c04288150c4a097474d8e36810b10b43028055089e097411780851c46065c6639222832f00aca4f40858e72113c12e822f010a146c0cb8e790822062c6c086e91d2e13ec40f4411885a015491586871bf63a620cbc055089e08bc0cb830708223a3c3aa87e1a30659b2208c1910316353c19286e91ad5065e38086ff2b21021639c8e4d010a065c0c88de11c810216216860500aa08bc20887e10eb2021239cc44f04ba1ce43778e228e7308bc227825d085a181402a87391bd9207e380881e9bdb181491186ef198f1a1c74a481f8c4a1b7a287c7012499113e6c5850f104a44e4110881f089e37b4117966919e21b8467a831f243a331a287c221103e113c6f686ff0a1e337cb348cf10dda339467c85af2bba351a287c221103e113c6f686070a1e33c43768ce50e021b8467a8cf91cee1094671924d8c4613dc36f4e77845e1bfc9118687069e1cb2287d669103d113e6f69367089e10b4029850e889f4d9c3cb91831bda207c2278e772cd259949268e4d0dda3902b36c5db249939de38086ff1cee35fc73386ed1cb1113eb36844f233959be73386e11cd559b640f966926ce1e5c8c18ded2cca59b4926c433249959b637f8e550b5e0d3c39756698e021bfc73b53679bda08bc9b34e77860256426f6c81f04d636a241ac7010dbe137441a481facd236a41c083872cde07dc2f795432cda364c73b87030e0220542e98ded103e108431e91ef8d5a39b240fcdeb1c12054c3808d590daa1b7c27d817d02e239640cb881f117e078e68e858b03c537b61c083871bda0ca26fcc6db106937b6b398427045e1c041bc83810dfe1b7c26e84fb02e220d46f68197119e18ec6fc8dfc906b47bc41a56739caa59c63568dfaacdb59a411081f719ce17bcb368381070e59be30b8328acdb550c6718cd3045e4904210863d2cd71ab467c55438e061c041fb9542acd308843148276accf1c0c2af838d0aaa15347288e3d07ee1ae29a5c61d19d94a863798ce49d371b846bc84c51c693a566fd8e389d231bfc0838d78880311ac2004e8f88664d2a73dc42d086638f273bc38707020c9a702ce55084e33e26fdc37907021bfc6fcc3e10e5937de6fb8ce51cb2109c7204df79bee337c2158e3c9bef108c2188ce284430e041c3825f04d208841934de18992357a2ecce390dd23a6a110c221084209a412f8381070e176428283289ab30e041c383288bb3088469b85d89a7734ec6cf4d4b9b3210946cf4d3b8852369269bcd9f084210948ce8d988bb309b46d4422184da088469b85d91cb934de110826d1a6e097c9608df08bb30884136822f1a6e44e412f8df11c2217646a2821b8542016410d45d984da097c1108e11045e34dc89c8df1091e3a0c30682a304390886134825f07020e1c193825f0442352c73d4221845e34dc89c85d90442176412f8d37238a34ec2088dea9a77097c1348de31a7637ea6a5c3870702097c13483291a77111c28245d9845e097c1348d371ab2) (ReplayFast.packedGroup 6 0x3fcc0d780a70156043c1348fe11e4a0a2c7de44b7929e0fdc68c9011085e403c6cf83f525060fe427d84b70dd2405c27a8cda89f7253c1fb8d1909f6404268cc4210b8a16f41fb8d191a26406268ccd190842109c2118d1f20463b242de85c51fde190ca59826d206a34ce1468fc89a3f10842e285bd1a25346621085c50b7a0fd48068d138d5a18f2685c4210b8a16f431e4cf9803e0054006801b19e252d266bccd7278d33c6b098d7c99d707cc0fa836e99bf0b148d24bf58ae24e2ca0b494f929e337c29a8bf499bf226c66f4ce7874e0b541a48d1a9137226c6738ceb101e1de4894875108d6505a675c57121c5226e4a784971135339e4a7849712a6337c4a7889b19ce12544574ce7874a15c4b2f8df50caa150c9c54ce58d5619924a9c95307ea16a42d68d991b2e454a66fc94f092e22a266dc5c50b9e1b7a663ca03294224f24b5c3bb07ad253e66389df12d615c44a7880f21c5335e8b69416998f25ac5fac3f507f615cc5fa84d3198b1af409280fe97eb0fd41fd964292d7225c5fa8cc70a6e15cc4678cc510ce52849a48931272e25aa662c3f507f61de489493c72282049435e84d897eb144c4e98bf50ae23312663c51313a62fd42b889d70a5233164ef8cbf8b3e328eae0880e97eb161c4eb852917e925962d78db912c92fd62c189de92cb16bc2d385ab1b76454a4b0d263282d254e1fa900c929f44a43bc83f5228238549e348518c96193c15a481f8b6e1704334481b80ce4882403c5dd0c650bfe02991dd23aa0bfa39cc3a927391ae61d186570ad21c2a30fc3a91a450bfe2f082fe8c1f18c43158bac8beb17d47d084e3202d17d627084df1f55176695b84d289f71bbc80a44f7815e0f841d5872a889f113c7f2824d1fb9113e12482451fed0e1e32595590cc90c1e1838c1f0c563032183c62d0c62328a111c5752c75000627d8000810b0e948ac941680eb382470d84df1c19017e2cc872a809b148cb19402f835e02aa000c05f010a00bc000804d00ea39746738d8f070a201a03ac3072612338a026c001005e017c026808500ea38f472e83ed0bc217bc111933f2cd2358c73390430fa20e1c73686ad0c7d0e1e2ff86150c2e186c7318e6b1bd6192435881f11035088e02f8e270e72396411186170dd639aa111c05f1c4e17bc01780850e061c0437f81f70ba6088c4b291ef12c219544a9422380be09447044075889e00060008074814b0194052407580ea12046d840018002363a03ac05f1b3d00060428075000200ec034844709ed000603a8601005e1a242eb804d010a0e2c1c0800119be095431988252272044c2ec8de682270a8c2254001805e175c0268085051e044c1118cbf2a0a33c40009183104e4a1420086e1063a33d2000c04d24621b840008cf5102e0c746694223809a0954942882723065942089c02f009a0a3c03a8629010a38b4942882509fe044c111829f05464c8468542238c0200bc3448d5c822701343148e2d250a209427f80750c0200bc3448649010a044c33c829f05464c846694113810a01340178689250a00ac338807510521d5c0898a73092a29aa089c38b0702042cb248081056a013c9908d3280eb00bc338805f009a38f41478d1902264a144138825230601d4b288ce280eb017c71e802f0bae013404282232c9e396403a87cf26aa358a111c06300ce34fa089c05f04a608f412a8e271bd6088c671402f80be00bc0898e5e84470c741f4966e84431b847334113870e1aac736402f809a0214381870103ee0fdc18382231c8a39fc6c885f51a3e08842e98e11005e37c42ff861f1d060a8c3078ce7007601a422395bf02260852307c23b00a64ca4b244223890202141c58381044617646c78401847a362a111c2230c1e1004709460f8c1e1004744460f809a0214942882723061004307802b005e33a41c28d208c1f176c02684028447017c0fb8e470bea088cb3345f987160e042ecd1912641100638186ff2bd50e1e38186ff29a10bfe017840080bf017c28986b900be144c03ac54d0ab6134202fc2ff00be183c03a86ef1c5101d6307805f05fe01d417f841080eb1bbc71c405f80ea36a402f85db0bae59947208e470412395202fc387104e209441491830eae335c6d991c505fe1764026808503ee17e49aa805f103e39447118d5f10a2116c66f8055004e06440414851a38a1c0c380894f0ba618948f08de6903f01342018001251d0e1e66b860505fe01345fa805f0c661a1c0838dba80bf02149aa860505fe17640268cc51c6e388c6ad803308061f448e28387064a207c6ba84dd00be104a1c3c08507020e1c6f1824319b621441934cc584a6363a5fac04d1c6a2fd41298e1897eb18cc34381071d310bfeb34854d0ab6136404282ff26fd17662ec80751b5259a48e645d980ea17646bc8e70900f0a3c68f45d98bb2183e03a8da88bb333145fa80750c1e1ba42ec85db009a1aac3528e2f1c0238b4719828f1a4e116c6898de3021e598a307c6870c1e01340429223104a471440386e91aea21446e58cda998b01d41118e4490a300ec22d92268bb31b5442896690bb12fd66638ce5198a2fd2672c6e119af1ae473c4cc780ea39c40838e86998b59a436a8e910bb12fd603a8bf49987041c7464bf5820e214674386e11d31041e37f8106902b3a2c73986e3206501d603a84590ab6))))) (q (q (q (ReplayFast.packedGroup 6 0x331c50b87c2998f24f4470872513820eec4d09419143b0e541eb4a17877644849e68e1a934324f488b89a094071de43e295549343245410a89c1072e336c006801f00360054a5a856f039a1de43e28a032aaa2682501c93d13e3051c6d9493d927a28741bf8e04927b287449e89c10732336c00f8015001a006c3628339296a15b48ba93c910c20d9470e495d8cda40c24a7c6c5212124f64a7895d127a26842e585bd003e0054006801b042e0804a5a866d1aba3f0a4a7c34f042a24541d483c307c124f610a8dfa91c324f447083a3143923867088915129e2704a198e11122a35e42cb88e1198e384448a85931af1253e1ca893d927a172c2de8665129e25ee3959034927b003400f801b002a384448a893d296a0ea450b85cb0b7a35e48bb857f0cd2030c32c94d512f6479c7f382c9069e257249ec9c11c22245450b8e27134224f450e89f110c21f3470a8cfd283124f64548e11122a35e42be914511c2164c501920b19ba24f24f8cdf513e1389e50b89c1067238543e291291c2224542e585bd0e0e28743998e0c9c4719cc7f44e1f8d8a40c270dc5931405384650b8e11042a2704165821513820e5c66d801f002a003400d8e1b0f8a1de40e6856f2969386e1ed83d906860ce41db83b912ba26844bd92b11279384650b82151382506470a87c50ef2384270ac2cb07b5384610a89c1072e336c0e6856f13e108567088215223607241a785bd001a085c4bd89a119b6007c4ae820105763e141a881509c230dfc50e93fd0b9e16f42e285cb1cae0dfc50e83ab042a25ec88d89a10392336c00f800d0d0a19cc97488e102a20cfc7c64215842a446c4d081c919b616f400f800d0b9e384450e86d30d8a456c7cd885b02a21ee4a11939512b9384610a83c5223633843894215a23638444ae89a119b6085450e86c522b6216c3dc9422842b25742de800d042a172c2e285cf0e4a395c31f91731341384688d83c50b7a00341a7822507c20dd410b82b104e61a8427b4e09a28e52426c0c3b10da5336e6c088e1024a336c09283fb07ea15ec26c85bd0b9e35a47044e0d8cd24fca6f0c3bb1bc13826a2386d29c0b24546b489a09c030fd41fd958e99b724540958cdb134137f61d881da9bf735a448a4df186924b9a6f6c57b09b1336e6d98cda9aeb0e9c6ba4db387ea0fec368857909b136064548db3138236046f88ded0a72277a6f6cdfb07ee0fd46f6833913420b5467e8d1719b624526fdc5c50b7a027c04e89df12ba190c31883431fed37c66c08539035e17142de83f707ea277c1a9895d0c8618c48029011084e3b026f6ceb91fe2109c7f94de18726554caaa4db39bc2287497483a91b6537ae36d8de7a2d234726f0cde11bc70eac39293709bc3173c2de85c50b96395c6c085390a5a277c31e8a030dbe18ac36d902a9b670dfc48a4d91873245526c0cdb31b0236426d9c1251afd360627a89df024a17142de83f70b9e0fd426b86d311520d646c0416b8b2a05aa6c8c4f513be04946c888a89b33135c6bf86d29b23027c0dd4d818942027c31f84609aff0fd41fd857909a535e637f81c10afa454a6bac2d506920c326b5c9092bbe247a6b3c2d506920f0c1934d6386fe27fc6afcd591af9357632f8a1c9ab70fdc80c8d19084a40b26acd1810b45353e31695409a930efc8d54d45a03e3fd41768fbe9a7f054c36a850c9a6f3ed4b224d1fa352166a689c9d313c2172c2de83f907f6279433286551b563a342b1421f802a003410f4d0b80023744690828b1c25225e27a84930936225a4fbc6570cbe27da67cc5f51f4533961e3935a89eb13d4685842919f2339421085c50b7a0fd468990049a170fd467c83f7200133e627a8423085e0fdc68c901099cb13d41fb83f52032108c8064cdb86fe28724a9c5770b611f66145937c89eb342c4a984f519ca09b483487d91a1633e414690fa8fb3254c27a8ce504ce336c11790750fb2592c3c647d987ea254c27a8ce5212e09b48268cf9215209bc845822f0842005400687d905223e1c79c810f014e0504a774d0b9a3e3396672901a99f3339467c86a90d5643d267ccce51a16406a672ccdb084a0fd48014cdb87ee403a4a9c3f7201e10842e285bd0c860fd480d8425200513ee1458f4089eb0fd41fb84f509f610842e285bd0c7a0fd41fb84f509f61ab4b2644fba19210ac21a8431219513d627a8cdb0d5a13ec4a94cdb87ea0fdcb2644fb87ee0fd427d842308523bd24a9c3f707ea3bf24a7c5cb0b8a16f42e78e5713e2195450e46e987ea0fecac344f58b7a171421084f507ea0fdcaf6863d1e0d13d62de85c508420fdc374842309e91ba61fa83f7084217142de8ef11de610a431e8ef48b530fdc1fd92f689f73bc42178efe89eb10bc31e8efe896f400c80784271d7d0dfe1fb83f5129e12dc4a984fb09ea25941bf44fb87ee367c2128d191b5113d627a83f907f616a42d6856289eb254c1fb90190846259481144b7929e0fdc1fa8d19096e4004802842909ea33e42d1880f2252505c1fa828f1fbd13d625b83f507ee40044a78d19200a10a42168ebb0ea23c8c3bc810f09f512de4a78d19096e109c21184251d8213d4061810f0ea21de427dc80f0b4622a227ac94f1a3212dc2128f29205a1c142e585bd1fca0a3c6729024896f253c68c842107ee00540069011086610bc75e900f096e) (ReplayFast.packedGroup 6 0x3410a88fd120635e210ac875042a21ecb1988b51af222342c988a0911b58cc45a8de1131a2232481c80d224a164c2cb89029a330eec2c185691c51232e0068523119521d60068215112621d44f2c523068a27862b58d0d08ee397a4e9d2cf101d26360a68db289230e4c2484909a24a44842d28d3f27c9240e00688cb125a39044dd40158b2e0052248c33707ad0fe61e69390802b00541fb83f901ea1242467c3990cdd172e1b0866f054a46aa10ac2150b8b225c00f421593a6166410a800d0e66356a10ac00d13a6125c4d68583119e148c2e28215120615ac695859f121226322e2c9e1001a26b42cc85c50b7a18f400a873513ca40e481683990d1236fa10ac5cb0b7a0ec4a23857d1a9619a410a901c93a7125c00684a3003e34644d688cf0a460d141dd89d30ace343440c87cd143934666ad8497094613d429d800d0e5e47dc2bc83f707f20fd468c928323f5397e1cb896a9213203c3bc89092229395e72b800d068a0cfc4c44e57801a232c19c88c69c371ccc811421f81c2087a6f1c80d2c4127fe40685a292cb0f0c4b249f78b06373a48cc5231ab1235e1df965891033d7cabc90b6843f3f549bc400d843e003443d8897003e220410f887511ae15ac4fb880f0ef2508444683a1039a24260928db291cf1fbcb1e48d7912e007c006821f0b06386c48f85690b42203c89493f11211087e24e8897003e24642b58881001a27dc407877911ce15ac1d081cd024a35fc2898d7d043e356446b49f7912e438c00f48e786fe239c4fb8779101e58f24fbcd7d13fd246644b801f001a220445d8919092e240c29085cb0b7a160cb2a85a3123e20441d5874b0c5619a42bc92ab0e3223d435e89c1867e1bf24b2c349265d006e2c98510801b15ec6f183f507f6003447084d0801b07044b2857b22a6378c00d8d6922f6397c4e0842113ee00342de8217021e172c3368459002a0fdc8128ec3205e3f0c8098fe7049218048f249c1912e007c4e0857f1102164c2d0880f2252395c29d84f49cbf127400dc57b0752006c71f4e41878233ea6f1c57b0752006c71f81c112ca15ec8a983a90b9616f466386690e32125c44b8cc7003e1294a238cd90b26132427a89d31262275c2b38d998db65902120d33b046a093c8424233848208cc1228249046241ea119ce41046641da661c5bd0b9e0fd46cc4881a8a62202457cf251f7a0a448094881a866330c43d8cc31c36378c6618897003e50cc44083c506a213da444c3bf23e522064578881077a2222457d36b111259644574cc39986547272ec0f70565330e6618e5b87564ba2661c49d1985395e4e993f113c9395616a834923f93946291801e9c9b148c2cf4d4b93a619644f04d0b8cb2377a661c8970e55259637f889712ca172c2de8d4a92cb125466184f50dfe27944b285cb0b7a19b472689d30cbe342a6a5c66713ee1bfc3958e8c9987225c66189651ca239342a6917b1986125437f801f1a96226a728c37907021ab41f34e4d801a006c08580d89987172c37f85bd0cda27dc66149658aaa0054734489792ca225a722d16b27e10ed6722801e802b00541da8499003d391629b88969c8341cc11b908c9c7b0eec71ac345280d1a7e0798d00890b0e9c6f843b58ce238f400a86a50d461a7c71a91ad076a160c2d0880d22421c6c8168ce107ce1b9c1d484849c7b0054352869f1c6a19c471e8583235a16841e0880d125a44844019475137538f633880150d4a1a7c9b48e3593824fcc48a4ded87ea0fec0a08dec9c67160c38d4d599ab25082510cefb14423c126b5c0e1275d358eacb94289a270ee4b1a4a21884a3c424fbc9f7144219644ff49959aaa1324a23489b9206226c4f24935878246aa242cd631ad5087e2e585bd0cd24aac4ca421589921c6200ac935090a005410a84930b56344c37f821f22a5344e2d585af1a26087c8a985c50b7a18f46a5c3f707ea352c6d442158b8a172c34281eb003e005424289350a2619c42d18e351af238ca00ac015001a0854a558086842b17142e586850ce224d424281eb0936085400f85131c66168a71cc72b273938de1d0828f039d34d61d08d349c6720344079121225250a4ad549358ce2172c2e286851c6638dc0f58897003e160c71c886d0f121fbc69e8897003e160c1fb83f507f624d41e081df02a656944f58cfb1c1e235a71cc897003e0fec2c1871b28521b5490c8803127138de0f58897003e13d44988583285221b43f78d3d13a538ce2e585c50d0a07ac44b801f0ce2245471984971c6b172c2e2868503d619c448a91ad07822202719c897003e13d449883c1235938be2bd8e5a9c5b0ea41f04e29873215022cec56b0b39389eb079127292138762b583972cad356e1fa8d5b2019386e1bf88b49c2b3554708d4471c0b13248114dfb86721b1436a962e9abb0b1ca6044d9829a136266dc47707ad285e0678f2e932b26546be88f4936b159c4da49dfa752203a4e0c5690ace27fa2cec59d230250824d0c12b033524562b585671211236e291851511b523862de85cf1ad21b4a454c3cb02d24cba10ac6ff0af2454a00fc8a911c2007c48a821513822684a0c401f91c2245466d821513820e5c006801f00360054a5a856f127b07343bc87c512d5238649e9447127a238450b8d55099213d425089de998f0f0c6704a17927a35e447087251382)) (q (ReplayFast.packedGroup 6 0xf3c998492da24a1692493c77922524f1c8a88708923f0eec66a40998d8a0ce4b174091813202440104915847648ca006c0b5007e0032487d12f06e247b2484c6d125964aaa336c5750b220ec41ee937302f641040f480b50019153e2a7864b0d9219b2481cd6523ae4db2012c04f004a01f23d8c1190f621dbc0af48fd8b1a4ab21c6c5e90719042e08591f8801b003489848f5801a4682470c00d2bb1236e00695a28273003409c48cb801a531a07dc00d01f5231e00692488d03003434048bf801a48e207cc00d01f122ee0068e42916b00348c448a1801a348a3b3c00d0ecd153e006854e8cfb003433e4175801a05d241ac00d2319205600694768d9f00343674627801a463a30fc00d23b1187600691b88ba700342e94021801a0082301c051031601f22fcc10d248d175e022848c8b6b53349ac455f8abe3af42118eba8abf10c421590008ab715a42c18cd50b3e0d7caed44118ad25842110c00d0c3d01d66dd8075082208822aad1e3065515368cf80de8443088403a8da50de6364a200c4010cbe195c633440198d2196463a42219b5236ec03a9670834f00042a68dc11a1e0a44709410780ce099c93e4075914201d46dd80010dfe363c0d38401044201e413a81070aaa1a94395849b14d51556200838b07020ac42af41078aaa041c3558001102a361a2aac4351b4908861108dbb00ea363c0d384810aaa0e2c1c082b108020004669827519da1a341518bfb0d561c022aacdbb06f222d49748dbb0dfe0d3c056849b0aaa1caa110cdbb0442363c1bc8d3b020e16bc35591f725d20d3c3808555893a02b2110cd8f034e08846cf8d8b1b1e069c2008df884431004000822119a6333c67a8ce30bba20d4693934a844310040008db71b1608842ee85db0bae371c94c8dd08443367c41a8d270c3a36c20d3cd8f0c4e332c6dd8d8f0b6a1554313831d0442069a2aac31d0aaa156c419831b069e142c2d791f6834f36ec18e85f909ba36dc6cf88bb09ca16bc6b681a70a7517e66c78dbb0c4e22fc18e88bb0002041c6c38db71b3e1a1c3018807246a53222dacd8f0c4e22fc18e85550ab617e466582211b6e0c6c36d85111815088621a842d0b6a396473584c5044122fe000824904aa333a45dcdb70dce3692313c26300ce529c31348b58dfe51648fb48a180ea36a244bc263005d22362b894068abf362c2af8db08c4f189c1458d02902b0a346d647018002333c1468ce88a9b0004380854d1ba11c06146828b1a41189e0008d8680eb36ec03a8265113515361478d0680eb36ec2a6855b00ea1864356862724264ce426840759b76189c6dd870307160e0403a86a10c2a25f203acdbb111a367c44d86ff0aaa1c0c449826f045e156c2838701112e1ab439683552a1222846fb88151b1632544328074914315342ad85ed23be102a44bc8971c2d226e3568644912f00046ea828d1d11224e2f486a70cc922362aa855b111a0c7c3138508911b1c0430b86de90f7043c9a74875807201940cf80a68b9f16dc36f45a9866e389a27ac4ab0a521342269c1db09a613541fdc04327a10fde20d9296852f080414b43f5801a034c8db43179f3a3ae40c28f76842b0854573833915c9085619f834517f90026004921e82d706ec18b81b2803f19645cc401b9d6e006c760823b1fa1006e12a823d1d69005619a82c707b5003644b801f02d6005410a83f707ea160c00685a90036144c27a893112121ddc6e483fb2bce330c09291148037006c2e743fb8b52003444b801f042a0fd46e4852d028e13d46bf889a80371b542d4821507ee0fec0b8801a8dd30e4cb1245bd869a4c522d4c00d112e007c0b58015042a16a449889390a3e3784b19892713e2250a2d4c5bd0b52173c44b8515003d173e44b801f002a160c9f295a110d916a644b801f002a00341dd89d70a3e16a466a45bd8db6228436d85bd093a281a2dec00d0db6275c44b801f0a3e00542c185a90b3e20643e68d128b53225c00f856713d51366199951e801b125400643b58a2a3352006c00d112e007c10a83f507f6383c48a400d912e007c00a85830b42203489095ff0daa13642d48015112e007c2c185a1101a4484aff88190f9a449410a83f507f60ed42d2800d09c6383c48786eb1cbd003644b84d9001a386a26cc53904290ed60b586db12710dfe272900e82d708541da80150b7a0dfc1cb816b042a168c406881922421f3426c89e12bfe55541e5816906661b5499789a88b7b05ac2de81c3002a0854b19891f0dfe15e48a98595121e37844f888f482d7173c2de821507ee0fec28a95e702d6243a2e7c51309ea070c00a81c9072e0dfc28a85cf0dfe15e43748d7f22a61b4409285951336280c88a45cf842a0fdc1fd8a0f02d6226a26cc1c30dfe15e4a7c401589b2125c26c80150936007a00ac00d042a26b427a852d13761b6c2de88fd0ad6144c26c8cd50782005449645c581e651ca2decd69042a16f42e781d71b0237b226cc00d112508562e28875042a136429188ba89b308542898e2f042a144c26c814d1c01136610a85990b7a173c46d86d31cae35e42bf85951ca2136410a851307ee231c45f8393292224243e144d991960856006821510ea23f443d88e1001a085443a88fd10f627342b485a3101e44a48ba898907ea0fec2bd84d890f7003410a858310f626d42cf487b90ea) (q (ReplayFast.packedGroup 6 0x343c0a985890772246c1cc8d2311e60ce45724d238b12137448d83991a1e054c0fe81f7028e0c241b883b903be44943e183d92c6a0af448b899d11dd338e6718d231e39363eace87c29b1751941eb49e18a4627826c3d48f27d650a26c0cf0d1f6606147c94977857a25da482c56b0ace2412661c15309d12fde2c28523143f15a42cf49f3a78e2706092912c934707e40fd83cd059d264648288d3284226424cec1f903f64f3a4bfc57d1bf9213e1eb884f0df5256644782cb1155251e1d1965e910322044b482cb12fd220615e82bf1389024e1e180928fb315a4b0c476784020aec82a42338ce2220415282a31eb5069e362892281ab1b144c840938016006404986ff06f2446c06a83e100ea08cc3b387d9034e037406c943311c6336449f94a12436282a3ecc0930dfe572a3b3c093223616fc2e886ff0da60de43b386c507c207dcae587d9128e37423ecc6c50fb2251e32f89908fb31bfc0fc8e131be608c41a789e68ecf1bfc0fb8dd91c320a34ae58e8a846716fc2e886ff0da607dc4ce8d5b1bb208041a7895881ab024c1bc83e7223616fc04986ff0b9a1ca403a866711fe16fc2e886ff0da63a2c24f888a8127024c690800b0032004c0fd81fd07560e3c06e8086812716fc2e880930fb208cc4d183a707522704369800b03ee006406a87670016004c68189470cbe27cc053849b13da264448c890493e7114c22d84d693831f6411989a307520e9c3b380930b8e16fc0fc85d103ee06bc1ad86d31382279c26b9257238527062df85d10da6002c0fb801901ab360408780d49347024c0fd81fd17ed1d9e005801d03520542119c7d907c20ea41d3809303f207ec2e881f70ece08cc05795091346411435082b1138226944c1820105760cf482549c19382259c15d8cc2938307dc0fc8233045e171c2df8643001600644e0809f01aa1b146c049c1840207dc19e8d8f1af2416a4d1c1f703f208cc117898b8b8e16fc31f494783ee26946c3891a91ff287c32f865713e51d9e3ec80930b7e17440fb8391074e0ea40578d8b11fe23b44a385710da6279c8ad87671b0123fe32b85d12ab6542447f85c70b7e002c0fb8019134618f46c080a101a923fe2e8955b2a1218a40fc800b03f607dc00c863b208a1a84158898b11e6244447f8d790a3e15a46c0961901aa216c04e874b138222da4c5c1f70ae2364c4ce898b0a3e160c671859f23021d426c9c00b03ee00646c78d3f01aa222c6c04d8f801600740a88d8f1ab6237419f812b1f1d363e0fb8d870b0607e40fe8d03118645041df88552242515438f4d8b934a246c4b18a1f208a28642c18d2b116202744714a1f943e19644fd4d819b020a4414790529b033cd41468f3a8fb3024c3ec8d809b0f04ac69b4d8183ee35fe6998fee9a6f3dd41468f708fb3024c0fd81fd0fb22fde1c781f7112736141468d8c8fb30f7c3ec81f703f234da3ecc3df2b86258c32f89508ecf030c42f874f039d0b3e07982ae812701c4049916082134164847828b1e79024e1d38093045e171c2df81f903f607dc8e1863f02120b3c7e18fb70d360aec1588966859f07dc0fc91c3001607ec00e82cf04620a2c15d8fd31e3e259c34d8766859f07dc0fc91c30b9a3f9c4498fee821307dc0fc91c3045e171c2df81fb0ba21b4c31f81090d8a08047e18fb70d360aec1588982821307e40fb8fd71fd608c47e2409387520e9c2df85d103ee024c08488ed128e258c36986c50fb104261d483a70b7e002c00e85d102120f7c8f482cf0da6361a084c5cd03f2002c0fd85d103ee0064aad80af1afe542444980d502123f9c7fc8fc31fa640c41578f5305da0a844b342cf87520e9c005801d07be47a416789a512c207dcae58cec8fb33fac3ec8fc4859f16fc2e886d303ee40f2049c3a9074e16fc0fc800b003a17440fb8d8104e209d404983df23d21b4c6c38bf7059d361e0fb903d11e50b3e1e7896111c60b3c4d24bf78b9a16fc0fb8bf719d90b3e2e685bf03f207dc907812b1eea3dcc7be80530cce1a6c34382cf1efd36061d483a711da251c4b185711b021e0443086c50e1936066be8950812707e40fb80929aff1734057889303ee33b47954d798d8a246a6b6c6571431268e4d186c5143d356e4ce86c51431222e45886c51115157e1e383ab22c106060fc8013003a07f4a528180896f157c25b4d4b840241ba69fc09d2b8510ee2df800b0876102a69dc39d2ab9348e1468f209a43070437f83b122c1343e2e381f90ba21b7c1964d07843e3d62681c8c50d8a238a669c7c52919332e0e08cd29987330c66549e7928e1b144b149b191a6279c68889b099eb37844794ced99c63f0c1458fe699c70a441478fb699a70f0c1d49160999707e40fb8fb91f9a08c47ee4cc383f207dcade8fca85730f2415c4c958da24c4263ac225234d2ff65fe90bf0dc6430a5fec6e50dd643e207cc2b529ae03e25fdc00f000a035a573c3c72c712b969a981de941f0edc15e9156940f03d49514a03879a03cc0f249f18cbe266a4f5c3932269215e15e885693af145c0ac83c1053927364068e4c9377145c2cf49a9875215dc9b989a907b926d62cb806ba25e01ac45049ad87760d143bfd3cd0efe397a4d4d653001a35824cdc39927a5263620a95a493130eec248497d8ca24d1249ec3971279250e89687c5127304943bc93c69263) (ReplayFast.packedGroup 6 0x3cb494f903288970a84146903308961db4815444b80a608c4219844b227218ca3b6c3130eda405a191c313202e120c7ab823126823cb419185dd890240da191c60d26310c4e19185dd06263b1c213900b268235aa189c5dd08420c8c30980610462333c8058035084640846bc83131ffa35343cb919b051a4cdc819903b0d52207c99c4d4da466362481b84871ead333e6a683228fa3121c81b45dd881a333a191c28b205607fc10c8f2d0bba108421684291d8e40846bc803729e20c8a2eec0610462177476392c10c6700a43a980808bbb1774309823125821f4441286330d1e40cc94c92ed201536466b28f569af7133c81d4d79821e35ae1458f2c8fab1e4c3ea92ec999f333c80b4cdb8a1a17d46054ccf84624902665c31b1f5533163778ffc992b1bcc7fe48498ad21b14424917498eb0ec4afa430186024c5a50cc43124f5282e08a818702bd27ee01d931e93e70e5c2a049e7ab6a1f2a4b3c3970f861f1489287790b4a06240e644ed8b0e13b24a6c3bf12cd245615e894c9127224c03849098a5a325247ec579121116a61c985a8916b160c9f34405806610120b0c2bf02c120f602989148d371a6c41e40a580720292336c52911f913d6690866c88bf15cc27a410788be041a40dc26310350df61be88b49383000466742e987360ba2144c291051126c61e49592933b0d94a92499783864c9a4b3c2bf280125361db8d7a92730864978470787361c1a0b0c3a302c1202e125880a916b0e2c45a490b895614ac4c648f3aa3e1f0a461d3b111572034442d1212c4521f666d859e90ef148c20848719a9a135a416c3591059210e47994908d0b07e40fd83c905620abc3388d6a8abf0f24acc43d3a91e0a94a1441fd843e242a03ec07d012607f424d873285730174919921d204d01f62af81fd057201f47f788710a120f240fc8fdb0b9a171c005801d0d0a40e41a583d3054605444b388c302563e0a03ec55f03fa060c2e385bf03f207dc7ed8fc91fde21c404e82751d9218f4029802900fa1084421875320724b04240901890e3171c2df895f0c7e40b431584971299157e0fb81f9045e262c8e145098b8e16fcaad95c3014218f215cc5cd0b7e38320fec87110ee07f444783970abe22ac1dd850907b21f0c892912112720f2c43e948f2856038415c88848a1322ac0fe888f077621c443b83970abe0f643e191211272142471188848a1307e40fd95490a1124e62e685c70ce21a14a14850983d621f20fec8711156142443e81fd114a4dac1e083c3127219c48d64939875607e40fd89390ce60ac444241fd8e4e0eac37f81fb03fa36e4a1248718dfe332c44788ab128621f469083b1132e075c4384997868a0f244428955858a44dca1549438796348248bc5830f05242e7a68f5505463d3a477c397245114be2978de491d30d0c69848c5868a0ce4462484f8c56213a15cc1f903f60ae22afc09312b114260e186ff0abd10eea2385751aaa13242d843d391de19cc48b4309872e15bc0e642fda29650a20d0ca1903030604294850905fa06844a183cf03ee0c241b883bb121623a448d41a18342238c1a283bb0a1234b44fd42fd834206042df800b003a17441e9818105fa1b542b984ab11fa10ec8dd84f485fb14240c082fd07760ccc1cb83d71b161f1435e899685fb0bf40c0850907760ccc2c6839707ae1f0c255850b02fa26723bfc6bd13810bf619981810b1a142418f894312aa0bf425593c50efe07ec72f87c31a8224fc6c88e0692ab0ccc0c08509225a04941dd8e5f127a1f0c29e93ac928706840c085bf001600742e883d38da6054489641a183020f4c1a685bf0ba21b4c298858d0ae613d489681a108764f121e9c5bf0ba2255436981810a12250c1e989c101fd0f4e284818112aa0f4c16389e71a7e222a4a1c5bf0ba21b4c4d2833907760e5c4d883d687a70eec2df85d10da60e5c4a189a506720f4c4d8c7c50ef244b4092961f0ade27ea4cecd41127d250e1dd85bf0ba21b4c1cb894307b1265e3bc89f292ab06040fc882d06e25782474c4a311d1242e2b8839707b2242ca35493983f607f46d78db1071d248e1a58c74923707e40fd888127c62562485c6bd0f8a24e418748e9933a5742184c1fd03ee0c2c66283088eff0eec1cb81fd03ee15c46c58e491279060628483bb0ba2171c36f81f903fa1dfc1998339065a0ca40a9818106e20f2c4168923132e4f3489194ec905b07f40fb922c8eff0eec416877f141520b61dd8397079e07dc2b8882d1b1624f435e86c5024a265c187834d0696255469882c7136120b61dd877e8a13246c1cc882d116e0d141dd850912164a4c9e64509877635e448d882d116e0d141cc858d0a5215cc25583d70f86350447481c302fa3404284848b1b23105403a4d79923620b445b804d122133d636a921891e71f0c89291211b0d20b648d85bf0ba220b4485817119ea23a41dc8d9f0da623cc19c8d791b2624446d2835311da36a41638d909b5314c42c68565278a10ec27a4da5923633d4474882d121605c46cf88f31b2624446bc83390b7e174436983cf218e1cb425188769b3f07e40fe81f7069a4eac1b8922c9b2715a4687c399067238248ba4cf5905a51d4485482d923607e40fe8cf511d220b49db816907960d34488833111e615a428a8dfa99eb343c1a68cf49a4745fcb104d0f89ba)))) (q (q (ReplayFast.packedGroup 6 0x2060248fd90496014c763842104de06bc0248fd90bde00ec22486430156405c30a80631fda40dc7ab8821296e40ca029c0491fb2009c80580811ffa014c2138431202e40847f680d91f8e17bca65405380923f640c580811ffa009c80580491fb2020c1288f8104ba3f1c135810700a616d42f0819684bb014c2f382350b6909460408ffd00923f6499f824a832f4b54819410780923f64083818b84763fb2083d037010602047fe80491fb2014c0528fc7267e3e04946875322720942041c0491fb2092c0838fab01023ff40248fd900a6009c805802b267e09ac7c081851fda08ec04187550ea6460c89c9043107a40ec81b950525aa3cb417f9032820f02047fe80491fb2041c0528fc70bde09ac7f6883d206e1a8c8e44107a04220bc80b804924da3f62040c0491fb2014c013900b005608fc0cb80810f361d5c3ef8dd7010640840c58fab105e041a0cbc027201600ac0248fd9084e10c480b9021105e120c7d58fed1bb63d5a040c0491fb2009c805802b04ba3d5c0408fab1bb63fb2040c0491fb2014c11f8027201600ac12e8197202e02043a9875b1eae02947e3882f00e640841308f810b6a16cc4048fec84c307dc0248fd9008a047401080b11fda0a84073425d832e405c0248fd9091e40dc128c83d1fd9065e0248fd9047e4912083d1e1202d02961808049804e402c30d8049045e099c13082651d8e3f1c7fe802b014a10842138431202e408441784831f563d5c0c5936d0eaa466c99b8313267240ea052c027201601241308fc704ce3b1c0158fed045e029480b828d206649d46e69036814b009c805804904c23f1c0528027201601241338ec7005608bc9a3876c8093065c0838ec7004e402c0248f8100663fb412e8f57009e09443eb875926da01fc123842708623f1c80b9499204109467f6825d032e041c76380491f02186c013900b064640cc1c6840d084211647fe81bb101609445138fc713020442191c1071d8e09747ab804f032e01247c0861b004e402c2f0935920421164912903b080a3774235832284bb065c0838ec7004e402c0248f810066120c80b842700aa01fc3aa9183208640ec12e9033051a0a3c191cfc71e5a0104246425d8bd64a520cbc1071d8e01247c08191030a332c7fe4107820e3cb430d8fed08ba0e341479032820f019c22e94a6814b4c1c3aa40498092186c013900b020e3b1c0528459088a408480b85f500aa0c6c7fe85d7032e3f1c50c903b0bd60c4c31f410780921374083845d2566408426d85f48093012499f8fc704ba3b1c22e881a84bb009c805803506363eac02883230fae1d641899323204210c40c6825d01050c4e354831286470c8c356903e8647009c805932306451036013900b0d5252dc191ccff204235cc81d4313a0660a347f640498092029630d85d71fda3f1c1c6831280930124222901680933ff40248ec7032e1084052419784a23fb2052cec700aa009c805802b24e60202024c1f900ce00e4a4d829f0092136c08e80a50842113401080eb202e02c47ab805b032d0126033949b262a117402441978fba103a024c03900ce4c247e381072042009c80580ab0092405ca8992b280931034211850d1816080462d4027832e3b1c024902b004e499c7ec40279fda009c024902b032e3b1c22b832309b63eac06c8fc7267e24e47fe4323809240ac0cb8ec704db09b4125cfed01b23f1a0cbc027009240ac26381971f8e4cfc8108ffd099e1bc481d4197804e011c024902b032e10fc80b419784ba009c263902108560154206802904963eac2fa818d032d092e6678fd9004e131c810831b1ffa092c6bd4301999e3f6212ec2471fd9092e2f280291ba60bb4125935c846311a425e4049804e133c81d804902171bb48104049898e009e7f6802702163f1c02484531eae1144815823108aa131481d85f904d23312017c22f04a600ba089d02102263252118c4512056009c810810b1f8e08c4089c3e9022508c66cf902a82271bb481d402788a63d5c228902b1f0236d46db8ec7004e09741809017022610d481084bf0645044e7638fd900a640ac12a80810ea644e4089823086033b1c12e8fd908a240ac7c08027085a388212ec45120563e04013825d20660c0441590168603114c3b6425d88a240ac0858fc7009252fc81086ed0de640ec7fe825d0601042e2298f5705163cb4021810a88a7240c2a784531d8d153e48184210bf63f1c06c8fd908a240ac1248f8100624d1c6b287550eae40cc8cd88290be6022c81d854f206e180434688069acb17ec1468fc6920717ec7e3828b1e5a4a7c18945fb9f0217ec481802d004e3cb4763845324c9240e4818ec708a64672481c5fb009211448158f81120606440c28ffd1f560c6c7ec8d650f361d5cb2484210815240e12a89031fb246746bc901726ae10f412e8d9f992a40826bcd19d084209549b68753238a013c9474d6b9ad63f1a228cfed26821144796919d1a9b0a2c7e3402f805e3ff2667c0d91fd925be08a93008897067c7c04323896a122a189c28d206508c6247903681b303647ab83130906405a06cc3231d8e0a2c79680370626405c1188481021e40dc30680d9016225ba191c32320160c4c80b844b0edb120c7ab4633902e1772191c0530626405c1188323205618cc9198d65206e123c7ab4633a27218cc145828d0842) (ReplayFast.packedGroup 6 0x19c0cb8227046a004c39781f71fde3f24145828d12c20684471856b1c69019e0cb8227046a23e400989bd0ad623240fc85230b063354695859f0db6261c40689b7069651d403389288027004c4478087094627144e488f90b9a16fc0fb86670cae33b44b04087894607dc44986ff00fa08248b040138016006406e81810472004c04386ff03ee01f48b0891b1fde3c843888cec84731c8c1164235832e171c2df81f903ee0d4c1398d3f2b1a07dca808ce3045a08d43538f2a846b07dc3558cec845b002c0fb80191fde3f2414580dd1e5d089e04981aa8413024c44788f9001600740fb850906a60d2c4648987076605440958d371f061c447be41ab87760f041df8929290225a20cbc883012625240d589a3128a0edc0cb94c10f8a44a4104896327e22542104c1ab0412250c4764209812625240d589a3128a283c4a841ab8356248410489210b16220c1ca83b903f20f643e191252242361c39089450ce612744af4209857a1a144a241ab812625220cbc949057a220c4d189448317411c0c59083046a3c3a0c5c24f046e3b72097c20105f1044e13e82aa821b37d442a91212855042e4c889ec820f35b4509410387464fc432f93b481bf090499d9049048641b2033d121224a162c03381de81b34e84b1140d782a652a2058c3ad105902ae6b4888a810715a44cd4081a24a4484a768067a7aa347202dc4ab0a52142a02ad357299d012625e84091ff500ee7f78ec904763f6a01bc227020500ce36d93cd0a3a5602017c05701661cfa013cfed006601248158027201600bc2198ec7084a405c034842f204210840cb4033809240ac013900b005e10cc7638425202e120481b842100b601a4217902100663ff401b8fc71fda1a3401d879924fe1bbc81f903b041240cc324828f1e5a529c12f92531fb100ee024902b004e402c01784331d8e109480b80371f8e3fb401d848100d210bc810842100aa13e47d582b91fb2097c99080ab0b7a4be202ac0492056009c805802f084a405c21088331fb2120c6c8403780663ff40178027201601248158425202e10bc81084331d8e0fb40f7803500aa06940d58fab1f02045406f82eb0f1a1e443b4812f0392120c7f68f570516015c7968737006e043c05880d680ab00bc2108027201601248158425202e10cc763806910f63cb41458fec806701248158027201600bc2198ec7084a405c034842f204210840d7887b1fda3cb49c68d4c805f3fb4013900b00663b1c0158067009240ac0178825105247143ab93471eae121c2419037202e18046e5402f809240ac02a9021005e110c80b8605004e402c0198ec70056019c8e8405580ce0124815802720164a1481b8049004e00cc017851309021182019c02f009240ac7f680331fb203647e3845b022500ce0178049205600cc3028447202d00ce7f6802f009240ac01986870d1a1a3c81b9033207e192c22d90210dda4aa481d4033804e402c0338049205635bc024902b004e402c01980351f023f1c12f9355207601546624067809240ac7f682550492094c7638fc71ffa01561f4903b009240ac017845b021500be0178ec7004e402c024902b0fc2015202dc049205618042ee40559fda209c3ed8755004e402c0178ec7005601248158255250a4d1c81b8f57091e405c28d80550c0a40842098e8f09ba060c29d85af207d00be013900b009240ac2ed83ed01063f64033810d202e18140178fed020e02044a5927d1f0200cc0c587db104e4a1481b94a70c42216481f8f2d045a3d5c2d7805b0166104c26e853b28be06bc0d2840316a24c543eb874717fd062e013900b020e020c7ec8067010249f47c080330092208c8154081820e020c7ec80492056097c7e382631ffa1bbc81d808109923e02083c0492056020c7ec9021020e098c64a41079fda4084083802f009240ac0868cdb26163252017c049205600bc7e382491fd900be0418fd900ce0124815802700763fb4129802f1ffa0fa440d84d6821b020c7ec8067009240ac7f6810d0316065e124802f00763f1a0c5c0831fb220cc08684f903164c840cb8fc7007627ec2de820e832f04340418fd900ce062c93e8f81264220cc27c8fed05163cb401b88971ffa4c5499a418b9fda020c7ec825f1f8e0a2c79682631ffa043403380492056009c8058481021e40dc93892850a9a3e02086d021021a020c7ec82631ffa0124379902a821b3fb408380831fb220cc03395130155041e01b803b1ad5029616d84b2810701248158083047a3fb2041cfed0106405c052904f1ead0296024902b004e402c2ed8fed0106405c69387d081073fb405280831ead0296013900b009240ac2ed80590c65020e0348ccf1f8e3fb401d80492056009c80585db091e40dc40b928500ba209c7d59183021a214c22580a681030124815802720161f5406f4053a60e1f6a024c0491fb2092c0528615206e014c76380832626405c01d808108ba17e43228f571fda1aa492e860b206502960298ec701064c4c80b808100923f64013900b014a4cfc1f481071f0102960528ffc820f178c81d40a580a63b1c0419313202e17bc04080491fb218fc81f86a1206e3fb411c88648103020c0298ec7004e402c21080812042108c80b8619014a3f1c2f795bf093a1902041c0531d8e01241368fd8810302040528fc70092014c763931b0659)) (q (ReplayFast.packedGroup 6 0x227c1c6c529071a0f4e155849b11210e3624d838d0b1a254c1e9850928660e321e9c72908950e3624d83d327261ca42c685b5115a21e41c688b28a371fc43c08d7c87a74e4c39489f50ba21ca4393849313a227f448383d30c56146c24989d10a4a16fc2a7858b0782111443381531a3a174e36a805a8a370fb41f7851a8ba34dd424989d107da174c31585250ba1174ea1988d48ba3400c9a0901a8b9b1f0442645c787da0fc42b6938b27e116fe4998d4311a916d62ba87270b6116ce43c88fb19b223aa1e9c2ab07a61c9c47d856f13650f4e1e9891d0ade27f2229c3f307de114a1fdd2151b920feca2f454fa2521de49e3877f2281016e2c6805a8a9b138c68e44b380ea158a155c2ab096513be205845e8557126424d82ab1159136e28c845688ab146429288d88897126c45644378b161ef2206c85527e10c4e0df83f307e215b4a26843e8557124c22a840d0a2614a427783ed07de0c4c4ea83450c5610dc3f187e7224a44843e6948f29da50a468e942b055603840a986710daa25d4a9b8956881b126c22a844b037e162c20684db222e1426343849307da0fbc44a85090c56149428dd003203649448074509893621ca277c5130a6e14a422c88d8881b0fcc1f8840c89b7126c45944bf807a01a405343eb8ca21af463a43138b120c4c1f5960e88ab136c25f849308aa24040f588f1058a19cc3158697107244849a194751219115622a84db02670f2c27a40fb826603ea22ac45509b61424277853d03d6261432c89708a13115426d84bf123a15dc2c887f10f5219641ca8509121e03d4459450981864fdc0f5898489df0fb41f8865908d911561f683f108a9136e1f683f109b611544a044db897e23ac1d88493125e15dc1f691ed0186196416584710d321f9442044bf897e126c43f44bf872e124c24d8895077618ac0f58887058a19cc72783d8871b0fb41f8838c889712cc225849b10f1112e2c5856f072e0ee40df83f307e21ed43de886d0f961fa41ec844b285112ce24d8898891f144c22c4455873215b422a448d880e51ea22cc3bb08af0fcc1f786db279a161c3fd44558caa4e2c6fa445384c61fdc2744451a7e2197c42e87ed08e911361f983ef0db613ba225c3ed07e21a2c2364449868a397a222c1bf07e60fc42a2878b03bd110e0a6912c88430fbc28e825f084110fe1cc9490884306fc1f983f10b1214743d987f70625104e2b686551335103e89287890f8621b4a4886eb27c910362b6865527ad101604f81b2880706fc1f983f10f7a1ecc42a886726661b8c68e43f5813e06da1f4c41512190f4e2b8856d120d0ece32a9416871b19545fa432387324ccc372949084bf097c8be88692c450c4e1f983ef02b213a2180c59527890bfe1d391da85f31af4b0c42eb8a4657e215cd2ab0da2392a155c2cd07b509d613a90dd084e43b213ac433085a4342139d12522420f4a136c2c51c39098e1f883f30f6509861e4945084bf14fc29e86db09cd09761d28dbe84a30ec42be8d24818315d438c406183f24b34060405380c2108c029923e849716440c081e884831aa48b7423d87920d3ca28423b87863454a2b822507061b54ab182b084730eec1cc96330ad20f5c37586f1274257fa11ac16928e606c407480ed015508b66ce859e844f1f2c3f785830ad21682110c0f3056508262f8864d0061002e00589b4801b002c006409180160242035c00b00d507ee00589a883f3002c1fa41f7801608820d5c00b11e9069e00595428343002c47041978016236a09cc00b0271060600588ca81f7002c07d41758016231a087c00b0d01042e0058996820f002c45f40f98016228206ac00b0cf902c600581748157002c41a40938016205203ec00b0d9d019e005862680bb002c30e40318016174a010c00b0041006602e8610801700c400c800b045e1ab44c54031801607e40fb91c28033024c7f7800b058e0aec447896913461a144944013806225ba005c01919ba004c033801900fa024c00580878b324a9a00ec3bf2265002e049888f0126002c0fd801d2ba222c40d583cd0b0603e4338872110ce44a405587d880cf00640498087016222944d180668163006404980b11346128c44040b1812612644ac408780fa00640cb8013010e126403e80930e5a16fc2e6866711fe42d2043c0930b9a16fc0438667020e1cd485a4087812616fc2e8808701621cbc3698d5b2171021e0fc81f7010e18ec13a80a11149021e04394750a75021e46e89db0a4a3f8a03ec0191286004a033c9771379006600980930b9a16fc00c80670cce1cb40fb8d7f2069019e03e8d208033019c00981970762021c8bb857d0032043c71f4087876215f40fc81f704ea1aa4356871680cf004c6b480130126171c2df85d10da6042c0338087034e035401383bb07321b7c90a8d031a3a21bc3e68dfe821707e44e4893f134a0e4c19c95610b16210c3e194db13064494338821f291d021e04985bf0ba21b4c03380d50776021a06ac6c5130d021e1d196310f8a44a49f880d480cf17342df81f71fd63f14146895c8027024c1138197046a004c033808712220e5445b834507ae1f2c3f78523120a3432043c067032e089c11a8013010e1bfc0fb889302160ebc8b0807d045a060469688d313c227b20c0c1f903ee0cccb0e8272821723141cb83d71a5a1f143bc810a810f) (q (ReplayFast.packedGroup 6 0x203c89491750bad03d6189806f01ea074c49b819b13d1074e03780f519ba227a07ac25f0626160c08080f503ee00340e988bd0bc6249419f8933288e049417b436d8d7a35d20e9c19b0afa0ea444c92bb22ee05ec8fa80d103a600820fbc10101ea0f4c4a089fd0626066e2b3858881eb097c189858301ea272c47289fd0ace07da07ac25f0626040430580f5077604942be86ff03820db446a84ab0bc6264c19b84910f861f1c89087752bfe066c36a81530b2647ec2888469083a019a1b6c5830ace114c1b6887309d222f21b6c58303ef0d140fb40f5862604044d985670b1224ac2ca80f511210bde2b383ed07e60fc42cd880d101e1ef43db87eb06c60db423683eb05ed182ea23810084bf1844189810100de182c0a0858307e60fc4a2389cb1a864aec4a0856504bd18461e7810100de182c0a09447055614b49af460ba22e2832189c10100de0c4a302c3d3127513a62ca80f486270aac500831309d2182c46f8345067e18144df460b86260aaca1985e302e626fa274c2ab14360aac500831309d250cc46f833f0c0b446c4cf44e98556280418989bf09d224ec2ca86051ad2267a302c2ab066e44f446f44e989d21f0c42a858b037e0794131886706464f92274c58b037e0fcc1f881e50f790c4e15594751276162c30289bf09d2286c18989ee89d315ec1558605137e51d449d83c10b16070437f83b10bc6267c1c984e915ca5244a6d81530f8619c48929121291e4f948fd80e10daa119c1fb8733032d13a630583ed288e1324274460b98ea1aac6aa460585561814a1988de8c0b503415594751276162c0df83f307e205344cf86050f7a1dcc30584c71fea351c1a78fbf0402256a305c125033a0fb480182ab07da14ac4ee807b12b60d3c7f841d382fe0fb41f7859303a51816155857b03820fb41f781e514361bfc2c991fb08d2019c0bf81d3883a4f142639000835716541f683ef19ca0f1c0e980b503d206ac021900309f24002300c52d204517ee88b88de8bcf25fc2be92cb18e9178e0a688fd12fd00362ca8ce5078e45dca23800d03d1178629584d481eb15f407a81e7121e05ec06880b08baf35a44cc45b382fa05c445e458987e60fc40df858525c9154e9f882bd2b050f4e2ca806a82030aac48985d70556244c2c183f307e204041e9825f11d50f4e0ee85b282030aac489858308a623ac037890d03ee04041a288b88203165489e406f82020f4c475945300dd0f4e080855303ba0f4a2a9c1010556175c489410180de040488b88b303ca11d42c0845328a621fa23ac2ab114d05ce19c899e820301bc155911703ae517c1b9837101a60344080817303ca27f42b38a1a83cb0aac2b4856d13dd05ce06182ab07da0fcc1f88173143627bc49d81bf0b12197c3de87e908e905ce2c0845302e505d60b1816d03f105ce2a98940820304040b9817503c903eea23917701a205ec07d45538186034c068845902ea281a228c3ed07e2114222cc3ed07e211444994439a8e605ce07680e9004101be03782ab11be10e42b388d480c303b41e5857b03ca44bc0b9855303f2018422640ed81da51b2229c3f307e2097e0df92e480df114c0ac806f11d60f2c99e41f787e60fc42cf81f7101a0d8c3de406f88a6056412f806f08b2054c49583cb25e50da62b48d2322e907de1f983f110fa0da4972406f875247c40ac806f1266159c21c406f82a64ae40fb806f07da0fbc80084c7201d13a6267900288a7097c2f0845307de0fcc2c084e922fa20442cf85690bc6179c4a084e71395179e1f783f30b0213a48be88110b3e159c499858107de0fcc274917d1022167c2b384571365179635e85db8db6176a22bc3b108ad178e12f858107de0fcc274917d102225b42cf45e187de0fcc2c084e922fa20442cf85d78ace241a229c3ef07e6160427487fd0f1653b212fc2ab04be244a226c0672411097e2c382ab07de113449d81bf02b2097c229444d8556113450d85cd8762002e1e5800a89cf0ea422bc3c70015113615589ef114e15b41558d69133e0e7c2c3865f089a26fc1dd833708ab45649f8444d8af60fb41f983ef07e245ec95d83c70186034423a80670fd203b43fa8cc303c901ae1d483c700d510e6284836908ad0f4e47581bf0a110e3623c84b885570e3424983ed07a6178c15589d5286635a446c845513320cfc2268a0d0d8a0f0c21c895709b70d3c716443987da0fbc03d86310872173437e444da6ea1c9c6ab8995253e4362155c3d30bc6113415585d7092650cc6b485e10bca14641f983ef0db6136c27383c10fea22f44928845067e50ba2f2c92f294223322f0d37509260fb42f087271aae4a7c80645e193c617844a045e3889a0aac1c684931202243447585e18782136a226c2ab07a6175c1c6965303f6054c486844d22fa21a40f5934911e1176e19f86f88baf0e342c3858b121a07ec49b444b8b1e16d2155c2ab089626cc2ed85d7089606f41f785e10a32142412f89328bc3124c22589d08bbb18ac37a45db8bae161c0de965302a616fc226857122fa21a457388b3272e4d244c245d788960e344f445d1a6562592225c1bd0ade174424d844a8ba3174424983f307e2161c28485bf0f6614640a988672ca6588c49745d1871a0aac24989ab1372146428445bf87e60fc42c387f9089914261f983ef07e2161c36d88048897) (ReplayFast.packedGroup 6 0x44843908671224a523c07094ed02a61c7c3e487a10f8a1edc3d283b10afa1b5419c946722c629bc10c847584020964370942329ba34e2236ca8d15320f041c983d90f8a44a4ab68aaa88b30f041c9822707b1114e1848303151a0ea4a9a8a6f08a30804222d5951f6d105e4068d3c87df54d453743138e521ce2188d175225250cc1898a32861301bc1818a8d053e0f0444e8a49073a0c4454c83d90f861f14892877929da523c555856f0612434c093812d005d0c461888ab314920c0c1e98ab70e4e0eac546953514de0e06abe87be862329242c583ee8607162c1e0838103820eb420b8ab30aee512c5198445156e1bfc1e482d524960e3c13d827f06062a646828345072a1f0c3e2955729b62b9489087a501c219c40a9871f0daa458c1158229034201f409c8651062207fca7d43038e4e0c0a222c4191532523421ec7c5225210de9f88aaa883305349cc44178702105c55b8363083210862cc92de8833105c55b83ad07820fc454c94c1075a162c1e087c3224a4484a47872101c219c4a3382d51c62053415c43f18e4a0fc220bc3631532100e113948c87eb0f148b283eda58a0fb21f9c3a70e520fc61a492c887df0fac55543ed87820a7412f8cd487d7328c69e4381870229221f4cab707a733c4555438180de0a7c1e0889d06c62a641cb83d90f861f14892877929da523c1c08aab0612032c08a802e8703434c2b78aaa86c70d24a744313951a543c52487c5101e55845fb8a9915660ea41e183e707c21ca41a78ab51b8a29ba155c06f0d8a015ca87915b01fe217c08a812d0e9e057c3a892b50edd098e3c288671a3a53b412fc6d502a6259205cc53907e901be05c858300de15ac1f983f128fa203c2d041e5874e4efa0b9c3ab032d02e615589ef00de15bc15580b9137e05cc46f81d3819e38f20d5c4ab2aed05ce15581730b16161c49d8a0128e2229a0b9c2ab017226fc03783bb02e60ccc72f87c322424f949e686d52a2628020b9c2ab017226fc037817312b60d0c0d581d30f86397a0e9c2ab127602e44df8183077644849f293cd0daa28042d9954e83570aac05c89bf02e6256c1a1806f072e0eec5728e5f02a61f0c89093e5279a1b54a888a0082e70aac037817312f2229c04e81d3127606ac03782ab017226fc1cb83bb037a0fcc1f887bd0f6a15143e1886d0f160f64b05872083a70aac05c89bf02d20f2ca3781b9091e28020b9c2ab114e0aac0b985c5127505ce11282ab017226fc03783972516210c16a817281730aac03781ab00de06f41f883f30556074c46f81e51a8624ec2c587b510da11d405c88550a5a0d449278147133e456c50d83ab23ce4dc44bc87251b9e28520f2c47503ca0aac50081d311be01bc0de85090b7e144c28c815313ba027c1a881b883cb0aac037857114360eac0e992e911bd074e03782ab035601bc155847519b224ec1e0858b037a0fcc1f880b90f6a11143bb886d02a6370c2e8899e835715bc4f740b98556097c66c893a816318b41008258811b12c4730406f81720aac48981c100de144c058808d127606ac37f857d076235549f981d70d92237c28e85251402277425585950ac6082420b817d060106ae05c82ab1436244c03781ab14021b6c28e858711be075c13183ad137e267c9f286c510ce27bc8948d70835702e4155808d28ea24ea046c0b9055601bc2c5808d11be06ac50d826303a626fa0d5c0b9055602340d588de811b02c405c82ab00de144c28e8a01095602344df81e51436036c4cf95612aee1f0a0f2c0b9055602344df806f0b16074e0f28402811b0aac05c808d0626286a046c2ab0172244c1d4806f0a4a277428e8a0107de229c8bb91f503f21064046817f03a502c605c82ab01620e0450040b1855602e4058893b06c6286c48984210bf50e0615580b912260d8c50d83b10afa1bfc0e0806f0a2605ec8fa81d711be14944ee91fb0b26105423493c502fe0082058c2ab0172244c1b18a1b076201bc28981d711be14742928a01016227721b1c0b90556244c03787050e5e098c46f851d14021814189c2ab0172244c6b4899f03ca097c9e5426381720aaca19891284bf06fc1f983f1086d074e7d0818d1d7906ae88b8912817302e40d5806f0a26147c28a8901121a0fa425581712b4906ae05c806f0a4622e20cdc63f020317ac2f48c7481eb1074ad240b9817201bc2898583020203d429188e513fa159ca1989cb242a372425583f307e235a44d39205072a0ce490b8941037e5134a4840f5a22e01bc291851f0172040428988cd01ea22f4058c0b1288d03d6037851f0a46233425585830a2606fc1e088d50ace098c43380f4820304042918515222e2362080c515141902e603780b90a2a148c46c81d313d102e605c85830ad20fcc1f881d728be48541b8839101861af4a37870910aa1ef40df8458817b02240d940b980de148c08040b18b2a12ac09d814b017202f4058802108320c0205cc595095615ec0e081e7225e243c05883810171040646a865f0b8d03d667a871e80df01bc080831301ea066c2b4858307da0fcc1f783f10b12097c972859f06c6203c89487091b2a36846cd843d1ad246746c184c703563544178892485ef15ec25585e084bf15a42c183f307e24b941b184112c66197c4d9419b8ad2160c0cd41f793be167a0e9c56928be030c228419b8b3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d5628f8b8888a7160c22947478ad215ac5c04743884a406239fc5832c011cee2f7863c8e6f14ac255817d13191c2e29681aa8e13147c54a46f3807a474a377c57908ce11a402e80ab09a91b9602e87188d9f166425246c1876e54b2358c03d008e06ca2b0c5850ac11aa60bf817700411a9e2918a248d2f148c51845498d2e37222a3c5490a8d0bdea3d920505ed1a5e9e892148d1f12acad2468585aa0cc217dc00105f509d613a8a208d0320643e6952c82cb05bc0b2467d80d255920f3c07904e1018e05391c100c6079a0b2c1650041165e392940e823f4a044064017802e047c9a64557a892155c63a410b8b2e4cb4085465d8e1e135a329d163045622ea1e6c3cd09e919363bc87c52ac117ee2fd879a8c97119c02e420593ca2e2a101c203040a18220afc15f0c831dc4001463fa88e1ccc2918e051aa918ee2b58567171518ce1e494028c4f159c6564621873a073a2e4c5bb0b9118262fd8608824715a42d0917f27e101be0918020805f01bc017461d80de537a308c06f0d81000e03780028c1701bc39b460980de2002302c06f0fe517ee03787428bc301bc39d45d78a4a174631586fa8b8f40342dfc5af200516ce2b88dc28b2b597c6404589824a508a2a2c33f1091136e1cf965e88ef31b4a108b94886f15ac5cb4239847216821f8c06f07460f042b485a1235a2034407912122523474b0c870b0d6218242ef86531039092ea8f880c816b15dc9b983dd007e0f2c12580b520810fbe9f6871e87db0f0c26d43e9818625fa1e9c53d0a861b4495584d70ca24e0a103d1570cb2033c6be8367246e53d205dc3e9040e29742c18ab307e20fa42c18ab307a62adc1038a5d0266292437f83ef15320eec29e857f1a762a341d792ab03d60f2c70380bb225d0f4e1f683d314910fb61f4820714ba07ac53f83ef153214f415e948d0f8a44a48ba83ec87df0fa41038a5d086e2b9c1f74437840e297421b83f1040e297421b8ab703f62924a878476886f0fa41f7c58315650fa61038a5d07de2acc1f484370266292221ec3bb058a44646e74437840e29741f78ab307e20fa41f78ab3040e29745738a9907760d146968aaa87d3081c52e83ef15660fa452481fb15322adc0f58a7f057a10f48d243f1a76e28ca175c34505d50fbe1038a5d07e210dc54c8ab507762aac2b3965907dd12c61a2887c87e30fc425885451532081c52e85950b120af41f745958ace2aaa2c4c3f109621514afd8a988a8b081c52e84e98e4a4b62258c4b1156d089e1138cde896310dc54c820714ba13a4b194437840e29742cb806b07e310dc55a820714ba0fc45554437896210dc5248725153215149b5859f258a081ca298a5c8a8b0eec1cb820714ba203440c91210f9a4f941eb84492ac21b541998a3311522a32258c4370b321cbc55b936b1492081c52e84b10b3e13a6a2992c48963203c894915b08ef446c54643f19a7a0fc440644758d164da211cc4770471114e2d088190f9a558221bc4e914910fce1d382d5069257ba1f8d1211b9e0fbe0f58a7e87db35a454643138f86203442a83d70623287c37895b886070d241f8420780de0fbc1818a7f0b160f040df889d04fa0c4454c839529821f0c3e2912522421eec3d294ed291e1c7c390942b0232039407186090d6a19d455a831307da2adc2be83b1040e0fcc55987230e2e2aac3288915052a033410293e887e70fbc1818a7f04fa0c4454c8395078206fca6087c30f761f143d2912529da0464a4780e501c6162c89087210e3e182435a867507da2adc10383130afa1f243d082a707620ce43db847514de054c55585670cde144c962851f02820d4caa68aa2840f01bc44e82d30e821d0c3f98207052a197455543ed887a5302189ca49141e2aaa188c30314fe09f41f7858b078206fc1888ab5285619cc433886b251200743d6815301c20aa410c8a7f0786359c546956f05a20cc4266937886230c4455b8313060629fc24c8ab307da2a341cd8aab0ace1c949f9865104fa0fbc2c583f30f46203414a859f04024b14ab88a6e87e70c4455b83ab0e4a0c4c6aa830314fe126455983ed07862a341cd93f30cc2070437f827d078206fc3dd82d125020e3c1a783511aee4b6c53792c512fe0804264906887db2aac2b3857d228a0fb2189c311156e2aac39284b114910c461818a7f0b160e8c1888ab50cae50aca6a8867018644a4a0b86b914924dd4559431186262a341e98a4909320c42189c34907a6292424c8ab30ad2162c16a83c32502203418943f1874e0b5468d826287df0c0c53f8273057e0af415d8ab5153229bc1f7953d156d0fbe42a84368627167ca1992c486070c0c18983ef07e22a341cd94fd0b290fc62c4845307620fc42a2431386062adc18983ef956a0b2c16483ef15310c4e1f98a8d0746114c189859595320b1c5378339044a210a189ca8d06260c46559856906210156107938900a90fce1f98589956a0b2c1b18a9887e70fcc2a2ca99058e29bc1fac2d506964a2a1f9c3f3156615a41fa44539492114c54c8aab0a130f046968d7d0666547c3bb44e9955612c60038a16891f4494890846d844a361a229ca4908a62adca9a8a6f27661c941648ab488a722741b18a8d06120aae89294ed0556523a184c5710eee215471b941686070c0c1848453153211b455b858b07822a341c983d90f86) (ReplayFast.packedGroup 6 0x17a119cb011ab230b20bbc5e307c1017e043856700be12dc2d1880f22520f0c2318cd902e612148c3846702ee0ef4987856102a603842c983e304664c843e043e38b4620341e183e30bc70dcc940446380be118a233c5671091118ea94808680bf05cc02f441ba7e22bc21f4d3f1166d05de2b387fd02ee356461683b3185505ce39b8463097e0efc2c1808708ce1c941d585790e2e19840b987150ca2159c2d08cc9101a203c36a87790fd612741f4841a899311bc06b446388ce021c39285e70bc50fa637f87e308de118c3e9847309920fa22f1c08708ce1c941d585790e2a1b2438b86630cc200c42f1849d0b46203c3bc880d0ace54ac36a841b8b26106c06b923d02fa574a2f1c08708ce1c942f185e78afa355470292ba8bc7168c40787eb010e119c39283ab0ace127441480071a5215e43e8897d0e2d12a659d8d591761119e39b86ff0ace021c23385130af212ac25f83bf1992164c25486d50a0e070c245945a897f148c28f8af6896f3364254c5130b06168440681ab1086235c5ee852115c1119e39b84670d9d11be37f87e308d215e40e087030836107402e85e688cf159c2c1859f101e1fac2c98737010e0eac37f85790956119c0e092bb0fc6178c3818557027645dc23181f9018612fc20e846f08e6194463a84c90d9a01743b687bd1f7e403caea85ff22de3afc25b801b006a4742233c567010e336423388530952159c2c1859f101e1de441a44a98af2160c2cf880d0dfe09cc06b81ab1b1a13ca233ccd9075620f408dc56711ae160c2cf880d224a13740df89352c821564a76948f0836015c254846308ce046c97244a98fa201c43458d8c88cf15e42b3859f101e1fac231846725ca01743598719095219443b192a508e5214e57f85a3101a44848928b67177a3564a768d1d04be30aa39bc4950e6d1f9e19f89a08e6f10542b385830b42203406b8497010e0eac39b883d03821f9a06bd121224a164ca3494ed01ae34722acc5830b422034892859328d25904a7680d78ab2035a426cd7d149921264248ad3167624642428bb09093235c5708b49123212145e348438a462b4a41ec5670b0616844078779106a235c1f58b3a906b35f45a4482d9afa28fa414c0cf147d20961df8ad2891b15e424647bf830e274a026c04d1721155e02387be85730ebc15c44d38ad6259a182c55909a50bee18282fa897f01042ab4113857e044a17fc3c305fd09062f482408883110425f480b8792248a403c5932b4d201619c91488ff70e5c6c5454b87722b92269c54b09a50076070801c8b9715ac1cb85ca8fef27945a144b18ce6059a141c3b707722ef205fc0bf0505114e1ca84498a4612c2191ca9f0746197c43b41678a4646aa091c3af00fa1c52043c0870246059ca3a877f0646114c5db8805177d0c8e5808ad30b061cfc2d0880f103244a43e6832286830b341a041678892048c0b384538772202a224c4490246021c57c856708a6178c57947e98ad6159c5b0444989ba021c09181670772202c1dc858515f2230456185670b4256c4406880f103244943bc87cd03be44548698e5f022a015c505802d018e19020b3c123010e51d45db8ad30ace0eec2c185a110321f342488bb10892178c59d4123810e160c6178167024630d20b3c6ff010e51d45d983c10b0630bc2b385a1101a44940ef815319921b548d686710ac203841758b5f038215f494b83f7083a059c381805d08d2179e03385e685d7160c1f54087904a51d404387e90fee0bacadd47f785d6159c2b58b430a46178c3748bc285d70bac291827313fd1fa64148087904a160c04385670a46168c40691211b9e2a5c24e8c84810f160c2d0880d105a1fa413980868fd3160c2d0880f0ef21fdc24e8a971afa290c0e087e88fef166439988070ff607042be87f6905b51d446b8bd328ea20ae24e8a56904f02940fc4825904a0edca3a882b104e15ac2b38791158e178c58388232a59209e4129475104e20aa360c5850b4220643e686c0904f1614413482b95b6159c414c583104f168440c87cd2bd12096588856711ae2c5c24e8a2c904716143e187cb224a1fbc0ef85a302a6147c4858b1a8ed3045401740838caa020a001c769000520864028a7c903b0a949b4481bac4e0f6240bc12327e2197c2a19384902b2c440918b1890170e5440048098afa1ccc3fbd3f31aaa17c43fb48078ad6201c48b8d7c900f235c64248058b06048a400c523068a58aa3fecac316020ecc57f47fb91ae2dfa3fcc39510ad154e1cc85528fef1c0c33447f3955e19cc53e47f1827225fa3f6c217008a01044bf47e987621f9e2be817b23da46c43e847e38382059a353ca2f24361a9a3f0c6190a0d1f7e8d59429077e294a127c24f20a91f762b388d68fb719cc6a447038e0652c23ebca6111ae294a123c255048e41b211bcfcf046e3efa386c1650e191f560b8890a8fa31bfc2bc91fa8f8f1b543388e328f830c7491e40a7895652b43de80a68f7f474c26787188f7b019403493c48e772efca1f8bb082ef2da48ba8b5c814b05dc052427784ee1cec13847b5a4223a9c75c81951d7d1ece2db92dc8f5307148cb47918ad2159c5954233846646b23c5cb9f11ae2eb23bfc5690ace311a386c53313190bd617a870c8e871d0c81647718af224223b7c14725fd1db6255850700e6132a3acc6190a19)) (q (ReplayFast.packedGroup 6 0x1740b982510ace16142d0832388a62032128c559101a0034409874d101e1de40ca8d7d159a196408d9535158105ce02e849d02e600341e085850ace16848d6867106460f241284323901e1de46be8a2282e705cc51c4093877658d202ec6970646204c3a6880f22521de44069121012601742b3800d14c2160cae985e72b52070432c811b0dfe15f4528834f0476164c1a7871708fa121c2b1850104791c5e1128ae9255e08942c982b32a6211ec8d74453882a1292191c80d0126017489091250b3253b4a4794291a3a054c07086710daa53dc23c929681270174229805d0ace024c19185e788da295a191c00d0126203c894805d29fa56a2049c8190f9a203489091250126017400685e729da523ca148d1d02a6038433886d5079254dc12885990e5e0c8c03b8395262a0ccc4b546a78792476a2f3c09300ba0ea400683c5101a465413f857b1c7d118e0678a3a8127017404984538b06159c353859e8127017440787792ba6161404983b90ace114a049c05d08c60034191880d224250a43388d1d0daa4494a768153291e03848b1822b0792092c8ca85e70502024a231c80d00ba003423194fd0b0a05da02ec05d0a46159c686405d89a60172367d56712fd134e2b3846d8b060eec229405d901e134c236805d0d9e1a1c894859927e21acc5ea46cf89a6017424e8bd28d9b49d43348281056104ee0a5813b01d603bc01046bb8b321ace0e088088cc715f49f9881f0245134e006846d0b0a159c0ca89cc83b70f2415994790452019a0cac3c90af6449489091951b0e0dd413f822900ce209c0ed40d580ce1b3436480ef04520354159418f872e065426994910eee063c4964195a22a0e5c2698195292111b602e846d0d2e203c3bc95cd068a198a335c3b90922344c5b9446d801a01742cc849d0e6619ac4069125224211b406d85b9206a328c078446d88da01da34bc5831a7919ae2c285671c99198e29185830ace167c40788190ef21f34ae683bb143917fe8da8bd4812701f404680932555179e4069121224a11b41ae421581ee54ba03bc35d1ffe085419d866a80bb017403b83dd801a0f142f1822902fe03bc15982af0ce20e0c19886d512160f8c2b383dc883b1d3408d4077801a01742b3807680f3196408d40778b0a0f147168333095615ec2f192bb045205fc077812501ea107428980770b3e01e48cc45e3875207648fa81f88a430ea40ec91f503f208a407793d880bb003424e805d05d62d24288c5230ace160c2cd880d102644843a680f70cb2046c59c8225069e2ba415987c7255d0df63388e5c82370b249ee405d8bc61274288800d078a16642908559101a179c8908d1d0daa44946c394ed02a60dd4a9a822b12ca148c08d805c85d31edc3d282e880bb1b54140837507062d645b98201095615e402e86bb0e320df48b885e91f8a1b847e042e985920ba4a0445e78b722e74395953501e22d6c16490b48bc7328c2acc5851a7914862c29195082d097632a825c8a231c142cc849d0e561c142dc865f2069141e575911d160d12c69c3917487e7159c3f787e52815087e36a8593038212ac2bd821f092a142c283807508fd0f762c18d1f0e3503c632c93a2817f35f40679494810f15e43e88703017d017e1008292801b017c0788a7d010e017c07883f30ad61304523800d0d2e296c23783dc87e7017c0788a3100be03c41f98523077e1fcc8d543f38b06021c02f80f107e612c434b8ab10b3e003440684c914b512fea1f8e55178512c62c186970b3e203c89487d9287e1af472a8a8a87e7021c078805f06430c845588a470b0634ac9ed8a8a86431a5c52385832a1e167c1f98a8a81e3017c0438cd901e22edc19087e90efe486c23784bf07bb035c4ff432180be021c66c80f1176e2be41e0921b186e148466485a30ab20a7436a880f02a61de44b28321184a311ca10846f16c10c8666c8bb70b0a0f72078c08719b2127402f80f117ca0c8456d40f1893a017c0788b2913ee486c4369629163503c6258849d00be021c078832193ee239c43640f18ad215ac2b2859319662e3c25586ff075607048f692bb1ad205ec23785230e0647d4068812518ce035c96d8021067e1dcc078817f033a144403c832100ed12c61df808719b2127402f85e317ca12c456d45e3893a017c2f188d71651178e24e805f010e178c1df84b1077e160c659852302ce1bfc66a95ad261e19c415286d501c2054c4b2929718ce34ac5c781c10afa13cc7f145e3810e127402f83bf09620efc2918bf719aa4c3c40786d502a644a44b2943f18cd119e5e18d2b16850f762b487050a46167c406880f224a4484894846729da3474a1f81530daa259461241738746197c2088495145d01ae2b3881680bf05cc02f806b10422a120bbc5a3101e1de41ee406ba8ea017c353806b0b46203402f81730b0646d40d58a6280d7021c2c9805f02e6144c0bb806b0b46203c3bc858307bb35f48da8a4e82ef05dc04383a900be087e0e085930af614ac1ee8e3f00ea11a425c41778a26017c2d1880f0ef2203489080870ace574c3ef80d70ce22034892948f02ee4c8410f417787860d3c0bb44b7a7e22fca02fc49700bd105620a80d688cf44a4a3a911b0e7508ce2b385850b42203c89481dd10a6119c1198b6888cf0ecc26d8b5c88c7144c0d543e38a3e148c56c405f893a) (q (ReplayFast.packedGroup 6 0x2ec2b385830a2e167c407912913ae56a40f5880f2252203489093f105e50416159857b1c75017602f817705d20a4c2b385830a2e167c4078779001a570402e884d06ce1964082880d2242204c3a68803023619c4a338a3c80bb159c2c185170b3e20443a5880f0ef20eac2cc87250d8e28f402e882d259212141998a412afa080483486db20aa14ec22d954104aa3b521fcd3f1149d05de02f82e90b06145c0bb4367949a235c51f42f3a6922a12174c00d01750a4e2c18567001a02ec28b89d70b3e203c3bc95d284071074409405f8406017c24e800d19ba160c2b3859905260ba428b89d70b36203440991210e9a27dc5d985ff0cb20bca1b2c39b05920cec1008297052a030c1b586ce85e71ccc6aa93f3023617c45d186690502157a14bc2c9052d0ba62c18567179e0f04b208d3d11ae15848d686d5101a204c61880e10ce244943a694ed02a61964a9b811b18090a4e5e989d71915080e02f849d19b2080a119c0f300c1080e1d48583001a16641018d3d101a203c4098811224a44843d2874d0e960fb4149939d22361cac8bb80c304660bcc32c82e902362e82191c6db1a9d0bce03c8ba885270fb42c18d3d10261d342b3829313ae01e43c542e987361b6c9e68803067e55041b3868d05310a4e2c18d3d101e1fac40691250ace235c5dc8973291e53b432c965500ae05546269177018611cc238846501ce1d742f083ff092e30e2101c5990752160c2b3800d04064e748f383ed22360ccc96b872b0b3e511c406880f024a449489087b70526275c5d68bc704020e6c179836527990a4e5f582339b0e08a42f142038ace003411991770186080c28b89d7009a2ef2101c58317d6281462592d7037e0f0413e952b261e56b42cf91ab0daa054c0aa815701c6203c33a8677054a25943d28c6d073655bc14986b5040508ce2c185670b3216e4119851713ae167c8bf84b6846732e432f897a80bf33740068583093a159c119805f0ace145c2cf880f0ef2275c17488d7064635f428842e99692370c88d8bc68467160c2b3823300bf0fac02f42338b0608cc1fc852305d10fe61f58b4485d3159c2cf880f0ef22034890912507560f0c0df83c129da34740a986d512ca11dc46b83f92a6a479c8ca83331afa09ec5b78b550cb20ba21fccc270b3a2d8a119c5230b06159c2cf880d101e1de4894823317d62d141d98bec8467448489283c30b3253b468e81530daa259423b89f7046646541ba8e388647446c254430994060fe411083750636479a02fcb7b13ae2cfa02ec51d009b1b6ca95400d80ba0134518849d009a01740068b2900be2c441dd957515b6208c689421f8f860c24a60404d809a0e5402683bb100102c606187f0809b017c10f800d0d3e017c02e8bcd00be01741918c850162321c35d804c8647003402f805d009a06544068bf7190e0356a23917701a20352026c04d00ba291c02e804d064600340c781eb14b50c8e02f804d043f017454b418f872e15ac2c283b9031e167c43e87bf053906766e18c52809b013434f800c809b017c02e807b009a017c24e85990e66017410f87c3101a06742b58b7901b619aa10fc00d00be166424e8733009a0f042c19125224207840ef8d1d0e4203840a986d50ce254dc06d8076809b0f0402f849d0b321ccc2c1800d00ba57240ce880d101e2064892912122521f340f081df1a3a1c8407081530daa19c4a9b8077262a0ccc10f8e5f0099087e6438c85229a2de20cec5851c9901ee3fb8bcc80bf01ec02e8a3100f6017410f800d078a16640ce8ac7230e1cac8bb80c30dfe0f1471683a903821a7c56d8b291ad2178c58380ef07da26c40ca839b15d609ec3d182c900bd067602e807b001a1a7c56d83c10b06234414f856b0b421584406880f074244943bc81cd039e53b4016876880f700340f5807b00ba296c03d8523043e166419185a281632fdc8bf86b880f7148c2d18599043e00341e280b1230e1caca23812500ba148c7168333101a20443ba819d092e06545eb807b07da2e9a058c00d043e01742c180b12236119a058c29f2a6a148c2d1880d101e204c89291212a3e1de43d094ed291e361c199834902aa086425f80b116da263c2b59617019200ba058c91916a60b240584501859255ea25fcb8f1232319a224cadb0d3e28c2155d15b055621521f8ca471b862a2a190cb431b862f0a10fc21f001a1ce424e805d1462003424e94fd2b920174190421fa8ea01743928687001a0a7c2c1821f11a22b6c1f88b2a843f1274392963d101a12fc224821f2b75112625f849d2c7a203c894880d00ba1c94224821f8752448410f8d1c897f0174392849d2b920c82224cbe72c320fce35e84be82e71964165817287c70b2c8ab405d801a07ac02e412f867e0e6c097423b869e08ea1eec583077611220b9c39522ae0d9c05f405d82e6017400683dd0b062b5c2b3873f0b421b5440c87cd0776558456a880b1aba2b4211cc58304710f760b9805d144a1274280817300ba2b841ee83ab001a479c02e8173157e033c1f1865907e621041a7811b15a114060b9805d15c6160c8da83e3892e0f8a229c81f2379076e164820120a1035603380d501de355463a869d03b509466898ac482e701740b98559101a09442cc873308a636e406b84790fa1114e2ac88190f9a203c894858507d2344c40a42518b32) (ReplayFast.packedGroup 6 0x4fc442a8341878a4652190c65506410c8e7f38d8728521a34812849f04ca1912190c0071e560c260678a2285f705f405d425f857e3f9a119c49b1471081608a861c833b0af41db89f0830306041028b2b0b7219640ce422784f64652102c1810b72195c0cec72d206906065948b17166628dc59b8399077615b41f4865f10aa21844cd87cd057a0f5c57f8333272e547c5704179893628da09ec1590302370a085c45b1b8504162b4957280f71b544ce405f8592114202ec05d020a017c03d85990c7d017e085805d00f6041401b800d0b321ccc06d805f0ad60bec5bc405f883a017c8c0819c8217017401b800d040a320202ec13d02160f1c03d810500ba33649b5803719b20eac37f817906920b5470392ab0da2193c8c9830a82f31074407877907e1059e2bc83e4827b003408280371956042c09e80bb01da178a09ecb8b0c76160c2918d2b0b3e318c406912113ee0d8c620410b80f60414085813d006e059c01b94a114b5059e0b3857d07da4aec8bb80d100ce05e4434886d0e961e247208ba7068e0c8a0bcc9f702f204ec1149523056505e6a508bb682cf52845f2413d821601ec1d58105006e003465583ed18260b246b4845118c5042e0828037021604f423289d7083a203440791210ef227dc1908363176d04f65f28b8f0ad6275a085c0370b06003431d8be104be2e2a03dc07b0216572403084c0821701ec01b8105001a042c09e8037083a20643e6880d2242145c0b389f702f2321c623891f0682262436a8c19101631a20bcc037083a203c89486b902cf321411c8cb2827b04f4273807a827b003401b810500f6042c20e880f027a059c5c889e5190d059e89486b9190a27945c7413d806e0414006807b021610744078779027a2e446e1911b18d104f620e880f22521ae42c18b8f1a56446c633410b817632b46558cd91902089c0f58c4080f700dc006807b0ad256ec6568e410a2e44944ff407b806e041403d810b0a2e275c20e8be517ce203c894813d179a0eec20195730d1646aa09ec9d7006e107440791290a2e05e2085c00d006e041403d8be1078232ac2cc82330e5632040b387390ce6310203dd5c9020a00dc08589d7083a2f94406880f22421de44fb8321176e0d8c03d410bab92160c01b800d17162f840c7825f1901041609e810b020a00dc00683091ad201841b6835f9bc22a2a184c0610175041609e810b020a003401b83090a2e15941f7835f029a52846f08bc287df0ec43928e110e290d7ea508bcc8613148c0a68c630dd20c22085c00d006e04142b48cad027a042c6438de11ad231a2085c1050ad200dc09e853f0216139c5f3410b801a00dc656851702b20f0436d873c820b041409e846d06bd017e085805f18c50d7e0a68037001a0d7c1b6c03719ba13a454b435f876215f4184851713ae10745e68bc310221c943a585e50e290c261d88597190104160828037001a042c119c2391959041609e81051ad204f20bccbe70db60fcc2ad4105801a00dc0bc841d101a44844eb830918a62f0c1d486db2692200c0138c250ce208cc8f3831d02090c2601b800d02f2275c184841d101a44841b49349188e08cc558430986d22f9a0bcc583195a318c29181f6827b003409e81790c760eec1ca8345252622d217dcde116d905e609e8037001a05e40858b8a82f3279409ec037001a04f42b2853d0ad618ecae48b790a2e0eac9ed87250e2a2db435e86db067e0e6c37c86c7108a211c5a991210f6e08041f7413d806e11342338309027a581c06d413d8612166420e880d101e44843bc9129027a1cbc5bc8c870db64d2440193c7282e30bc33881250ca238dc54b80f30566519c11586af21760c74a7084a10c8504f620e880d2242145c0e183c7074e0d7c5c886db2692156c5b086bd05aa0d246ba830b02f253cc09e82fb04fe00821afc41d101e203489091290ef24f349a4835f039a04941b68363188d0db61b6914086130c2420e880f0ef254ec0cec19d16f10c2620e880d101e44843bc84711b864d2440186710612314a238cb9106d22db2184cdc3184a0c241f84467806e0034640800d006e2e2c2c185231a56167c631880f05aa0d241d38d1b27b632b222dc12b067e52e2226c44d006e116c232c56b29422d0a22dc465089a160c01b845b27b611c2232c44d006e572423880370b06572422d83a708ca119c6f8447193ae01ea233c2d5083a203c2cc872f074e0d2468d89d717cd11964eb8b4288b7107440691251c82119a226c00d0b0600dc31d8b8b1902003401b8be104bf0f042918d2b19aa0a7412f8c62830304aca5c40f985765222030c0ed00c203a407c844d00ce0dcc06981f903024c0a22bc7a7053510762c089ba87bb0e541b3c2cb2cad0c361658bbc85e70bcc1f542b9816e1a9a0a6c2d5029a38c4a5d834b05710bce32c93a685270cfc543425584fe1a9a11dc38306ea0c3201bc4d3006d042e28b86db123d017e1c983dc806f042c2b3800d00be00dc05d85170b06167c407877902f735f4521410b8ace003402f80370176042c0bbcd69150d042e36d89d714ae145c2a285cd153d017637f857d02f6042ca23403780be01740bb8457001a159c05d851713ae05dc2c1859f04aa203489088130e9a298432c87d71006046c3388a510476089401b8009056648048fc897e84ab1c9470a4177801a)))) (q (q (ReplayFast.packedGroup 6 0x17e03b917701a202c41d5944707da019c0bc817f06ca30a402f8bf886cb05e415f890b0c8a0c1c7f2417982f20cd6a508c4882f319cca15928910ce05643d287b718d632a41b28c1a80ef4b7c00f83350d662c545be873300ee36e41ea85790abe1c0c07b868302f10f562268c82866b2f4458a94a11911007e19a801f195d0cd61658930857308045d541f58a3217420f6c519109d0236365808c83a74ddc7c44181867207d200fc01f079e00740c08bef00c22e642b781d283030f3c00e83450596196400f83db0f921d3434c8cdd0941007e1e7873303da116c0c083cf0e6607b41dc801d02e658d43e1912519f60ae43598b7107ea007a15cc3c918d62e4c1d782d5057106061e7873303da036c614839503010ae60e0924b0cc507b61dc83cf003a0cd415c83c907260f3c00e833707721bfc39983d70f8a1edc0f681c107624fcc6aa86c9103e1af42f888bb05a2528a0f6c1ed17310cc63d7833087070ec42be93f90fd90d9632c836485730ee41e7801d05720cd62b78d3a85730f3c00e85a9079e0ae45b286b318910ae61c981dd079e0ae4359847317310ae60c08cb484b31b54a89423582e214b40dc421991e60f5a074c0e9013a04d40d84217879601b20a1c09d06a608d208dc1bf22421eec68e86d70f6101061a6846c803b010464180b102362f8c65781eb0596310c13e8673227a51cc2bf801c823701046418caf0162162c1dc83950596344c21e87c30f92310c89291210f4203dc1c181df1a3a50a460a81530daa19c42de916318ca086419a820104b218bc24b8c9682270b2c85a40418082050a07dc1750361010605883d50082301c64786590e66445c22880fb052e119207dc6590f4a20ec08d404187aa02c407d8c33222e11446478659013a1ccc03886ff07920d4c112947f290a09c42f786cd1e9233440208021042e468c15c40fb991e19641f18bd101f62df422883a127ee1e8c3d5811301c251ca07dc3e301f62f421f1cc8f0cb2162c88b8b7d08a20e84a6a43d581620f8c1ea8c1f222e2e641dd88e887ab11c423b839507aa17141a18baa87ab07ac16583bb07aa1f243a686590d32128624b8bda88ef11c488b8173003f4bbc1ca82cb053e0eec1ea87c90e9a11dc00f84a888ef06fc25043e3816211dc25b83e30b8a2fba1f1c4b70776445c2e283e2896f123c88b8509173111de05884b708ed127e69a8b9288ef1ccc7f784772a722fba23bc2c52a722eea238c49f222e11c41ca8477087a15fc89e44b783ba02c424fd117093d12861cb83bb1cbe1f1467584a089532d5c1668699092e2e12250c58b072e15bc1dd8e5f280e152c49e87c301960454892802f03c10f8e1f18b4687070d4c2af83832515123e1dd9635091e1f0a24fc47108e611de2268b9888e70e5421e858b1a6a2d1a238c44d16c911b616a93608287538ca734135826a050c010446786a654c2232c0db18a9116e06d8c7088a3033c5be41f586863002001c003026107ce0f981f50f7511362268c3302e6313a226cd35141e323a224c3c1104910ee362839f01b1107672293cc87e7197c9f88e0310b90fc6b1186db0a3221a43a585dc87df18ac34843e58ce6358a1e6cd69159d0db6abe876686c71b6c59843418ae61352184c3a5124d09fea3a80ba84e70eec3bb877904e649e20cbc37504fe38fa0bcc375032d02c60bc849901610bee1dd8d3084a3033ca228d7c833b15b40ce420784e61f0a0bcc0b1093a28d205bd29327c902c60588a3502f233640588179164e2ccc56f80b71596081c69a82c915fa54d457742078cb20e8469a8d7d017e2bf43bb827b068102de0588adf016205e459980b70592094205bc0b1166605e405b8b270cb2081c57e83c501ee3f9c428866902023f94316825187da2bba0bcc0b1146a33740588b2702f202da0f6c2cb1fdd05e656f8b33162a0ee4165963522ae1f0c565912109922cb2058c0b701620f0cb1c40b58b1e10ea058c0b702f202c40f68af5162234d456283b1016a2c44103c6590b16377a0f6c0b103da2be41db95e90f861eac89093cd2856044c592953f15b507b605881ed072a0b2c32c82071586245421e83090b1633741b641ed81620ec424d839505960eec1ec87c3224228a4a158362816302c424d8a2c816307b41e680b115b60eec68987c3224a4484a7693cd1a3a054c2e98b2481630b2c24d83cd144a0eec32c96350f861f1489291210f4a53b4a4794291a3a054c07086710daa0f248b1953704524654a8f947904f60d7405894f483db07b41ca82cb07760f643e19121279a2c9424d8251089107b6165849b077609441b681ed2c6a0eec3e19121279a0bea190c56f21a509461dd83210772557c128436d82e62afa05ac0b515ad0d8e05a8a248647054c2e943218f86449489094ed279a347412fc1530467174c05d41fb88de19b20c0c58b087902de0c080b70e55060605b8b27166a2ccc32a94e4816f060411985b9016e28c459486570746097c563937503f6030c56d858b29aa2be41e283211fce215416487070a0d097e5948657282e2154190825f15f10c86890912516524e5c56d83232a3d02de0c08233016e0fa46788855159a449489081fb15c253b4b118d1d02a6174c59740b7846616e432a849b064215dc9ba83a903f638fc06180b706c60e8c9f8885d0f4e4fdc5144363944a) (ReplayFast.packedGroup 6 0x20c5f043d3876e0b141ec87cb0fde1f143f584910a262f841e98d3c89230edc162881a88ef03a4035830b1ad211cc23b849116922fcc2b5823889230edc16284910a3e127c041849717ad127e24b8bde89230b141db8491072e206a248cb4301062d2a23bcb3f08ee147c24b8bca88ef2f4c2b587da88e71dc40064313857a0afc5e9430b85d202ec65e85990ee24982035c11b00d62d742b580e902362ec46cc80e902362ec41858c270a5a30946be81ab0eed01ae185811b062630b4a2f8c25018601aa189d1170615079e16a83ad027e507c0ba81e6862315a43a486b88237446c08d856904720c2c08d8cfd16be33c461742b7862644942d281e1040a1de43c087c5101e2184188843e840b015c10281cc82370c2c9a8830b01d2046c15b92eb0a2a147c626921b187d0ade5df85150ee22ee208dc30b01d211cc23b811b186a31341dc83b50aca15ac8a28b68800700b4001411b8616046c15b87e88237124418582b707720ed42c2859f101e1de41b083b9053a015c406830b03062d8c1cb811b022112466188885101a58842b38c2e88ef2ecc5dc83bb076a159c5db44738616060c07484dd08e6161423b8c35077233f45b4856b072e04442cf8361053a203440780570ef2046e8698287023511de3b8830a88e71dc45df430b861603a402e84491ad22b0c2b583b5001a2bea238c567076911461658b66888b15a446740e9a8a6111466c80e8888b111422840e9888a03a402e8af4806f2c3401b8c6688cb170ca86445b876a2c22229c51518f105a61df8b7f16f20afc0b44445a8a611121dac6db0769111666e805d0b06003405d8a312c2a105a185c05d15e5013628a804c82d3160c33986590d2903b6890821e81d33374185406d87960b54a39834d02d201b407680e886c708e459883630a2a54aa1b2c3970ad646ca185c30b14ee0c2c2228451056e4dac3b883650175114602e8a28888b0c2c19a8a84820b38dc082430ba8a60c2c02e8a2a87ab159c1b2c4452c410c2e1b2830b07a91116406912111690c2e15b936b076e0f3c2288a6506b21114185891e88a30adc222858326d611361ca8540888b1dc41f7c51501750f566b483d487c7017451143d5876e003402e80bb258a288c15e858102210d966b4836526d608e21b2c3b7149e0af48ab8ab086bb139480c43358ad208e2185c6d511510b961ca843c822315ac4f940dd81ba0442170c6c50df2211442387f5225213aa07dd45f028203ea128c39b0ade09441b5950a85b7197c06794d327e10a56296924e80df02540d4806e85131cac389405f84fa195c14a82e10512017a14ad41105ca483414a42b9a03a3b0c0c98f7c85373de47b6818d1d4d090e78490f3048641fa14cc2b917890a162aa8326844f00140a842078772081c24841ffa92e1dda0f3c1b1013a084a0cdc67f1cb906661d792c282f303aca3c413785b604dc9814167a9fe397a06bc2c7057a2fe200fc3c1224a4484aa8401d893a007c00e8c8f017e00746388167183e0cf4abf801f191e035c1d58179032b0d447dc41798af24fea06bc01f003a323c0bc81672afe2ccc66c80f70d062fbc09d94a11b0a32d40ca8b990fa232bc6be847901ae1dda0cac01d01ee04ecabf819b1f82125c183417982ce007400f8c8f1666307c62782bb075655fc63884451f6e2e649bf954682cf007400f817f191d04ee58192f9022102fe1d5834927be0b540b34061874250c202fc2bf26c5007600e8cd900bd007696f80611cb60074030c05f19b2018203dc62d0065018600f8c5500c20d7403b8c0680c3007c02f807b01e608940308d0104422df46448671190635f4ac4877680f7007c619805f003e320c69a806116f9017e02f8e5b003901de100833d0c5a47fa00ec1830039019e84693772095017e03d806700be01dc09d8b4707422f8c32c8d7d019e03dc3be87a700e20eac37f86a705aa0d24341827b050202fa09dc3c50e7238b43ca93f502f22eaa03dc05f00f62d1c56f8bc5067e01dc09d806682ff0eac9ef413b82560e6c5f186591afa033c07b877d0ef61e9c3ba829702762eaa03dc05f00ee019c1d5873907da0f545d5406782fe017c5dd8673077e0afc03b81952b162d1c0cc8355074209f41d583c305aa019c89087ab0f7601ec38e419985aa0d240b34195829a05fe02f8bc5177601dc5f1839b0ce609f415f86591a6a2d1c8bb80c305321e9441d869307da56120bcc81f059218b48de8fe4817f0a6c03e92be80bf01dc88d805e80cf1e8c36892ab06161944a20405f80ee017c033817907862dc4a9a8c01059231941d086591afa02fc113877682f354d405883ab0dfe15e49fd8501182a05e40bf86590eee01c40d591252242035c295965b1b0d05fe60a8d7d16ad04ee1a7855f044a54c413d8153053606640ff81e680cf01dc02f80b100ce0f0c1d5813b27be05fc5c68c43182a04ac15f82011eea4dfc7db417f8736162c1e081bf0dfe19640388087071e0b444448b650ade35f419f950b0eee1df40d587bb0e9a14ac1428699187504ee6328c291a6a2dc2033c3350ce64a240ac849f1951017e03b83ab07da511c8bb80b101a2017c39c836507aa305432c806702760654114817f10720acc33883ef121630321eac2c9088a080463286590c5a3f9c2298fe486cb05e416484450402566a0bcd4a11835)) (q (ReplayFast.packedGroup 6 0x1d1c16280b9029e33c4187805d021e0b541a683c9101e518c68d414f80ba33f4a0e92eb0e8e0d34125814e83db215442f91250e9e08ea0c7c7790409047e89493f116f102e602e810f19fa051c10582d9023e0ee4975834d072a08341ab87c3224a16940a985bd01721b541098569031e57ccaf88b9d068607b2109c05d069a043c0a3811f19fa082c1dc92eb041a0d5c3e191250b4a054c05c87c52252084c289875505f2480a1abd4c12c6a0b1c5ac420d85be017410582d9023e4bac1ca8585053e060c2b5822b041a167c289835704ae0b5a1abd621197108361ca880f10321de43e682d72bae0d0c611411f85b2017467e941d05aa4bac1a683c90e8e047c0a7820d2502215208fc05d05aa0d341e4811e861f588464042d9858a017216bc5690772161410f82051259095e02e81470ef21e043e288612bae56e419982568477077c102d125037e07840f982048417017408780eb86b20b54112947f27c2082c01080eb1bdd08369f886b91909053eb108c8c8293507496f4001875a0d640a4800125c1043e1fa8090820f1b4402e814701220d640a78d17239e08ec1bd82d905ae08340878107056905261ac83ad05aa51fc11f93e102920082091c57d27e61984091425580ba09542c1859f101e1de46be8bcc820b2f94165810484ab0ebc1ab8254845715ac1dc8585059658d447787c30f8a44943bc85a503c2585c02b81150192031409880e70eb61d92109c3b9072a1614337836110fa0a7416582c701c20ccc0a9953116b104162c183628123017411580910dfe0ebc0824135a9da00bca47410585aa0d3409a40919ad2084c115805d07ca02ec25781050a3e0244554410580ba051c082821307ca02ec18783570a26480c35e81eb076e4dacb0c81ab10a90f9628a821284db09b45ea409181220f3600380fc842735a408281eb076e084c9b585850b3e203c3bc817a876f298c51d8cf114b5084ea0e805c826b04d410941059ad2017408285130ede0fba12bc6bd240504161ca936b076e161433782570b3e203c3bc9129068629d40828a3c876f0f3c0f595c71a32298a1b1c3bb08990c3e1f28a9684db33c45e6422b80ba0d3411542578b0a0ee41ca887c84ab1c94964413585aa4f8411f81348457017489f94e900ba4bac115423f838e0952115c05d08da0b541e4851303d616643978ec91ffe051c2968539061e06c42c1942d201a054c80c84272be2167c406912504da08fc12b8fdb205a08aca708642861f1314187426d974a1694601417b82f62a5a127c2cb059229a20a6c00d2c350176250851500ba35a4127405d801a12841db805d079a0b7c1b193db0922053428a800d04da2c942848ac889430f346b484a0897f46ac66a949d2a960a7225bc3b9076912461e68ad716260f0424844a9879208a4342447384561a1215bc05d056e16043c88b3715c62c641ca82cb077246ca210c2cb2bf50ede1e6842100ba1e4415b85812c42203c40c91290f9a12a488d84731a260eda254cadb27e22b8a15bc05d001a09b459282b7166216144a34421a2361082250c05d086e160c2cf805d101a203c8908779093e588c00683651afa2b2224fcadb1afa2afa21bc56b0ace2b1a187d357098e0c3a127c05d001a10dc5644247849e091c9dd424fa166093c7774445874215ac0e640318c6a18e401843cd85be07ac1b1d11b06c50ede1f48b2886c701ac041805d093e03a425084dd088a0edc1e68362876f0edc2b58567029a2b1a1dbc3b70769111628a82bd08890f362b583cc89430edc1da856b1ad22afa24fc06b00ba03a456b8083077a12462388b1088e72c5cb2a8b18886f0d9402e8cf116610fe66be83f887a71f745a4411987460462041d11b0105096643186b881070964041849d01750d9602e8b2484b309641b2800d0a5a01ac0d587c32bd10d96006877104b2020c035836507a612741f244178a3e2dda1f2ca4319e22a7a1e9c00d0ee256dc1de8183190e26bc5bc8a970616147c24b8c7686170e942c2949d053a167c8c0820484b303a4035830b04b211ccadd823884b311ccadd800d14c6096428f849e84b30edc12c8cd486cb33f4006430b81d220ac041411984fa0ef42c281bf0b3e0a7466a91ab0822203436c86d70cea196c3dd860502321d02162c14726190b062b4856b16950ade02e8b2e84db017456e418f8ad210da0b0c67305f9044632b83a307c9020e0358d6907a616141de808304da04445ca8a050ad6063c1cb8161056e32e20b0c18f25d62cba088c06b1ad20f4c041826d077a16141628421022257141ec87c30f8a1f2c89287790f4a1fbc0f085a51a7a038c0728b8b0ad6063c47790d3022a00b409887650c1607bc0b08a08822316140888445172d09b62c28c8b16f6108464683a50b29097602e8b12810701ac1e9830b1ad211cc12e808304da144c248851f077a1614006849719320d9420b82c1224a303c2d2809d02a6520a248c51f092e2e1a136c3bd0b960cd45ce4083892209b416283bd0a3e125c3aa808317051246ae487da84bb01ac12e8c9316fe124428f849718f912461d2856913860ef42c2829d293a167c4078779040a11de0c1805c84bb161423b84910a3e125c63f825d18ed124628f921b16ed11de2cc87350c0200321e9c0e900d635a423b8b4517d62f3c1cb82c5076e23bc09283d317da) (q (ReplayFast.packedGroup 6 0x246add85990e5e000c2dc90350122197c04c41638ad2189a0a7c42117d5051e0a7816317c20fcc0a3416381320eec20e409997861b6c28a8098829f2fb45e489eb057a51745df4147a8ba2ee2048c09117cd04de19a8a6282270eec43e40f9a22e00ba026c89b1f8100be01780e101f20134a298a5702f654843bb404d809a00bc07081130ad60f042b0404d805e03dc07c804c826b14b48af411381f2290c07c802f01ee053a082c62f04b103e601780e10006044c0de856b072e03e40828585077207843c291250ef21f0c88a90d3238e0f646be828705c62a2a082d45302d203e6089802f01f2161407083b903c215ac1b083970b0a103a07cd453022600bc07c80f7026a0eeca9687c50ef235f424a8104826b000c5e18a0f00d5046e8ba8be681f3514c017811301ee051c3e287791afa046c07c411f82c604da089c02f01c2514c0018113147616141dc81e1224a1f0c09a4113805e038408f85850225047ea29802f01ee047a09ac39529220ce452041138772078489287c301ee57a4ab0806a805f514c0178113026a295c2c2856b0f0605ea0b7c3b5017504d6089802f1485044e017816f0b0a04d42b580030226080e10685a082271614089416fa8a600bc0b4c00314aa1934ae94135805e514c51d83950b0a4dac2d09657026a20341638a3f003e28f20a7c04d0b062d7c5bc83bd0ace0ed45bd852d092e06ac20b8d08809b514c2c18bb3029e01342d04135ab622074b2b411f829e2cec02690e2820b514c0a78bb717ae01342c1811e81732cf45e18cf1179100be24e802f017216140828b7f07d63212082c105017200bc09a856b0b0a0fac46b8c2e826b05a45af41158b0a15ac2cf87db0191041608280b90ad60a7c2c285a10193203489294ed101e1de42b583a1088a585c0648115020f44940df83c103e604d2082c02f020a125c20b4105805e2dfc05c858516f234f4406912529da054c2b3806508ce2d3a062c16f01e902e60179453167e15ac5e6851b042500be05c8105005e041c10180030a2603146228d7d0eee449489081ab0b4a57fc2718c4a818b283c0628c6684072d9caf487c3224a16948908513035657fc2718b94820f02e4082802f020e0b2c70e4149872610f2083cd130f860e542c285130a2a10f40d58b62805f041405c802f020e147c24b814882e732646788ca68293142464c4107805e04142c28b8f040634f2017c1050172041c1cb856b053e0ee42c281bf030608ac1658d1311de1f0c3e2812d024e44943bc85a503c2434c675802e820f161468987cb0fde34f424b95e4820b02e4a298107029205cc0828b4882e705cca298b4307a62cea083d4530006041c5e38b4917ca33c46be8bf30ef215e43e28015175a02741128ae9290a1a0c1598375050249d437241078172041c0b9c17328a6046e24b851f17ad041ea29851f092e2d02082c28322ae2f9207cd45301f2589c0a340b980060414083856b0ace2db405c85a2820f04141dc85850b3e203c40c87790f9a046ca968003020d046e08d820a820b514c0a780f9020a357c5f2414f8ad6159c5a1410581f2514c0b9810481f3000ca2980f9029d02e61c983b9101a206489287cd0b4a02e41ec421397a62f3406782f2839f4494890854d29d903161cb856b077216140df95e9057a09cc3e188ef039e449489081f3025a049c06285a503c21c7c27180e50c82497a106c3b90d01082e00183dd16e5080e1dc880d103244943e685a5298202e60a980b8829f2f1c5e18173167903e6a298b4901f2168a0a4c3130619051eaf48bb702e62ef207cc2cb01f1046e1dc8585072619bc2cf829d1032054c3e680b9877202e423383568097101c26b938900950466255852d0dde1f42089c56b15162a1c06787830641043e5268a471a1628fa083d6351afa319a07cc3392bed03a610080f881730af4228409197e62f5432c811281071cac9ca40658cb2080c2cd404d901e20643bc87cd2bd2573a001c0b905be0194074809100060b04041804d0235000e16f80650106145400140b999fa0172001c05d19fa000c05c809105be019408d80830e8e57a4b0a87c28007017467e82df00ca020c2c0859f10321f34407877902360ef414e815b101a527407280e30172024402e81832bd2000c5c088f70231000e1d082052c0a585c4e3800281734d4402e4065817201740f5810f19fa0194048814880cb017403282c501d602442b5810f017207ac0a38cf117c2041c5d3414797da2ebc083d621058e0d0cafb4091a5d60172032c10f017201740a381eb0122041c032800102930b0411c8b4a80cb041c02e809106b2043c1e785990ad6019405d872f1ffe3fbc1e883b480cb017404881c906b2051c29684af036a44fc0328097079a0082087c0b900ba07aca0e8cfd167e043c136411f8a3e167a087c05d283a33f459f856b0b321dc45e7851504aa052205cc10f0172047c19a805d01d60d349758cfd16b60b1c971411f81720ee416f805d021e06fc0c1856b072e03ac0a7805d021e03ac97582d901720ee408f8c1d11d21454656411f85be01740c1811e829f087c16b81f304ae144c185411f8ad60ee42c2859f06c20a7440780570ef244548698d7d022a032406281310eca27e430540b980ba33f4a0e92eb058a1d1c05c8b8116f6588408f880e8173017467e941d25d6) (ReplayFast.packedGroup 6 0x2c3a01bc015000611dc035804b006e01942c281dd072603fc15b80c907d202f442a4015800611dc035804b006e0174032800d002a2c245878399017a103200ac00308ee01ac01b8065001a00545988459042a0b1c576401580d600dc0328393000611dc0258215017a1f0c42a8015083501ae001805d001a11dc03580c7960e3784592406b80ca0f0401b800300ba003423b856700d6116c2b380650006003423b8393018e0d9c59740c78726159c03280bd0ace378a05ec1cf09b202f2035c03701aa159c03283c100060174006847708b601941e08003001a11dc03580c7159101ae2b38104806f0194001805d0b0a11dc24e80fd006e2be45838149165100de001805d00ca159c03587dd0d8200da035c5670006019423b806b15fe0e4c1b340b9962211c405c41059b320196001847719ba2b6c0068add0b02043c5708d3d101e1de40828567093e0534032410f800611dc66e805d15aa003456e810f020a53f40018cdd08ee2b6c2b3800d15ba11241da40ff801a11dc59780ff00dd043e1b48ae2820b000c66e847700ba2b5456b800d1bc22b7207fc4db166103f65888af50fba2c5a078c00d08ee2bec59787dd00dd019600183ed00ca2b42069c2f104b503460c787c4819715e426a855709a1031e2b583b5072e160c0de83392ac2501c49e854b2b5e02f43e180c70196049c02b925f03e61902064c3990ad2161420184751b7d02e6006825c81330e8c16d40878792513a041c389010d000609f800080df00341b2406d88ee10da02ac5c500d9012e3c880b0808701ac614402f8af60bda00bc1c5002d000e037804b0006010c2b583c1243605ba001c043092a020c38285990e56010c29c802f2866000c9ca80550b7237a45b98b8f16b203c46a54083808614e40179433000616640418b9d0e5650cc5ba939500aa46145ad4083805e50cc025804300de001c2c2936b021e03f46cc80bb09561c340a2848c80df125c021c04b010602640378aa1008635f428985150eee06ac05d4099805e020ca198a4500df020c025851f0b462034461806e8107127401785990132020c04c817f005d0266025814f013202e40648c2319e2305a064c56b0b0a03242d040b9809602640a781830006166405c80d104021cac7e480550a2604540b940d1874215ac2c28c6118be1ae41e081ec8173053c2cc86450e5618c48164099829e00bc025943301a202e4af1809881a3034c5c340b9829e000c2cc80b91a8e083c9bb821125f2015400285b70a5a107c39582748173000c0179433029e034432280b881a32dcc5ba8b4d16d60b2408240b9a866080419e9173170e18c41a89056809702e424a804a8173053c017943328a6000c05c8bc116822f7c362836901fe2f640928351052902e6017943328a6053c00180d10a3e00bca199453029e0b0400185830b3e203c3bc91291afa046c05c40d1967a2d2c1cd851f01a22d0a025d4530096051c2c183eb14b5051ea29802f286628ec025c02f2866514c0a38b4902ca027c0b48bf307564f7ca29853900062f1c0178bad0096080419e819482d333c45f24165805e16640b2835b02c505960a3945317ba000c5e3802f175a1914307833d06a23fda0a3c147005e0d6c2cc8163878613da0a3c02f2866514c0018599028e027c29c81630e5602e40258fc904020592025c20f16064dfc0254163805e50cca298003075615e49fd81630a02059659c858307d62e9a0b1cb3d05d62f0a0a3d4530b3219140a7872b284e051a0a7ce5b005d051e2c19655175d04de5fe9032809b01348f340998b06026207dc0fb2b660a3c79940fba0ce13ec85440c991ae0322026c3750099034e2c296551711034632f841081332d641888b5a809b03dc9cd40438b0a159c65f402f8086013401780990e12145490d80ba81330134021945314ad00be0178567009a010ca298a570b0a167c40691212c4601be38580ba805f00bc00194530086445c09b404d808600bc02681412412034c03780d108a5013601781412412034c026806f80de1522026c00328a6010c0179117026e56dc0a092090132167c407912927e2315c08f817503f202240d980fb0a720d4c63f8c09160618c4100804d1f9104deadb8bcd18a6321c2c281f6822717c436940d1813e0504904853902ea06ca04cc5810b0a2f3a048c09d01f501be0a08dc900de482420380d102c9010e04885850132159c02180030406159c1ca83670b0a2a444f383b92bd235740358a671c560894544851f097d02460219453026e010c04c8091005e514c0018a5502260ec437f81c10b26050429692151b9212ec24a83048227159c5308339059619641ed87c50f961fac3f785a10a864e0c6e440f982e2450a037c1410a5a12ac0eb9209036a06cc1b980d1011201ba05ec58302250266048802f28a6000c07c80990b0a010c90a8dc9240a02f46c98a8a817b0e5463483392ad2152a021c091008600ba04cca5b008705042968dc92412010c068854902ca1012048c003012202ec04c88ab06be159cb104099a8a60f5452d4091a8a6160c1ca802f0006050488b81d724120dc41ba8091077202640b182390282482488b8c6f0672047c0ba887d03f2144c05e4099a8a600bc88b81412412075c1b883750122000c25b85690ace378463440918186000cadd80990122053a04cd5bb028d))))) (q (q (q (ReplayFast.packedGroup 6 0x55821bfc3c90ca503ae07580bb03ca0cfc1e08787041304940959447149903ae07582f082371c9c11186c90a5212ac2c68575286a1bfc2b182090dba046c285436d8b1a14c42da41e58192079454e837f157a0c0c1b6437f85e20dee39380da83cb079452680c906f629cc1fa8a83141e2aba1bdc1e5149a0f044748aae83cb0bc4064944b146e0dec55e86d103c90dee17894a1017616341a2843f0f8612ac2948d4083cb0bc4064944b146e52840f2436d9ad229320f2c4430175036655e8571074a0bc439681150176036421d94a10d7a03240f28a3683e70b240f94369857e0b2c0ba41df837a19540ef4367862240d2170c5870db614741704365a96640b21b1c1691b8a082a1b0c0270db602ea1afc1eb050d0c8e2b882f4851f00743954191a256505a075c7272725024628e85da810359746ab82db0cb20bc2001cff91d8606447be4001861e01bc00e83390686000410980eb04b10006187806f00020d0c19c85c507920ccc00180eb05aa0c8c1159281043d000e2e2833300060a3c10582250102087a000c30f00de0ccc000809100050c3e12d80b085a71d14169428f86720a52037c25b038a01bc6b4801504060d0c0eb9453050e0fd41858283941e0b6a12dc345002a337424e8345051e0074082833f04b6060c187827307ea05d4a15886722524fc41414359803a1cd20f9c215059607720f0c2e3031e067410841df874a0ecc66b896110aa00b489281f303be1da40f042c581ae0a3c10882c5020a37ac12d4041803a01021abc17b0caa0652183c645060e40b219ac4790ac50c8e1a180eb03ed0b6621787cf0ffe0b620c0c3c90dba11ca001c00303010076001801c8163000c058430780060c1a190c0032afd0c4e001958a8623000ca71430f800647aa186c00311450c2e0018a80860b000c5dd42f980062bf217bc00318a10bce0018a1085e3000c55c42eb800632ea174c00319610b8e0018b9a85b7000c55642d98006149a16bc00319390b160018c888583000c65a42b780062f6a14ec003168d0a660018be2852b000c5e2428f80062f42144c00317dd0a1e0018a5e8507000c6414275800631ea139c003191d09b60018c6484bb000c585425b8006315212cc00318e5095e0018b3284ab000c59a424b80062c7a11dc00315dd08e60018c00845b000c5fc422b80062eaa10ac003180d084e0018c208423000c5be420f80062e12106c0031719082e0018b708407000c52541f780062d5a0f6c003182907760018c1e83af000c53841cf800630320e2c003146906ae0018aba832b000c621418f80062d920bfc003189105ee0018c4e82eb000c619416f800632ba0b4c003173105960018bf0829f000c652414d800627620a4c003192d051e0018aa4828b000c62e413f800630ea08dc47f0cd904561e0858b0a9e219c3c28d1d0646077a064ca910006126c638406580ca0322087cec9030a3e0a084c3bb1119041e0828a9e80931a1c396400f801e11a402441058006126c64840ff84ee1912078c109051a0a3c79840878c2a021a06bc00301ae126c00e8c6b172632dc19c915b10c21f348e387f917d2171462440d7893603c407f85c501e2000c0a180d713d503fe001801d18e60eec20e8c6481e3000c00e80ff01e22e6c5a38e53087503c61dd800306721b6c07840ff80060eec6398b7101da4f3207ec5f506fe009a068c3b90ae20e5c8e3854b01a21f0a078d51b02ce2fc206ac00309360072064d01f019240a2017c02f001a0fec05d402fa22e003405d8533028212ac017921881931b9c01340c780060a6205cc00315360af4540406f80062a3c19c8a9a8083000c144400180020102006cd692866003424c800d0aee445c037400d80062a3ca198de1000602e40068c83000615b421d93ee8173445c05c40bd844a54ca05cc0031bc23242006c00d017202f4a258a76817b50cc06387050172512c0068a87017a2a2a063c0b92896003488b8a92817b02e4a25800d152651841f940b9801a35a4036c003151d0036a298de1001a1264036400da866000c5e8800d073e1b149de80d880df1cb4a1c406d80da50cc53c406da86600341cf8a9d28be32f4061827d229e1c1a006cde12866003202ec0030e2500560018a9a801b445c54f4003802a000c006847700b9003600a8003001a1454174400d802a160c001800d0ad60e742cf880f0ef25084310961f005a049c2c1859f101a01bc14f810700da2892006c00307c611dc0064079869e5362036c1eb00dd003600a800d017601bc03681eb2866230c512406d801a02ec0018a2d077601b2037c477002a01bc0018a2880df000c1df801500da003405d406d88ee11c4518406b8fc602ea006c003001901968ae802680bb0174515404b8c360cb201bc6ff0af2201a00ac00300ca16140358015001a11dc02e8b091662012c8ba885f0fde125c1164015817200dc03285850006003423b801500de2cbc69e880d10264494890874d1b0e01e41128aec802b000c02e8015017200dc03284772a6a04142b3806d160e2ca457583830a0102e601b800301e201ae4618064806f0054a7e800308ee00dc0068afb00ba2c2400a872507561b1c1b68aec806f000c00a872500ca0f0c8c3806d1b310056001806508ee0f0405c800300ba003423b80c700d6000c02e806508ee005401b8b0d0192) (ReplayFast.packedGroup 6 0x3b62b8811081d7080c00a81d705f60b6a06bc58704fd015602c913907a5010606c805501920104139839302fa0a2400e80d70276095a06bc0d702d201040be828900aa032400e82730e6a050206bc0eb02fa0a240208273077201548b380c88083015402080d880ab036406b805502d2079c0cd405581b2446c13980eb05aa035c02a8289077205940bc80ed04ae162ca76948f1a3a1c840a986d50b7a4cbc0bd8371054a346c669405581b201540cdc16504ad03b606c80ed01d5059606c801d02c905e606c80eb224a087a09dc27307720cdc06b87310432424c103817a81af05f409d827305e60a2406c801d01d61cc40bc8257069a03240f280d702d213741554179827609cc06c80eb003a0a240b2817882770d4412b80d9003a04ea0bcc0c91a1e15b4104416585d604ec13983990e6a096c7ff834b060e05f41448e2729220b0420a87c2827704ec064872b090904ee175872b0786461ca87816881ef0eac98e40f384de191206ec5bb0b9d031e232927680cf0b241008066813318b419e86f6809b126c00dc0c70036013436a911b0276031c0bc801b009a1b5404c820d1bce0a6204cc01b013255b2063c165009a0f140799527018d02660bc80f701ba006c02686d522360f140cd8375018e215489086c51a3a0262063ca03064a0b3a04cc65f073e0a74063832306d602620cdc855224205e40b2801b009a1b5488d83c507c24ba407982491a3a0a720bcc52102cb446c02040f7869e0f141f083750abd03761e2833307c20dd42af801b009a1b5488d80dd0b8a03dc09dc2951a3a219c89493f104d903de06e85c5078a0ccc716801b009a1b5407b833d1bce07da07bc33d0455037688d80dd067e0cf411d40dd84720d1c12e401b803a006c109834f044a013436a83c527be49a41ba815315d20b3c07081e302c9006e88d801d04b20f1406e837500361404a2e82ea803708bc00e911b04b201349bb937f25f2006c192831d0362095419d831681bb08bc00e80dd05c6446c12c804d078a4ba41f08255063a0c7c0958a0302ca03dc9bb92f9003503de1e283e7045e09641ce86d52386185c8de8ced03fe072a06ed11b003a096402683c5075238b41f69595063a084c0cd813b05d5013688d804d069e126c00e80dd04b2084c24e82eb01ee0b8c1d49595027716e418881da81ef126c00e80dd093a01341a88255069e446c175821304b20ccc164820104a20ba2077c5750039037607b804d0e0a07640ee8221066203bc1a7835122360f2406e83e706ea4e6c33d813b03921c1412494172282194435e82dd0c3e0f640bc86a306ee17f20bcc6a3048d037688d804d069e04ec38281d903ba0884198831501de07241a883c907be1a940bc82b507120e2c35686ab0492450435e82dd06fe17f4204837701b90926058857103921c1442f874f1b860f52110c1c9069e0d4488d83c906360abc159837502764e7435091c3049903ce07992b904920c6c1ba82210d4a4e720eed11b06a20d3c382872b039207743828fef04a63f24164832084a745c41b34249879203cc95c831b059d076624d81d88453119491241d983b208a41e4946307cd08a602681d90e72446c1a7836303ed076638281d90d0e1caa0ecc04d0e0a0d3c199911b093a05a406486c5073e0c84188816f237e15b442e82f50f4e07641b5941281df08a40778330809b013412480ae81e303c479b424d842607dc11c950f0475092624d82ac848b0924122905104a641aa122c24d048a42c2156c3c909ee479c1d5911b07920dcc19482ad044a04ec71686a107b5092684790c1049241621edc3d9089e3f043af8fb887b3084c0fb8cf103d90776109823b03ee08e4a8381dc87ab09641058cf104d90cc61e48330879b0f3427743d38c1a4a421e8c65919350f3622f804722590ede2b991fa876b0eec1df817486db0514362814e853704ac19b829a860307ac18541e183c20832178c39508a90a6e49e81df8ade0b6a086c3a5021a162c0ef41859f4e3b0c0c28f7c83130a6c0c4818503263e8a0c4cebf03123aba173cdeb055505be0b782e189360362104c49b02dd07960648141803a0bac1cc83b9037e0504a2f816f062216e47cc80c327e2201442e836b05ce115a0beccdd01b103ae00e82ea81b30bc406c8a6101d62af40f282e1153a0f2c9db84f5146e29340be8208816f0eec05b417d85e2036453080eb157a07942ba86ff038634040be830109fa016a170c5910b6907961788537146e036453080eb157a14a45738a9d01760f2c27a89ad149903ae0f282f1272602ec06c8a611a5e28dc1b680c901d62a7419c8591079607a40a982e086db07940758a9d05e203645308d691a5e4e4c5268a37041326b405d41e581d61c1439640eba236032436280eb146e0cfc06c8a6109ce2934a3a80bb0a3a5052075c2f101b24edc53040d981d628dc10480d92866293206cc0eb146e0bc410481e501b202ec6f5943b157903660758a3705e208241b680d9272508260758a3703ca0bc454e83930b16082452683391bc2152c0b380bb02a61b542c6922e841303ac51b81e505be00ba075c209017605640f280eb157a0ebe19f82e0841303ac55e82f1095614a4178858d03ca350442a91750ada2aba075c1e5041203ac54e833707720ebc3c380ba875f0bc429482f10b1a03ac54e81e51b1e)) (q (ReplayFast.packedGroup 6 0x2d439380010cb231da05ac49b00022a542bb80e9016a4ee41e2810901c640d2084c6870f660e1c81c8fef0d1a0d92074d1870936000454a40e38cae0f42066c5370161000607180cd000203a452c8109154103a606680e303d629ec0ce8aa081c70444074811b01c604a664c805717b9046e0008133019a000406880071cca046c3918f2e823703a406683bb154e455c0b740e981d20b3411786870c8a4af2074c0cd14d603a434380cd07762aa45508aa7082504460668aa881d3000407480cd02220f2408d80d109ea296208dc0e9019a29640668001276e02c44d695750175044607480cd22f204440588d11017651d452c4111819a00049db8a5881d303342c5848f05ca29ea071c4990001033624d8001828e00741e7814f0732033415b83b901c604fc00083d70f8a44a49f8814881c700740a7819d02910336a9c8cdd003a053c1cc82b7077605341e7830f02220f5c06887c51ad244a40a291750ada0522065c0cd2212032c88940cd819a1b843769100819b442c37190f481971b9c87f40c9a5d602c205bd4a10175024e2c583c1224a4484a76871f2c46097a02bc093028e024c02b87c5078200740a783a327e233c442d80d10f7202dc13a819d2922000409f40b78af600746b492bb28660fb40a2836d024a092c09781ce8127126c02b878529da054c433858b0782588c119871e80af1de48948d7d01a24fc402b91250f86024c06a80b7028d030e0a586ff00d611bc2c984690d52583205bc057224a1f0c3bc8d7d01a244a49f880930f1221b42c583c12c461c7c05d86d503f5024e0a787a51ad231841cd956118fe04ec1d4937501864f7c0748c1080af44a49f880570126329c05b84a3029d02de049912927e22aa2049c0570ef235f40688093028e024ca768153222e02c472080bb0b1a14a423793c4812753b40a9858b003a128c6b4911701922c8419f839b1c82327c2c6852900b616d436a80b718f9015e89493f1025a1de46be80d122524fc4094886b019621bc3e680930f5a196434383c1023609f415f8161055218b4a5781f1291e038c32c94ed00ae1de46be80d10f4a35a488b80b102aa48743cb85e1019a4fdc1cd849b1511046e0e0813b222e02c4a50849b152a046c05d413b987e31fc0268aa8819704a443787cd0126523c070857b0ce219cc09680cb187e31fc02681972735032e03a94ed02a6445c05894a1024e126c1d8857b038202ec2c684ab0a521b742b1864b019504b60a7801d028d04a6a768153291e03841e094291a3a4f3433886d5024e053c16b846f252d049e02d849b017504261dd810905e104461cc83bb07ae1f0c89094290b164494705854b0f8a44a43bc93c70ae2505c8a091670ea2177c35f802d02ce08140ab815501661b64324860882130ccc1dc856d27e20674b1688552a3e30f42518a7a81d7337454a40e588c6296a06bc189016103460688a4481a7001c2dc8e651e55034624d820e817b126c52c409987760bc2042d661081501fe1e480bc80cf019c0c7915b10be1d3c03f85b305f101fe03f830b00ce063c8ad885522420f0c1a892e906e602141828deb1a3a035c0bf4085a5d20dcc1a88143042d01fe0428067861601fc66e8066810b063c0ba83b522cd01fe1d486c5032a15b48ba885b0f724f7c116857b0b124aea033c30502ea343c2b68194803f0d5c17b4017810a1374033801f002e0a1c101830d00fe01b415581ab075601b4363838103ad0216033801f002e0a1c10180bb010a01b46f581ab07560a1ca5093710389021618180db035501fe033801f0909019e00b82870406019c05d806f002a1b6c0b34067840600541cb8017050e0ee4037830d0b16397c0b394db0a961f0c3e286d70db244943bc948f00ae019c0d59167010a1fec08480d1278e192436180b302aa04a43044067802e0a1c037801504060e5c2c5854b02a6059c36a801f01b601b42c9922f0536071200fc0670406007c18582830029007e101806700de005c143801507720e5c1eb87c30b16007c07540678406005c03f830b223601b4143813b008254d40eb862d00ce0714095850105924dfc0e9406780da04ec020953503ae18b419e835103ae019c036407f8406005c143811100da04ec02083bd061a162c6e7867310ce21a443693af25121de43cf874b0f1203940718153024e33ec36d815b038a0d440a88125025a182c3a9815f028e01fc29c81b70146075c19e862d0586034c04c415f8db60fc417781f482a3162c6e788670ef20e740a8412784060e74186812702a3077c0e64127825a049c095815e82770c3439282e70355044600b82870406044406c8725060606aa088c203002e0a1c34382d506920a7c1e1872b0ce6098c94487a502a60c9c1958625255604ec9038dae81af05c49bd40178406005c00a839700de035c05b86db04fd026e1668fe4802f446c0368017078e080c67081ab0ae245d442a9121060201e69a4827e802f044400b8300808b0c2c314862d00f2075a00bc203223601b419f812b0306035c02083c7053e0efc3398dcf10ce21a4894874b22b606ac37f83ab0af251d405d86db012207d403d80330d7a051c0eb86290e320d3c0b28017008a026c13c401782a21ea4327801682cb3e342668f908283446c02e413b86920b5437f92ab01b60bfc13d83a1057e0662088d4530389) (q (ReplayFast.packedGroup 6 0xa3c252409381261f0a052c0dd24a9027e1d78a76813715dc00693c101750256230812680330d4400c4023817a036200cc11b013e04440118019012a068c0d78075016a369c80d80a501e62fac5d4809b179d02962b98806803304440948019014a00f404a81a3035e06a420580c30b76126c05d85f900f64a6c2a840a5807a0254034849b0151006608881af014a049c1c28018814b046c011c1110c8900660948111012a068c0d7849b024e0cbc01380bb022a120c00c84e302123e7a00cc0690152008c197802710663e8c7a88fcf014a3c9c0ad815d016607c42fd8018824f049c808901b01a64012094c11b0222191404a81af035204a409581a9012a0444094811b0c8a01d40c181a9035e13740968095034616b4403412d9aa6365c6d382d91b4504ae811900d021240b2094c03d0109049e09380eb02124002093d00f01ae400a08dc4990129045680d84e31f4904462498094818715cc2ec40b5818602f45d6409fa76e025604a809f0029025604a8014814b20ccadf8236812b0d440d181af03520ccc0448115012a00741098215014a51d411580b5022207da08ac01d06a20d340d781a90e5e030c00e902d045221c205ac167238e1b543e284ab016902561a6801d011202541a881a9023e10e4162811183f2482205ac547016900062188000821b10cc0004109885e0002081c525000103f61ff800081e7146400040ef885a0002076c42b000103ae214800081c7109c00040d7884a0002069c4230001034621a8000818718c400040bd8c560002040c6510101015e2bc805680b301641e940b9808a068205bc0452c05017e1d1805e816b15c418440118022089a041c45d01e501ee07e8cf880f3530c520406d868a0a4a035c345152d019e0dd87b5016101760d980d680af1b247124049803a0052022c0ef0aea0052017c06908f20edc20f401b80021d0c806401780ce0bda00ac0151ad2005a00ac01b002a01b400b802f038a0cdc1c98045009202ec713835e809351d400d801500da005c01781c5066e0e4c1dd804500920f5c3e19121224a0e0c1d8857d0dfe07041438d1d2852523ca7686d50ce203840a9953703ae065c100929d1f71012600b81ab003600541dd806d005e071419b82f105b5011600d80b9003600540368017005e071419b830b0ff21f0c8908045035601e44f582870176030ca234045803600540368017005e071419b830b0aa60b6a00dc01707da0114185806d003606ac13e81d704020aec08182da8037006c6638040808b005c2bd801b0082005c1f681d700da011439281ab0d8a50cc0e292bb024a04bc3dc885b1ae20b6a022c739002d006e00b84e7050e0f042c5868700ba1cac287806d2866071419f81bf07860ea40e083830736006c185867328560afc13e888910d221ac168917d0e961eb41c782a9010602ec0ac851d0db601ec27685d72481006e00b84e7050e0f04343805d0a1e01b4a1981c5067e15ec1d4829f008a00cca62806a80030004075801b00ae2b9c0248cdd1551012605b804901a21d447328cd900af006c05a849b00ae2a8205ac0b515b202dc02480d1017a2f7c2d98bc10036034c5ee87290909034e0698bb5009a2962069c0b515b202dc02480d1017a2f7c2d98bc1074e4f7c4a68ba4817b006c39380bd01b62f0205ec0b515b202dc02480d11b8615bc5eb40b7803602dc05e80e315ce034c5e040e3803602dc3bb9121224a02d40698b0529da347472081530daa016c62d40d380360dec05ec78110c2006c06980ed01c602f402480d1074a1ca408440ed81a602dc07180bd090a2f0205ec0bd016e1ddc8928779003601240688e41022a098c62d40e381a602dc3bc8c6104c62f7a069c01b0eee02f4b2981531ac216440e187f50936034c2d6807508fa158ca3a84a70176147436d948681a7006c24d80b7090a2a2205ec0b5016102de00d877b0eea034c05e80e304461af43a58777224202d457380ed016e588c58e40b781a6006c3bd8775017a038c05a874b04461af457380ed093602da076cad901222f62071c01b016a01240688b23194214743f3815302b2594c5ef40d381a61e04430877d0f4e1ddc890801b00920344076872722b6329ca3a8bdf1a3a50a4a1586d50ce230fc11e849b1cca038c14b8c1082132f745eb8df517bd03b69c9801a81a7012406895150786338400d85730e520124068877b0eea1ddc89280b5164604ac19f80d30b22594ca0d85b081a72f7c05a8b2300361ca47209393194102f63c088610092456c068401b8036121405a824b009203440a2950f0259006e00d80b5049601240688725029e543c0a28ce7003602d41258725029e0124068950f028e05141318cd9056d006e020804901a2051c66e82b7003a053c00d80ed027d02d6a8e80b50e521c9c9db80bd01a503a61e0810c81a7012406889cf19362f5c173830318b102f605e80e30092034467880d31a6a013461f40bd809205cc06840b5809203440a48e5b19e2053a024c001017a012405a8c7c817b012405a84e7025102d624c80b48093012405ac00104ea139c15b805702910126074810900924fc405a404990aa012427380bd22424494b1194ed1a3a054c36a812682130124273810917be015c64d40b59ad24ffc62c4049816a0124084c001016a1c9c075cc7701d6015c5e540e981c6) (ReplayFast.packedGroup 6 0x4750417d893601e400386f102fa32f479c417d844a04ba0bdc267025d05be22f80dc82cf18dc2f585ef003a126c2f686390b6e059c13b816f044a32f20b7cfb705da42b477580012135059e31b85eb0bde00740b3837106e618e41338875064d04be1ba8371025d059e1ba837100ce099c0b38cbd025f04bc15841679f163eda061c6370e5a03dc24d81750c7200742f785ed0bd616dc2dd845f09ae02ec36f81670802351401384df09c605bc17680c310ea3ea20b7c16f1f7a4acc7594167803a17bc2f5816682f33a0417f40f78bd217ac31b80f682eb17a42f5863702ea03de39580f70e6505d631b81750e5a126c31b808082eb126c00e85ef0bd20404078c00701e104be243812e82df35140008fba829f0b84020411580ea00ba07ec28d20b900a6014878f266d030e8048ec50002407a029c1a50012470201fc03f01da0004868403f9e0a034c77d401f81c643a200ec0530186007400f82650bd2120401f82a50542421a01fc01d0906099424082b3007e0ccc2f586370c7218a408a817901fa12941ad8355044602c453b8175150904560ca849b14f9014e08a85ef0c6e18e40298fc9016b16bc05a4115807e007c2f78639022a00041468fbe822b007c13785ef051a3aca06ac48121f9030e00e80c30906007c2f7828d1e95030e24185e91ea500fe00f85ef0bda17a4803828d1f75007600e85ed007e400200ec5ed003a00fc1378eba803b18e407680c30bda00fc2df86370c72007431b872b018717a42f6803f21be00fc2f785ed20be014e146801e807f014c061803f0c72038c00f85ef0bd2419414690ee818718dc2d780c280a718e401f80e30002007c13785ef0bd2053c1469060807f007c13785ef0bd200fc765828d1e0100fe31c80d301aa007c13785ef0bd218dc31c803f1d9e3b340d68115199a2704020853b0d16130c8fd847b1da100fe00f826f0bd218dc31c828d05161c046d58f091d3e014c01f849b0b1e501206ac01f04de17bc2f485eb0c7205ec06a816f051a3c520bdcea9051a3aaa06ac0d5003e099413785ef0bd208bc7658ed91e02022c3c6913909fe04ec781848704363a8a09dc68b0c920a8c306867881ab18e4069826504de18dc1178179094a04ec045878d227203549228eda827709bc2f78ecd022b16bc76a40d584ca09bc11785af248a3b7a00fc6370c72007c029c1790949007e31c85ed0bde09bc00f848300a616bc0a1405380a600ae09d909e803f17a431b802b003e126c0408fe6803f099413785ed0bd218dc31c80b5003d007600e84a48057099413785ed0bd218dc31c802b0e66007e0a180150902035400f402b805616bc7f7402b8bde3edc132826f0bda17a42f586390baa08bc02990ad20ea42a477290970056038c84f8f5d022a120485540fd8c6e18e425285730906099424086390c6e05e407e85ef0bda17a42f585d5045e05f40bf817b056617bc2f48cbd00a603ea0bfc48304ca120415986390c6e01d42c7817904de17a44178cbd000e03340bf8d8d071905fe0c2846b1e4105f623c8481090601d42c781c102fa13cc41884b929e207520bec2b3197a3edc0298f5d215a41d48558115215105ee5fd845f106105e61a5817901aa126c241826509020acc0fe801682f303540bc849b0c6e0c420bcc26f0bda17a431c815c829f053c78080d31e1105ce081817282eb040c2b681738d8a12c20b7d06301c63b4a0b4c3c10065059eafe911c82cb16bc09340f98a6203e20b0d0d7219e03b477c415f8db64f349cf86f481d7057c0b080eb01de3c220b0cf0101a243920afcf0f21e603b4875415d9d86401c071901282b73b2480680e32031056678b90ef01c6437a0abc1551e123bdc0848f0e82ab055486a80d121b50556086800121e505460a88f011e12034c77b4151829e435407690cc829f000407190e4829b3afc0758ebc8263403481180011d91045e08b8040805b57a413e802d0f89045e18885b906d242d2016c3a5037a1de4894836f278e1d448a0802d022e04c435f82d2829702f407986fa8293337400a40998b720c4485a405f80be012404c81eb03c1026602f80990416084414e8149057a0b1c0c783f503ed052602f814780924a9a04cc05f04220ce402f8211002a007417180990419017e024805f031e044e026801480bf052402f81f705c6051416f836280bf0d3c0a381450786017c88e820a80bf010415f82e30cae0a741de831305be017c84785c90226253a0a4d11b0415051e66c8014828b127400a4143a13a42940718eee827f03ec07688ae82773b940719096826703b40698ee0825f0dc4935412daad6540a095c093087d04a60f48153075d046e78881091df504467868f1101d63c1207fc00d0175010e1a98225290a03fc30b861504c1005e00b8042803f0acc85a8d07003d014e7db8111023609bc132812900a603b4000812b212a17ac9a090a50d5a4ce42e091cb115d014e76b8ee31dda014c3718ee11dde3bac2f693410d5a4ce474e85c10522472c77441299f6e09040948ee31dd2034c770934105223a72094c61701da000484a92130d5a429208dc1030252046c076889b214904ae85086e321450446081811124b204a408d800111364272094c0190161046e44d8eee822b07bc30680590c921e5c3ce861125e9044608183530161030e1a78732816b)))) (q (q (ReplayFast.packedGroup 6 0x21e0439097021a3b92043c0d102123b82027c6db009d017e29a80148093126c00a40419b0201049d28eb08083064c0c68f6e807714a400a4017817a023200ac017028a010400a8049062216e481284970179005e00b861b028a00ec021c645002218f201dc497002900ae01580b90266425200bc14500921cac021803b002e051400a801104de028431e8077010d00ee01d8145013d010e01d8145013a010201dc145028100761e1911f25d1005e01d80430182005c1a781450082012410981ed016a19546b480490426051411c95171c3d005e060803b0086007402f80170c52012406380c9069e084a064c1450082195c0c840c7828a0afc0204017809208b41aa801681830074063409d86d23fba00ec14500820054024801d022604141658146803b00ec00e81450082195c81a814500921caa00ec629028a01040a480490ca217a404e822b01820bf4332801d0d36193ca2140c186fa005204ec5e9028a012434d80c90ccd010e021809d04e203040a2804929265344064c64f0c65030606080c7828a01041b49330813b02d4021c14500924f0c0a28049062200541ac809d022e42d4187801d092e010a060c14502c502e6015813300023b8a05ac14500921ecc969403b828a0124395803a813f00747f7409d809216e418890c4800b20c400292428133067c096409387f200b2026c7d5009a14c40b8811f0956544cb1f857301ea11e403a8503038e008405594ad026901be12780d8809b024c03e8049009a01bc04e849d0e62007404c404d812601f40b883c3009a0052037c06f29d5024e296809302e201d425580f50b2606cc05581c708d212f4098409382e212aca8980f50dba06e41a8872f023206cc0e380aa8113034400090dc80ff046c786404d8112027402680b525d1012e03b804b0c7901f61a9801880ef1914008916e80d7018406080d880c30e94016856f0caa37d442a885d22421d340358d6300ee51d40308a5300fa2944316869080fb0894097954480c300b41d28df510ba1e9c0304077900602ea035c06b0ce619c401683a51bea216c3a5856f0392005403e947514a6446c2498a55017a0234058835102e201fc03b8a50811b0cfc0b9407d8176005488d807d01620234b2981eb02a6027a046ca550d8a024203ed11b017600b432a8687002a4edc52a86db0d8a001c2dc80e5006a031c7a3406b81d200b607b8a8b02520f3c07b8a8b005a2ac403e806b019101f603e8a47022a296c1cb801501265242016c07d148e045452d83b9079e03dc54580f900d60d0c53683f5005a29f203ec0f715160054a2580b1022a296c1a2807d0f86575a03ec0f715160054a2580b1068a03e455886ff022a296c16a94a10176162c1d681c1224a4484a76948f27ca50a40a980e10daa19c404680fd047e1a9c254828103020dfc09c807d25fa02e207ec11514b64484a1486710b164f9436a9125291e0384a76815301ee2a2c00a944b01620d1407c8ab1294202ec53e895507ee0364391812281f3045452d812b002903de00a811514b603dc07e8a9681ef03dc0588125148e0f0ca8780f91561049607b80b1067e045452d8015273204941e0878701760f0c2c684ab01f22ac406180d90a52350442a870681ef045452d80150a6e50cc52380f7017637ac2258ab081ef03dc00a4115a8ea02ec09b8a8b027602c400a8115152e594c0a98ae7075e2ac209bc1150253446c54b4115802a04dc1e58115156251d405d801509ea26b45234115a8ea02ec08a8a8b002a164409d80b1079604a209dd3b70029045600a8115026f4edc0584115822a35a45234115935a09fa080cfb109c643c207ec0932ac103e61d59637002903de294858d02e20d44b1f84cb036a06e403486230156111c0e3811481871274060c499002902d61b98284809f161c1dd911927c900d604085b9206500a620c8014803b07cc02040118022007405780b50c7201d400885ef0bda17a42f5822f0052437c887906f006a4cdc3c6879322721d5c0278f690906121c0ac90ef221a099c85a93052111013e86f822f216a013c0ac90ef04ce42243098d88809f36ac117848108f2443402c908904ce20cc78b800126da03e487d4029816a00442f785ed0bd618dc31c85b7045e00a402780c1018642940a1878d04ce44e49229078818300442f78d32809f00442f685ef009d00a611784830902030413388330052013e84e828d20bd00a623c848100ea053c07b868b222241c478c8f6b1d26000402790fd005203e6278825a81ef3edc0618eef006a1e4c0008757215e1dac3018fae818308bc68380c101ee4124146907881ef03dc07c860d043903e685b821b1ed503de3cb8799233649fc061828d027641c2061cfb72c8e42e2060d07d213a3d84870813b106e016205ac011003a17bc2f490c501fa424a03cc47f2c11004607b80c107da03042f480791b5618e403a801d0bde17ac0bc80c10786030400e83e1093616bc2f585e900f218e400e85ed06e6004405a801d0bd217ac2db85bb0dbe04da008c4d70022117c937883102a1030603c801d0bda17a42f586370e6616bc0b78136816b03e40b88267064d01e631b8639016a17a42f5863702ea03dc24d80c3016e04040608727000e059c03c817d02f632f479d86f11e7105f60b3849b00f2001c2f685eb0c6e18e40be8f431e7e) (ReplayFast.packedGroup 6 0x2b2002c02f000600f407080e50882001402c92430029000e00180e1003a000c07080b10186004c816802b02b5004e001801301ca144c03a8629004600fc67b838c80470434089401d898e02c4009c10f1f59000e7d6801d00ca000c0098f0d21ea008c87a80ef21d239f403a807f0195008e78680ef21d239f402480750906188c0378f65016220cc20f8481210243f430382a70085004e001801d1f5a004c08880d101da43b2009c02300ca01d4037807f233a20cc03c80df0082034476a8f1b00263ab2020d10920da004c7cb402399ee03447424003803a019402080470206019406180491e1a43d407790e901b233bc001868901a9007600e80c30092014402980bb004601dc88040538186048a028c01d018601247d684e1024602ea00ec0c3009203dc09180bb00ee0072021c05101362fec7a280b301ce1d8496840278182201a011c4e509be3eca00ac02f0086012404f80bb002a014c01e8023297a03740134043824e027c00d40358d8a45d49c78090804b01245494021816a010a00cc19f001d0056764902d01de4062007c0b5002a003c419832f00fa0cb200ac0c3002a01dc02480e10a1a01ec05d40158032038400a86b1081603842fb807d0c8d007608090e880330384017400781c2018c010804901fe006406180af017202ec00e80d9005a16e40038081004a3c9c85482bf1051009605a80f2803b07ac01a83c5004200641f083750562018c934801d033e009494d40358042012400c94e900c602bc05d80b901fe030c2dc8081044a4be40358035014a0912035ca5114ea28f46f58a66804301ac063835125d206ec0dc8cc106f2011c08e816d04620082035c06b00c6025405a883306a206e4282801c806b16e4003803501f61bac062406b80d6018c024836080d7030c05a807680cf12ac0924063801e018a00cc35b0031018e1a8823480bb0264760901b01da404202cc03b012d01560678a42804b12b435b811a80470d747d64005807a018a001c0050046000c075809f220e03bc8774003800600140ae400994c601ac51d4003800600140119341233a04fa001c0e1098e17b46d594bd019a061400180670076002418c847d107d008e002802301d63c247808049004a185c0544025a06603f426f80ba8047027c78b4005800a03dc1fe8157004a36ac674802301ca11e425c805c8047023403980cd00e2060c0114025821a4092002c025000a39fc72385ed034d00160128dab08f2016408b8dab00fe46742418481106600140c5807900a9016606180250056436a02ad06b1ece440c84191051f2a016489d808a804b36ac0128ef719d2015478a807f818e11e425d405580aa1bb47844079818e11e425e405580aa13e4263805d830a033202ac62910663b746748dab233a131c767818b1d56030426284b5018e122c78a85631d4a022c244878d00aa3c4a012cdab00ba009406084b500e3031c23c84b2804b017401280d11ce636ac0638479097a0ae2012c0d10c52033402480711066090c83f848309023d8c05890f701fe36f43cd8757004a001c7a0407181a203347398dab00df03a406084ab066901763148155013e437a015c6190085007e015801f00020172033c0c101ca12d4259405d82a21a2c02e406580fe022487a810d21b100fe01f90ed21a20434782405d810a0584069808e807f00fc06b80ef1df500fe78880e321b9007e01f90d9003e3c3202bc3bb0065000604f80008047048404e400180021aac02b40018d56008c0248000804702e42dc40018d561cb437986ab0002474c9c0805d00ca17cc3878119004607ac1a9800880474e0437986ab00461c3c2f9811919e601740339609197a429c77280ef213d019e355881e804717cc396870f0232008a032d3810de6019a02bc09f19e6207c2dc870f00ae03e436f806480030124000402381e602ea000c64500f2027c01180010b7202e40374001810e426485380011dcd008e0118079013e194403a85f300e216e433487110c9e4e0402e806702d6496a04ec48308fe212a011c0b100f2191404f80231d82406c0c980a327023dea011c049004501e602486f3013a027c03a80a710ea02ac2ae80c900f219743d940c98de6191400a40ab814e21d404f80ad003248ec04e94ac814f02b400c86f30c8a027c0da943d00d2049a051d01b0002401204cc14d01a203bc807409781d20304053408f81c63c2a042d0e702c20004781402f818e0304050400f805e02640518097010a133c0cf800e805f026407880a3011e032407484ab023e067c05580750996071c311802e81e30324255811f033e1a3a062c5b901e10266062809881ef1864054c0c30085026607480c90092030425587bd295a047c04c80a8818b03a406480490f7a4bea007c0f701f212ac06480e9018a26340558075001e0462092c0e9008601dc3f04123808601dc3ac401582ca005204dc09b0029047e9638014819b033400a402f805e005208dc34100290216042801482330f3400a4117876e005208acae70029044e2e38014821316d400a405b80b60052082c52f002903f6336801481f3117c00a40f7a25a005207ac223002903a62c6801481cb169c00a40e18a6e0052064c5310029031e2c78014818315cc00a40b98e4e005205ac493002902862d88014813f16bc00a409d8b5a0052046c5ab0029)) (q (ReplayFast.packedGroup 5 0x2ec00380b1005a15b401a94a114a9001601d8049018601d400080070162036408180bd0182007402c8e6f004e11fc02e40018186012400280bb000202c406c84ab007602d40928019017a406a002c00b000a002408380db001e4aaa005c0c3009200b4002800b148615bc00080b10a3a0364543806d027a295c0f58a79077e0032005c0c3009200140048107000202c406c83b11ad201b40058013001b005401940098092001400080b1005a15b4004803502ee290a004c0c30092161c00080b1000a00b406c83b3074a2154acf912514f239040f58a568003030c0248005005a0364004800d1486005c00081072a320eca000c0c3018e012400b802d000a00240068a430ade038406c804501421b6c05a800101e602f49e6815f10ce21a435e87790e964c7405b814b07222a1c177801103a1005ea298012801301240154003809200b4004856f000e02c405c8017016a000c0818153021602fc52a4017801202d402480b9005a000c0a994ed2b821e12004c0c30092002400380b101b2293c51d80b901ea0eaca5086bd01760f0c00b8845016a040c05e918b0df9005e2c583c1224a4484a76871f02a61b5408280028013030c0248007016200b406c870500c215b40048a41016a005a004c0490e0a002413187792252024a00dc0490a3a00b45278a9314c615bc19f813c803302d408140058186012401780b101b2001402f803b017a006405d40058092030c06c8005002b02d405e4005809200bc05880050176147400a901a80330d1402b401581860084024802f0162001405d851d0b8616dc2e0801b0c3218540118037003202d400a40198186012400c80d9006209ac00f926501f500de01780b10a3a0d147fa4023818e030400780a08037030c024801b01b202d405e8049018600b406c802f0162001405d851d0cb243ca00dc0c3009200bc05880050176147406c80b5017a000487a4005879e001401780b50092030c25580b101b202f408181250e5a43d2002c049018612ac01780b1068a036437f80b5017a040c01181251cde006c18f8004805f030c02480d9072a0b2c027802b809a02ea011c0c3017a040c09290bc800b001402d401d8186019a00dc03b006d00660618082802b030c3224013878201241dd8a568023012402a802c801f02d40004005818211fc07e4003801e00440248005000600540098183003601a443d8fef1f920a2c79740158306004402480050006005401c867d0035005600a8fac802301240018fad0022003c0c180ad04de0052007c003001e02c2008c00300920064056826f0022030c02540159ffe061c7c1400580920012009c07d04d2) (q (ReplayFast.packedGroup 2 0xc0638001000a042405c8994800b012406180050176000406c80bd0012446c06180490002001c058802d01b2002c030856d006a2902005c0490002001c058801b004a0cfc01983bf03d62a12004c0c30092036405e80050176000400380b109ce00a4004802514c60cfc0b440098092000400284e70052) (ReplayFast.packedGroup 0 0x2d40008005022a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34385 : (runProg 6 (evenMask 217) (s34385,get4 s34385 0) p34385).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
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
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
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
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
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
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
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
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h60 h63 h64 h80 h88 h91 h102 h103 h104 h106 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s34385 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3733,(R (R Z7444 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R u22 Z894 22),Z4675,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1735,Z5347,Z1735,Z1735⟩,⟨(R u49 Z2576 49),(R Z6452 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z164 u8 8),(R Z3984 u8 8),(R Z7617 u64 64),(R Z164 u8 8)⟩,⟨(R u93 Z1083 93),(R Z4821 u8 8),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u104 (R u103 Z2009 103) 104),(R Z5719 u102 102),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u103 Z2829 103),Z6658,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u103 Z344 103),Z4151,(R Z7832 u64 64),(R u103 Z344 103)⟩,⟨Z1348,Z4977,Z1348,Z1348⟩,⟨Z2231,(R (R Z6042 u16 16) u80 80),Z2231,Z2231⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6851,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z560,Z4407,Z560,Z560⟩,⟨(R u93 Z1492 93),Z5146,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2383 45),Z6284,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3458,(R (R Z7200 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3773,(R (R Z7472 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R Z960 u27 27),Z4716,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1818,Z5410,Z1818,Z1818⟩,⟨(R u113 Z2614 113),Z6494,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z186,(R Z4028 u8 8),(R Z7657 u88 88),Z186⟩,⟨Z1154,(R (R Z4859 u8 8) u102 102),Z1154,Z1154⟩,⟨(R u104 Z2075 104),Z5777,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z2871,Z6728,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z447 65),Z4190,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1401 91),Z5017,(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨Z2260,Z6084,Z2260,Z2260⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R (R Z6934 u16 16) u80 80) u88 88),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z594,Z4452,Z594,Z594⟩,⟨(R u29 (R u22 Z1508 22) 29),Z5195,(R u29 (R u22 Z1508 22) 29),(R u29 (R u22 Z1508 22) 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z6321 u16 16) u80 80),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3512,(R (R Z7298 u16 16) u80 80),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3831,(R Z7489 u88 88),(R u65 Z67 65)⟩,⟨Z998,(R Z4755 u8 8),Z998,Z998⟩,⟨Z1848,(R Z5553 u102 102),Z1848,Z1848⟩,⟨Z2677,Z6544,Z2677,Z2677⟩⟩,⟨⟨Z244,Z4065,Z7718,Z244⟩,⟨Z1206,Z4905,Z1206,Z1206⟩,⟨(R u106 Z2174 106),Z5958,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u60 Z2950 60),(R (R Z6787 u16 16) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u106 Z498 106),Z4247,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1430,Z5063,Z1430,Z1430⟩,⟨(R u45 Z2299 45),Z6142,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3323,Z7017,Z3323,Z3323⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4536,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5237,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2511 113),(R Z6356 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3613,(R (R Z7405 u16 16) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3879,Z7532,(R u1 Z104 1)⟩,⟨Z1019,(R Z4780 u8 8),Z1019,Z1019⟩,⟨Z1868,Z5615,Z1868,Z1868⟩,⟨Z2762,Z6586,Z2762,Z2762⟩⟩,⟨⟨Z300,Z4104,(R Z7765 u64 64),Z300⟩,⟨Z1309,Z4933,Z1309,Z1309⟩,⟨Z2198,Z5994,Z2198,Z2198⟩,⟨(R u60 Z3054 60),(R Z6819 u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z539,Z4300,Z539,Z539⟩,⟨(R u29 Z1470 29),(R Z5106 u102 102),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2326 109),Z6198,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3388,(R Z7136 u64 64),Z3388,Z3388⟩⟩,⟨⟨(R Z748 u16 16),Z4576,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5279 u102 102),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2528 49),(R Z6404 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3651,(R (R (R Z7425 u16 16) u80 80) u88 88),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3741,(R (R Z7450 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z907,Z4685,Z907,Z907⟩,⟨(R u106 Z1758 106),Z5371,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2586 49),(R Z6460 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z172,(R Z3996 u8 8),(R Z7626 u64 64),Z172⟩,⟨(R u22 Z1101 22),(R Z4828 u8 8),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u103 Z2015 103),Z5738,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2841,Z6676,Z2841,Z2841⟩⟩,⟨⟨Z380,(R Z4156 u102 102),(R Z7841 u64 64),Z380⟩,⟨Z1354,Z4985,Z1354,Z1354⟩,⟨Z2237,Z6050,Z2237,Z2237⟩,⟨(R (R Z3181 u61 61) u64 64),Z6864,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z569,Z4428,Z569,Z569⟩,⟨(R u93 Z1496 93),Z5155,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2395 45),(R (R Z6298 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3465,(R Z7232 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3799,(R (R Z7476 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R u91 Z979 91),(R Z4737 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1826,Z5516,Z1826,Z1826⟩,⟨Z2628,Z6508,Z2628,Z2628⟩⟩,⟨⟨Z190,(R Z4032 u8 8),(R Z7668 u88 88),Z190⟩,⟨Z1170,(R Z4866 u8 8),Z1170,Z1170⟩,⟨(R Z2107 u42 42),(R Z5802 u102 102),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u104 Z2878 104),Z6750,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨Z470,Z4210,Z470,Z470⟩,⟨(R u91 Z1408 91),(R Z5025 u102 102),(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u106 Z2269 106),(R Z6098 u64 64),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3310,(R (R Z6940 u16 16) u80 80),Z3310,Z3310⟩⟩,⟨⟨Z605,Z4464,Z605,Z605⟩,⟨(R u93 Z1529 93),Z5202,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u104 Z2469 104),(R (R Z6328 u16 16) u80 80),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3534,(R (R Z7304 u16 16) u80 80),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3860,(R Z7500 u64 64),(R u65 Z71 65)⟩,⟨Z1002,(R Z4762 u8 8),Z1002,Z1002⟩,⟨Z1852,Z5572,Z1852,Z1852⟩,⟨(R u49 Z2682 49),Z6554,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u22 Z264 22),Z4078,Z7734,(R u22 Z264 22)⟩,⟨(R u22 Z1214 22),Z4915,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u106 Z2178 106),(R (R Z5970 u16 16) u80 80),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u106 Z2978 106),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z502,Z4270,Z502,Z502⟩,⟨(R u91 Z1440 91),Z5069,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u109 Z2314 109),Z6156,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3331,(R Z7030 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z671,Z4546,Z671,Z671⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5245,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u113 Z2515 113),Z6366,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3617,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3883,(R Z7551 u64 64),(R u65 Z118 65)⟩,⟨Z1029,(R Z4788 u8 8),Z1029,Z1029⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5623 u102 102),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R Z2783 u86 86) u102 102),Z6594,(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩⟩,⟨⟨Z328,Z4122,(R Z7781 u64 64),Z328⟩,⟨Z1316,Z4942,Z1316,Z1316⟩,⟨Z2211,Z6012,Z2211,Z2211⟩,⟨(R u60 Z3061 60),(R Z6824 u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u91 Z544 91),Z4378,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u29 Z1475 29),Z5113,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2332 45),Z6218,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3417,(R Z7166 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R Z773 u80 80),(R Z4599 u102 102),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5298,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2549 113),Z6414,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3671,(R (R (R Z7430 u16 16) u80 80) u88 88),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3760,(R (R Z7455 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z931 u86 86),Z4693,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R Z1788 u39 39),Z5380,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2590 49),(R Z6472 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z176,(R Z4007 u8 8),(R Z7640 u88 88),Z176⟩,⟨(R u22 Z1114 22),(R Z4834 u8 8),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u103 Z2029 103),Z5745,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R (R Z2861 u40 40) u64 64),Z6696,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4170,(R Z7850 u64 64),(R (R Z400 u80 80) u88 88)⟩,⟨Z1358,(R Z5003 u102 102),Z1358,Z1358⟩,⟨Z2241,Z6058,Z2241,Z2241⟩,⟨Z3199,(R Z6873 u64 64),Z3199,Z3199⟩⟩,⟨⟨Z579,(R Z4434 u102 102),Z579,Z579⟩,⟨Z1500,(R Z5163 u102 102),Z1500,Z1500⟩,⟨(R u109 Z2412 109),(R (R Z6306 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3493,Z7246,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3821,(R (R Z7480 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z990,(R (R Z4742 u8 8) u102 102),Z990,Z990⟩,⟨Z1833,Z5536,Z1833,Z1833⟩,⟨(R u60 Z2648 60),Z6518,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z194,(R Z4042 u8 8),(R Z7673 u88 88),Z194⟩,⟨(R Z1196 u88 88),(R (R Z4874 u8 8) u102 102),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2121 109),(R Z5809 u102 102),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2895 49),(R Z6778 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z483 u42 42),Z4216,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u91 Z1412 91),Z5045,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨Z2275,Z6118,Z2275,Z2275⟩,⟨(R Z3314 u127 127),Z6948,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4518 u102 102),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1536 93),Z5222,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R Z2484 u80 80),(R (R Z6336 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3555,(R Z7369 u64 64),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3866,(R Z7507 u88 88),(R u1 Z90 1)⟩,⟨Z1006,(R Z4768 u8 8),Z1006,Z1006⟩,⟨(R u104 Z1856 104),Z5579,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2734,Z6564,Z2734,Z2734⟩⟩,⟨⟨Z275,(R Z4085 u102 102),(R Z7740 u64 64),Z275⟩,⟨Z1254,Z4921,Z1254,Z1254⟩,⟨(R u106 Z2183 106),Z5978,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u106 Z2991 106),Z6802,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z506,(R Z4278 u102 102),Z506,Z506⟩,⟨(R u91 Z1445 91),Z5078,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u109 Z2318 109),(R (R Z6173 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3339,(R (R Z7075 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z696,(R Z4555 u102 102),Z696,Z696⟩,⟨Z1611,Z5263,Z1611,Z1611⟩,⟨(R u113 Z2519 113),Z6384,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3632,(R (R Z7417 u16 16) u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3974 u8 8),(R Z7563 u64 64),(R u65 Z128 65)⟩,⟨(R Z1036 u88 88),(R Z4794 u8 8),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1947 u40 40),Z5643,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2787,Z6632,Z2787,Z2787⟩⟩,⟨⟨(R u103 Z333 103),Z4135,(R Z7796 u64 64),(R u103 Z333 103)⟩,⟨Z1327,Z4950,Z1327,Z1327⟩,⟨Z2217,Z6020,Z2217,Z2217⟩,⟨(R u60 Z3068 60),Z6839,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4387 u102 102),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u93 Z1484 93),Z5122,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2339 45),Z6242,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3427,(R (R Z7188 u16 16) u80 80),Z3427,Z3427⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4604 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5305,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2553 113),Z6428,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3679,(R (R Z7434 u16 16) u80 80),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3764,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z29 65)⟩,⟨Z936,Z4702,Z936,Z936⟩,⟨Z1800,(R Z5388 u102 102),Z1800,Z1800⟩,⟨(R u113 Z2604 113),(R Z6484 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z182,(R (R Z4015 u8 8) u102 102),(R Z7646 u88 88),Z182⟩,⟨(R u22 Z1119 22),(R Z4853 u8 8),(R u22 Z1119 22),(R u22 Z1119 22)⟩,⟨(R u104 (R u103 Z2064 103) 104),(R Z5757 u102 102),(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨(R (R Z2866 u40 40) u64 64),(R Z6708 u64 64),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z420 1),Z4176,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u91 Z1392 91),Z5010,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u60 Z2250 60),Z6068,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3209,(R Z6880 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R Z586 u16 16),Z4447,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1504 29),Z5183,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2435,(R (R Z6312 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3501,(R Z7286 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3826,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z63 65)⟩,⟨Z994,(R Z4749 u8 8),Z994,Z994⟩,⟨Z1842,Z5545,Z1842,Z1842⟩,⟨Z2670,(R Z6532 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z227 65),Z4051,(R (R Z7686 u64 64) u88 88),(R u65 Z227 65)⟩,⟨Z1200,(R Z4894 u8 8),Z1200,Z1200⟩,⟨(R u106 Z2166 106),Z5858,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u113 Z2933 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z491,Z4232,Z491,Z491⟩,⟨(R u60 Z1426 60),Z5057,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u106 Z2283 106),Z6130,(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨Z3318,(R Z6975 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R Z616 u80 80),Z4531,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1556 29),Z5229,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2507 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3566,(R (R Z7400 u16 16) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3875,Z7517,(R u1 Z100 1)⟩,⟨Z1011,(R Z4774 u8 8),Z1011,Z1011⟩,⟨(R u104 Z1861 104),(R Z5608 u102 102),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u22 Z2750 22),Z6576,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4099,(R Z7753 u64 64),(R (R Z296 u86 86) u102 102)⟩,⟨(R u93 Z1287 93),Z4927,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u106 Z2187 106),Z5986,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u63 (R u60 Z3004 60) 63),Z6809,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z519,Z4294,Z519,Z519⟩,⟨Z1453,Z5084,Z1453,Z1453⟩,⟨(R u109 Z2322 109),(R Z6188 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3359,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R Z721 u80 80),Z4569,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5271,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2524 49),Z6392,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3642,(R (R Z7421 u16 16) u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z141,(R Z3979 u8 8),(R (R Z7577 u64 64) u88 88),Z141⟩,⟨(R Z1041 u88 88),(R Z4815 u8 8),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u104 (R u103 Z2004 103) 104),Z5711,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R Z2810 u39 39),Z6644,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z340,Z4146,Z7824,Z340⟩,⟨Z1333,(R Z4970 u102 102),Z1333,Z1333⟩,⟨Z2224,(R Z6028 u64 64),Z2224,Z2224⟩,⟨(R (R u60 Z3075 60) u64 64),Z6844,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u91 Z555 91),Z4403,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u93 Z1488 93),(R Z5139 u102 102),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6258,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3452,(R (R Z7195 u16 16) u80 80),Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4613 u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5335,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2557 113),Z6440,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3719,(R (R Z7439 u16 16) u80 80),Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3735,(R (R Z7446 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R u22 Z900 22),Z4676,(R u22 Z900 22),(R u22 Z900 22)⟩,⟨(R Z1736 u42 42),Z5363,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2577 49),(R Z6454 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z165,(R Z3986 u8 8),Z7618,Z165⟩,⟨(R Z1091 u86 86),(R Z4822 u8 8),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨(R u104 (R u103 Z2010 103) 104),(R Z5720 u102 102),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R u103 Z2832 103),Z6660,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u103 Z345 103),Z4152,Z7833,(R u103 Z345 103)⟩,⟨Z1349,Z4980,Z1349,Z1349⟩,⟨Z2232,(R (R Z6044 u16 16) u80 80),Z2232,Z2232⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6852,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z565,Z4414,Z565,Z565⟩,⟨(R u93 Z1493 93),(R Z5148 u102 102),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z6293 u16 16) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3460,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z35,Z3774,(R (R (R Z7473 u16 16) u64 64) u80 80),Z35⟩,⟨(R Z962 u27 27),(R Z4733 u8 8),(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z1820,Z5413,Z1820,Z1820⟩,⟨(R u113 Z2615 113),Z6496,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z187,(R Z4029 u8 8),(R Z7658 u88 88),Z187⟩,⟨Z1155,(R Z4862 u8 8),Z1155,Z1155⟩,⟨(R u104 Z2076 104),Z5779,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u104 Z2872 104),Z6739,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨Z455,Z4202,Z455,Z455⟩,⟨(R u91 Z1404 91),Z5019,(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨(R u60 Z2261 60),Z6086,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3304,(R (R Z6936 u16 16) u80 80),Z3304,Z3304⟩⟩,⟨⟨Z599,Z4454,Z599,Z599⟩,⟨(R u29 (R u22 Z1509 22) 29),Z5197,(R u29 (R u22 Z1509 22) 29),(R u29 (R u22 Z1509 22) 29)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z6322 u16 16) u80 80),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3527,(R (R Z7300 u16 16) u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,Z7490,(R u65 Z68 65)⟩,⟨Z999,(R Z4757 u8 8),Z999,Z999⟩,⟨(R u104 Z1849 104),(R Z5554 u102 102),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R Z2678 u124 124),Z6546,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z247,Z4066,Z7724,Z247⟩,⟨Z1208,Z4907,Z1208,Z1208⟩,⟨(R u106 Z2175 106),Z5960,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u60 Z2957 60),(R (R Z6788 u16 16) u80 80),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z499,Z4248,Z499,Z499⟩,⟨(R u60 Z1431 60),(R Z5064 u102 102),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2303 45),Z6146,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3325,Z7019,Z3325,Z3325⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4537,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R Z5238 u102 102),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u113 Z2512 113),Z6358,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3614,(R (R Z7406 u16 16) u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3880,Z7536,(R u65 Z115 65)⟩,⟨Z1023,(R Z4782 u8 8),Z1023,Z1023⟩,⟨Z1871,(R Z5619 u102 102),Z1871,Z1871⟩,⟨Z2771,Z6588,Z2771,Z2771⟩⟩,⟨⟨Z314,Z4114,Z7776,Z314⟩,⟨Z1310,Z4935,Z1310,Z1310⟩,⟨Z2199,Z5996,Z2199,Z2199⟩,⟨(R u60 Z3055 60),(R Z6820 u88 88),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u91 Z541 91),Z4306,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u29 Z1471 29),Z5109,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2328 109),Z6200,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3390,Z7153,Z3390,Z3390⟩⟩,⟨⟨Z750,Z4583,Z750,Z750⟩,⟨(R Z1654 u88 88),(R Z5280 u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2530 49),Z6408,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3652,(R (R (R Z7427 u16 16) u80 80) u88 88),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R (R Z7451 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z923,Z4686,Z923,Z923⟩,⟨(R Z1761 u102 102),Z5376,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2587 49),(R Z6466 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z173,(R Z3998 u8 8),(R Z7636 u88 88),Z173⟩,⟨(R u22 Z1107 22),(R (R Z4829 u8 8) u102 102),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u103 Z2016 103),Z5739,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2844,Z6680,Z2844,Z2844⟩⟩,⟨⟨(R u104 Z383 104),Z4166,(R Z7842 u64 64),(R u104 Z383 104)⟩,⟨Z1355,Z4986,Z1355,Z1355⟩,⟨Z2238,Z6052,Z2238,Z2238⟩,⟨(R (R Z3182 u61 61) u64 64),Z6865,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z573,Z4430,Z573,Z573⟩,⟨(R u93 Z1497 93),(R Z5159 u102 102),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z6300 u16 16) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3467,(R Z7235 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3800,(R (R Z7477 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u91 Z980 91),(R Z4738 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1827,Z5517,Z1827,Z1827⟩,⟨(R u60 Z2645 60),Z6510,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z191,(R Z4034 u8 8),(R Z7669 u88 88),Z191⟩,⟨Z1172,(R (R Z4870 u8 8) u102 102),Z1172,Z1172⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z5803 u102 102),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u104 Z2880 104),Z6759,(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨Z471,Z4211,Z471,Z471⟩,⟨(R u91 Z1409 91),(R Z5027 u102 102),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u106 Z2270 106),Z6106,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R Z3311 u124 124) u127 127),(R (R Z6941 u16 16) u80 80),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨Z606,Z4515,Z606,Z606⟩,⟨(R u93 Z1530 93),Z5203,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u104 Z2472 104),(R (R Z6330 u16 16) u80 80),(R u104 Z2472 104),(R u104 Z2472 104)⟩,⟨Z3536,(R (R Z7305 u16 16) u80 80),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z87,Z3861,(R Z7501 u88 88),Z87⟩,⟨Z1003,(R Z4763 u8 8),Z1003,Z1003⟩,⟨Z1853,Z5573,Z1853,Z1853⟩,⟨(R u113 Z2708 113),Z6558,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z265,Z4080,Z7735,Z265⟩,⟨(R u22 Z1216 22),Z4916,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u106 Z2179 106),(R (R Z5972 u16 16) u80 80),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2979,Z6797,Z2979,Z2979⟩⟩,⟨⟨(R u106 Z503 106),Z4273,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u91 Z1441 91),Z5071,(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R u109 Z2315 109),Z6160,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3333,(R (R Z7068 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R Z692 u16 16),Z4547,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 (R u91 Z1591 91) 93),Z5258,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u113 Z2516 113),Z6368,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3618,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3884,Z7552,(R u65 Z125 65)⟩,⟨Z1030,(R Z4789 u8 8),Z1030,Z1030⟩,⟨Z1943,Z5638,Z1943,Z1943⟩,⟨(R (R Z2784 u86 86) u102 102),Z6596,(R (R Z2784 u86 86) u102 102),(R (R Z2784 u86 86) u102 102)⟩⟩,⟨⟨Z329,Z4123,Z7782,Z329⟩,⟨Z1321,(R Z4943 u102 102),Z1321,Z1321⟩,⟨Z2212,Z6014,Z2212,Z2212⟩,⟨(R u60 Z3062 60),(R Z6826 u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z545,Z4384,Z545,Z545⟩,⟨(R u29 Z1477 29),Z5117,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2333 45),Z6228,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3418,(R Z7169 u64 64),Z3418,Z3418⟩⟩,⟨⟨(R Z774 u80 80),(R Z4600 u102 102),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5299,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2550 113),Z6416,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3672,(R (R (R Z7431 u16 16) u80 80) u88 88),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3761,(R (R Z7456 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z932 u86 86),Z4694,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1789,(R Z5384 u102 102),Z1789,Z1789⟩,⟨(R u49 Z2591 49),(R Z6476 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z177,(R Z4008 u8 8),(R (R Z7642 u64 64) u88 88),Z177⟩,⟨(R u22 Z1116 22),(R Z4836 u8 8),(R u22 Z1116 22),(R u22 Z1116 22)⟩,⟨(R u104 (R u103 Z2061 103) 104),Z5748,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R Z2862 u64 64),(R Z6698 u64 64),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z406,Z4171,(R Z7852 u64 64),Z406⟩,⟨Z1359,Z5006,Z1359,Z1359⟩,⟨Z2242,Z6060,Z2242,Z2242⟩,⟨Z3206,Z6874,Z3206,Z3206⟩⟩,⟨⟨Z580,(R Z4435 u102 102),Z580,Z580⟩,⟨(R u29 Z1501 29),Z5178,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6308 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3495,(R Z7277 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R (R Z7481 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z991,(R Z4745 u8 8),Z991,Z991⟩,⟨Z1834,Z5537,Z1834,Z1834⟩,⟨Z2651,Z6520,Z2651,Z2651⟩⟩,⟨⟨(R u1 Z195 1),(R Z4043 u8 8),(R (R Z7677 u64 64) u88 88),(R u1 Z195 1)⟩,⟨(R Z1197 u88 88),(R Z4889 u8 8),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2122 109),(R Z5812 u102 102),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2907 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z486,(R Z4219 u102 102),Z486,Z486⟩,⟨Z1413,Z5047,Z1413,Z1413⟩,⟨Z2277,Z6120,Z2277,Z2277⟩,⟨(R (R Z3315 u124 124) u127 127),Z6952,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4519 u102 102),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1552 u86 86),Z5224,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u49 Z2490 49),(R (R Z6340 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3559,(R Z7382 u64 64),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,(R Z7509 u88 88),(R u1 Z91 1)⟩,⟨Z1007,(R Z4770 u8 8),Z1007,Z1007⟩,⟨(R u104 Z1857 104),(R Z5599 u102 102),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u22 Z2743 22),(R Z6566 u64 64),(R u22 Z2743 22),(R u22 Z2743 22)⟩⟩,⟨⟨Z284,(R Z4086 u102 102),Z7748,Z284⟩,⟨(R Z1278 u27 27),Z4923,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u106 Z2184 106),Z5980,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R Z2994 u124 124),Z6803,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z512,(R Z4280 u102 102),Z512,Z512⟩,⟨(R u91 Z1447 91),(R Z5079 u102 102),(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u109 Z2319 109),(R (R Z6174 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3351,(R (R Z7077 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R Z718 u80 80),(R Z4556 u102 102),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1627 u16 16),Z5264,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2521 113),Z6386,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3633,(R (R Z7418 u16 16) u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3975 u8 8),(R Z7567 u88 88),(R u65 Z129 65)⟩,⟨(R Z1037 u88 88),(R Z4795 u8 8),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1948 u40 40),Z5645,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u63 Z2796 63),Z6636,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z334,Z4138,Z7818,Z334⟩,⟨Z1328,Z4966,Z1328,Z1328⟩,⟨Z2220,Z6022,Z2220,Z2220⟩,⟨(R u60 Z3072 60),Z6841,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u91 Z550 91),Z4397,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u93 Z1485 93),Z5123,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z6246 u88 88),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3432,(R (R Z7189 u16 16) u80 80),Z3432,Z3432⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4606 u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5308,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2554 113),Z6432,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3706,(R (R Z7435 u16 16) u80 80),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3765,(R (R Z7468 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R Z957 u27 27),Z4703,(R Z957 u27 27),(R Z957 u27 27)⟩,⟨(R u103 Z1808 103),Z5403,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2605 113),(R Z6488 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z183,(R (R Z4016 u8 8) u102 102),(R Z7649 u88 88),Z183⟩,⟨(R u22 Z1120 22),(R Z4854 u8 8),(R u22 Z1120 22),(R u22 Z1120 22)⟩,⟨(R u104 (R u103 Z2065 103) 104),(R Z5759 u102 102),(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨Z2867,(R Z6712 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u1 Z421 1),Z4182,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u91 Z1394 91),(R Z5012 u102 102),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2251,Z6074,Z2251,Z2251⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6882 u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z588 u16 16),Z4448,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 (R u22 Z1505 22) 29),Z5185,(R u29 (R u22 Z1505 22) 29),(R u29 (R u22 Z1505 22) 29)⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z6313 u16 16) u80 80),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3505,(R Z7291 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3827,(R (R Z7486 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z995,(R Z4751 u8 8),Z995,Z995⟩,⟨(R u104 Z1845 104),Z5546,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2673,Z6534,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z232 65),Z4052,(R (R Z7687 u64 64) u88 88),(R u65 Z232 65)⟩,⟨(R u22 Z1202 22),(R Z4896 u8 8),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨(R u106 Z2170 106),Z5864,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2942,(R (R Z6783 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u106 Z492 106),Z4235,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1427,Z5059,Z1427,Z1427⟩,⟨(R Z2293 u124 124),Z6132,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3319,(R Z6979 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R Z617 u80 80),Z4532,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5230,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2508 113),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3589,(R (R Z7401 u16 16) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3876,Z7519,(R u1 Z101 1)⟩,⟨Z1015,(R (R Z4775 u8 8) u102 102),Z1015,Z1015⟩,⟨(R u104 Z1862 104),Z5611,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u22 Z2752 22),Z6578,(R u22 Z2752 22),(R u22 Z2752 22)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4100,Z7754,(R (R Z297 u86 86) u102 102)⟩,⟨(R u93 (R u91 Z1292 91) 93),(R Z4928 u102 102),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨(R u106 Z2188 106),Z5988,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6811,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z525,Z4295,Z525,Z525⟩,⟨Z1456,Z5086,Z1456,Z1456⟩,⟨(R u109 Z2323 109),Z6192,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3382,(R Z7106 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z722,Z4570,Z722,Z722⟩,⟨(R (R Z1631 u16 16) u64 64),Z5272,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2525 49),Z6394,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3644,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z161,(R Z3980 u8 8),Z7582,Z161⟩,⟨Z1042,(R Z4816 u8 8),Z1042,Z1042⟩,⟨(R u104 (R u103 Z2006 103) 104),Z5712,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨Z2817,Z6648,Z2817,Z2817⟩⟩,⟨⟨(R u103 Z341 103),Z4147,(R Z7826 u64 64),(R u103 Z341 103)⟩,⟨Z1341,Z4973,Z1341,Z1341⟩,⟨Z2225,Z6030,Z2225,Z2225⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z6847 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z556,Z4404,Z556,Z556⟩,⟨(R u93 Z1489 93),Z5142,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6266,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3454,(R (R Z7196 u16 16) u80 80),Z3454,Z3454⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4614 u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5336,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2558 113),Z6444,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3722,(R (R Z7441 u16 16) u80 80),Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3737,(R (R Z7447 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u22 Z901 22),Z4677,(R u22 Z901 22),(R u22 Z901 22)⟩,⟨(R Z1737 u42 42),Z5367,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2578 49),(R Z6456 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z166 u8 8),(R Z3994 u8 8),(R Z7622 u64 64),(R Z166 u8 8)⟩,⟨(R u22 Z1096 22),(R Z4824 u8 8),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u104 (R u103 Z2011 103) 104),(R Z5721 u102 102),(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨(R Z2835 u127 127),(R Z6670 u64 64),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4154 u102 102),Z7834,(R u103 Z346 103)⟩,⟨Z1350,Z4981,Z1350,Z1350⟩,⟨Z2235,Z6046,Z2235,Z2235⟩,⟨Z3158,(R Z6855 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z567,Z4415,Z567,Z567⟩,⟨(R u93 Z1494 93),Z5152,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2386 45),(R (R Z6294 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3462,(R Z7203 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3793,(R (R Z7474 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u91 Z967 91),(R Z4734 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1821,(R Z5512 u102 102),Z1821,Z1821⟩,⟨(R u113 Z2616 113),Z6498,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z188,(R Z4030 u8 8),(R (R Z7659 u64 64) u88 88),Z188⟩,⟨Z1158,(R Z4863 u8 8),Z1158,Z1158⟩,⟨(R u104 (R Z2082 u102 102) 104),Z5781,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u104 Z2874 104),Z6743,(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨Z459,Z4203,Z459,Z459⟩,⟨(R u91 Z1406 91),(R Z5023 u102 102),(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R u60 Z2262 60),Z6090,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3305,(R (R Z6937 u16 16) u80 80),Z3305,Z3305⟩⟩,⟨⟨Z600,Z4462,Z600,Z600⟩,⟨(R u29 Z1510 29),Z5198,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R Z6324 u16 16) u80 80),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨Z3528,(R (R Z7301 u16 16) u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3858,Z7495,(R u65 Z69 65)⟩,⟨Z1000,(R Z4758 u8 8),Z1000,Z1000⟩,⟨(R u104 Z1850 104),(R Z5555 u102 102),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2679 u124 124),Z6548,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u22 Z255 22),Z4070,(R Z7726 u64 64),(R u22 Z255 22)⟩,⟨Z1210,Z4910,Z1210,Z1210⟩,⟨(R u106 Z2176 106),Z5964,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u60 Z2959 60),(R (R Z6790 u16 16) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u106 Z500 106),Z4258,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u60 Z1432 60),Z5067,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6148,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3326,(R Z7021 u64 64),Z3326,Z3326⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4538,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1581 93),Z5242,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2513 113),Z6362,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3615,(R (R Z7408 u16 16) u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3881,(R Z7538 u64 64),(R u65 Z116 65)⟩,⟨Z1024,(R Z4785 u8 8),Z1024,Z1024⟩,⟨(R u45 Z1880 45),(R Z5620 u102 102),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2781 u102 102),Z6590,(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨Z317,Z4115,Z7777,Z317⟩,⟨Z1311,Z4939,Z1311,Z1311⟩,⟨Z2209,Z6004,Z2209,Z2209⟩,⟨(R u60 Z3056 60),(R Z6822 u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z542,Z4308,Z542,Z542⟩,⟨(R u29 Z1473 29),Z5110,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2329,Z6210,Z2329,Z2329⟩,⟨Z3412,(R Z7157 u64 64),Z3412,Z3412⟩⟩,⟨⟨(R Z771 u80 80),Z4584,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1655 u80 80),(R Z5281 u102 102),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2531 49),Z6410,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3658,(R (R (R Z7428 u16 16) u80 80) u88 88),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u65 Z23 65)⟩,⟨Z924,Z4687,Z924,Z924⟩,⟨Z1765,Z5377,Z1765,Z1765⟩,⟨(R u49 Z2588 49),(R Z6468 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z174,(R Z4000 u8 8),(R Z7637 u88 88),Z174⟩,⟨(R u22 Z1108 22),(R Z4832 u8 8),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u103 Z2021 103),Z5741,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2847,(R Z6688 u64 64),Z2847,Z2847⟩⟩,⟨⟨(R u104 Z386 104),Z4167,(R Z7845 u64 64),(R u104 Z386 104)⟩,⟨Z1356,Z4987,Z1356,Z1356⟩,⟨Z2239,(R Z6054 u88 88),Z2239,Z2239⟩,⟨(R Z3183 u61 61),(R Z6868 u64 64),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z574,Z4432,Z574,Z574⟩,⟨(R u93 Z1498 93),(R Z5160 u102 102),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2409 109),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3488,Z7244,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3818,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u1 Z40 1)⟩,⟨Z985,(R Z4740 u8 8),Z985,Z985⟩,⟨Z1828,Z5519,Z1828,Z1828⟩,⟨(R u60 Z2646 60),Z6512,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z192,(R Z4035 u8 8),(R Z7670 u88 88),Z192⟩,⟨Z1193,(R (R Z4871 u8 8) u102 102),Z1193,Z1193⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z5805 u102 102),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u104 Z2883 104),(R Z6763 u64 64),(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨Z476,Z4212,Z476,Z476⟩,⟨(R u91 Z1410 91),Z5042,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u106 Z2272 106),(R (R Z6110 u16 16) u80 80),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R (R Z3312 u124 124) u127 127),(R (R Z6944 u16 16) u80 80),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨Z607,Z4516,Z607,Z607⟩,⟨(R u93 Z1532 93),Z5204,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u104 Z2475 104),(R (R Z6332 u16 16) u80 80),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3540,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z88,Z3863,(R Z7505 u88 88),Z88⟩,⟨Z1004,(R Z4764 u8 8),Z1004,Z1004⟩,⟨Z1854,Z5575,Z1854,Z1854⟩,⟨(R u113 Z2713 113),Z6560,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u22 Z266 22),Z4083,Z7736,(R u22 Z266 22)⟩,⟨Z1219,Z4917,Z1219,Z1219⟩,⟨(R u106 Z2180 106),Z5974,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u106 Z2989 106),Z6799,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u106 Z504 106),Z4274,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u91 Z1442 91),Z5075,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u109 Z2316 109),Z6170,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3335,(R (R Z7069 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R Z694 u16 16),Z4548,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1593 93),(R Z5259 u102 102),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2517 113),Z6374,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3619,(R (R Z7412 u16 16) u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3885,(R Z7556 u64 64),(R u65 Z126 65)⟩,⟨Z1031,(R (R Z4790 u8 8) u102 102),Z1031,Z1031⟩,⟨(R Z1945 u40 40),Z5639,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R Z2785 u86 86) u102 102),(R Z6600 u64 64),(R (R Z2785 u86 86) u102 102),(R (R Z2785 u86 86) u102 102)⟩⟩,⟨⟨Z331,Z4126,(R Z7786 u64 64),Z331⟩,⟨Z1322,Z4946,Z1322,Z1322⟩,⟨Z2214,Z6016,Z2214,Z2214⟩,⟨(R u60 Z3066 60),(R Z6827 u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4385 u102 102),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u29 Z1478 29),(R Z5118 u102 102),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2337 45),(R (R Z6236 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3422,(R (R Z7173 u16 16) u80 80),Z3422,Z3422⟩⟩,⟨⟨Z776,(R Z4602 u102 102),Z776,Z776⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5301,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2551 113),Z6424,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3675,(R (R (R Z7432 u16 16) u80 80) u88 88),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3762,(R (R Z7458 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z933,Z4695,Z933,Z933⟩,⟨(R u103 Z1796 103),(R Z5385 u102 102),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2602 113),(R Z6478 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z178,(R Z4011 u8 8),(R Z7643 u88 88),Z178⟩,⟨(R u22 Z1117 22),(R Z4849 u8 8),(R u22 Z1117 22),(R u22 Z1117 22)⟩,⟨(R u104 (R u103 Z2062 103) 104),(R Z5755 u102 102),(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z6700 u64 64),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z408 1),Z4172,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u91 Z1388 91),Z5007,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u60 Z2248 60),Z6062,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3207,Z6875,Z3207,Z3207⟩⟩,⟨⟨Z581,(R Z4436 u102 102),Z581,Z581⟩,⟨(R u29 (R u22 Z1502 22) 29),Z5179,(R u29 (R u22 Z1502 22) 29),(R u29 (R u22 Z1502 22) 29)⟩,⟨(R u109 Z2421 109),(R (R Z6309 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3498,Z7278,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3824,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u1 Z45 1)⟩,⟨Z992,(R Z4746 u8 8),Z992,Z992⟩,⟨Z1838,Z5540,Z1838,Z1838⟩,⟨Z2664,Z6524,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z221 65),(R Z4044 u8 8),(R (R Z7681 u64 64) u88 88),(R u65 Z221 65)⟩,⟨(R Z1198 u88 88),(R Z4890 u8 8),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u106 Z2164 106),Z5853,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u49 Z2908 49),(R (R Z6780 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z488,(R Z4220 u102 102),Z488,Z488⟩,⟨Z1424,Z5049,Z1424,Z1424⟩,⟨(R u106 Z2279 106),(R Z6122 u88 88),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z3316 u124 124),Z6956,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4520 u102 102),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1553,Z5225,Z1553,Z1553⟩,⟨(R u49 Z2505 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3560,(R (R Z7398 u16 16) u80 80),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3873,(R (R Z7511 u64 64) u88 88),(R u1 Z92 1)⟩,⟨Z1008,(R Z4771 u8 8),Z1008,Z1008⟩,⟨Z1859,Z5603,Z1859,Z1859⟩,⟨Z2748,(R Z6568 u64 64),Z2748,Z2748⟩⟩,⟨⟨(R Z294 u86 86),(R Z4087 u102 102),Z7749,(R Z294 u86 86)⟩,⟨(R u93 (R u91 Z1281 91) 93),Z4924,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨(R u106 Z2185 106),(R Z5982 u88 88),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2999,(R Z6805 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z513,Z4290,Z513,Z513⟩,⟨Z1450,Z5082,Z1450,Z1450⟩,⟨(R u109 Z2320 109),Z6178,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3352,(R (R Z7078 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R Z719 u80 80),Z4567,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1628 u64 64),Z5266,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2522,Z6388,Z2522,Z2522⟩,⟨Z3639,(R (R Z7419 u16 16) u80 80),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3976 u8 8),(R Z7571 u88 88),(R u65 Z130 65)⟩,⟨(R Z1038 u88 88),(R Z4797 u8 8),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1949,Z5648,Z1949,Z1949⟩,⟨(R u63 Z2802 63),Z6638,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u103 Z335 103),Z4140,(R Z7822 u64 64),(R u103 Z335 103)⟩,⟨Z1329,Z4968,Z1329,Z1329⟩,⟨Z2221,Z6024,Z2221,Z2221⟩,⟨(R (R u60 Z3073 60) u64 64),Z6842,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z551,Z4399,Z551,Z551⟩,⟨(R u93 Z1486 93),Z5125,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2358 109),Z6252,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3434,(R (R (R Z7190 u16 16) u80 80) u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4607 u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5330,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2555 113),Z6434,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3716,(R (R Z7437 u16 16) u80 80),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3767,(R (R Z7469 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z958 u27 27),Z4704,(R Z958 u27 27),(R Z958 u27 27)⟩,⟨(R u103 Z1809 103),Z5406,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2612 113),(R (R Z6490 u64 64) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z184,(R Z4025 u8 8),(R (R Z7651 u64 64) u88 88),Z184⟩,⟨(R u22 Z1121 22),(R Z4855 u8 8),(R u22 Z1121 22),(R u22 Z1121 22)⟩,⟨(R u104 (R u103 Z2066 103) 104),Z5774,(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨Z2868,(R Z6719 u88 88),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z434 65),Z4183,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1395 91),Z5015,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u60 Z2252 60),Z6078,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z6932 u16 16) u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z591 u16 16),Z4450,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1506 29),Z5188,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z6314 u16 16) u80 80),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3506,(R (R Z7296 u16 16) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3829,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z65 65)⟩,⟨Z996,(R Z4752 u8 8),Z996,Z996⟩,⟨Z1846,Z5547,Z1846,Z1846⟩,⟨(R Z2675 u124 124),Z6536,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z233 65),Z4055,Z7712,(R u65 Z233 65)⟩,⟨(R u22 Z1203 22),(R Z4899 u8 8),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨(R u106 Z2171 106),Z5954,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2946,(R (R Z6784 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u106 Z495 106),Z4236,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u60 Z1428 60),Z5060,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2297 45),Z6134,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3320,Z6987,Z3320,Z3320⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4534,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1567 29),Z5231,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2509 113),Z6350,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3591,(R (R Z7402 u16 16) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3877,(R Z7521 u64 64),(R u1 Z102 1)⟩,⟨Z1017,(R Z4778 u8 8),Z1017,Z1017⟩,⟨(R u104 Z1863 104),Z5612,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u22 Z2753 22),Z6580,(R u22 Z2753 22),(R u22 Z2753 22)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4102,(R Z7758 u64 64),(R (R Z298 u86 86) u102 102)⟩,⟨(R u93 (R u91 Z1293 91) 93),Z4931,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2189,Z5990,Z2189,Z2189⟩,⟨(R u91 Z3045 91),Z6813,(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩,⟨⟨Z530,Z4296,Z530,Z530⟩,⟨(R Z1465 u124 124),Z5102,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2324 109),Z6194,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3384,(R Z7111 u88 88),Z3384,Z3384⟩⟩,⟨⟨Z724,Z4571,Z724,Z724⟩,⟨(R (R Z1632 u16 16) u64 64),Z5273,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2526 49),(R Z6398 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3645,(R (R (R Z7423 u16 16) u80 80) u88 88),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z3982 u8 8),(R Z7596 u64 64),(R Z162 u8 8)⟩,⟨(R u29 (R u22 Z1044 22) 29),(R (R Z4817 u8 8) u102 102),(R u29 (R u22 Z1044 22) 29),(R u29 (R u22 Z1044 22) 29)⟩,⟨(R u104 (R u103 Z2007 103) 104),Z5713,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨Z2820,(R Z6650 u64 64),Z2820,Z2820⟩⟩,⟨⟨(R u103 Z342 103),Z4148,(R Z7829 u64 64),(R u103 Z342 103)⟩,⟨Z1346,Z4974,Z1346,Z1346⟩,⟨Z2229,Z6034,Z2229,Z2229⟩,⟨(R (R u60 Z3078 60) u64 64),Z6849,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u91 Z557 91),Z4405,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u93 Z1490 93),Z5143,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2365 109),Z6270,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3455,(R (R Z7197 u16 16) u80 80),Z3455,Z3455⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4615 u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1712,Z5341,Z1712,Z1712⟩,⟨Z2574,(R Z6448 u64 64),Z2574,Z2574⟩,⟨Z3724,(R (R Z7442 u16 16) u80 80),Z3724,Z3724⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3739,(R (R Z7448 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u22 Z902 22),Z4680,(R u22 Z902 22),(R u22 Z902 22)⟩,⟨(R u106 Z1753 106),Z5368,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2579 49),(R Z6458 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z167 u8 8),(R Z3995 u8 8),Z7623,(R Z167 u8 8)⟩,⟨(R u22 Z1098 22),(R Z4827 u8 8),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u104 (R u103 Z2013 103) 104),(R Z5723 u102 102),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨Z2840,(R Z6672 u64 64),Z2840,Z2840⟩⟩,⟨⟨Z347,(R Z4155 u102 102),(R Z7836 u64 64),Z347⟩,⟨Z1353,(R Z4982 u102 102),Z1353,Z1353⟩,⟨Z2236,Z6048,Z2236,Z2236⟩,⟨(R (R Z3180 u61 61) u64 64),Z6863,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z568,Z4426,Z568,Z568⟩,⟨(R u93 Z1495 93),Z5153,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z6296 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3463,(R Z7231 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3794,(R (R Z7475 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z968,(R Z4735 u8 8),Z968,Z968⟩,⟨Z1822,Z5515,Z1822,Z1822⟩,⟨(R u113 Z2617 113),Z6500,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z189,(R Z4031 u8 8),(R Z7667 u88 88),Z189⟩,⟨Z1167,(R Z4864 u8 8),Z1167,Z1167⟩,⟨Z2083,Z5784,Z2083,Z2083⟩,⟨Z2877,(R (R Z6749 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨Z465,Z4204,Z465,Z465⟩,⟨(R u91 Z1407 91),(R Z5024 u102 102),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R Z2264 u42 42),Z6094,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3306,(R (R Z6939 u16 16) u80 80),Z3306,Z3306⟩⟩,⟨⟨Z601,Z4463,Z601,Z601⟩,⟨(R u93 Z1527 93),(R Z5199 u102 102),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u104 Z2466 104),(R (R Z6326 u16 16) u80 80),(R u104 Z2466 104),(R u104 Z2466 104)⟩,⟨Z3531,(R (R Z7302 u16 16) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3859,Z7496,(R u65 Z70 65)⟩,⟨Z1001,(R (R Z4759 u8 8) u102 102),Z1001,Z1001⟩,⟨(R u104 Z1851 104),(R Z5557 u102 102),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2680 u124 124),Z6552,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z256,Z4072,(R Z7731 u64 64),Z256⟩,⟨(R u22 Z1212 22),(R Z4912 u102 102),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u106 Z2177 106),Z5968,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u60 Z2961 60),(R (R Z6791 u16 16) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u106 Z501 106),Z4262,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u60 Z1433 60),Z5068,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2313 109),Z6154,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3327,Z7028,Z3327,Z3327⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4545,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1582 93),Z5243,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2514 113),Z6364,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3616,(R (R Z7409 u16 16) u80 80),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3882,Z7547,(R u65 Z117 65)⟩,⟨Z1025,(R Z4786 u8 8),Z1025,Z1025⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5621 u102 102),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2782 u86 86),Z6592,(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4116,Z7778,(R (R Z323 u8 8) u39 39)⟩,⟨Z1315,Z4941,Z1315,Z1315⟩,⟨Z2210,Z6008,Z2210,Z2210⟩,⟨(R u60 Z3060 60),(R Z6823 u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z543,Z4370,Z543,Z543⟩,⟨(R u29 Z1474 29),Z5111,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2331 45),Z6212,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3413,Z7158,Z3413,Z3413⟩⟩,⟨⟨(R Z772 u80 80),(R Z4598 u102 102),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5283 u102 102),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2532 49),Z6412,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3660,(R (R (R Z7429 u16 16) u80 80) u88 88),Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3759,(R (R Z7454 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R Z930 u86 86),Z4688,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R Z1787 u39 39),Z5378,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2589 49),(R Z6470 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z175,(R Z4006 u8 8),(R Z7638 u88 88),Z175⟩,⟨(R u22 Z1111 22),(R Z4833 u8 8),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u103 Z2022 103),Z5743,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2853,Z6692,Z2853,Z2853⟩⟩,⟨⟨(R u104 Z392 104),Z4168,(R Z7847 u64 64),(R u104 Z392 104)⟩,⟨Z1357,Z4989,Z1357,Z1357⟩,⟨Z2240,(R Z6056 u88 88),Z2240,Z2240⟩,⟨Z3195,Z6869,Z3195,Z3195⟩⟩,⟨⟨Z575,(R Z4433 u102 102),Z575,Z575⟩,⟨(R u93 Z1499 93),(R Z5161 u102 102),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3489,Z7245,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3820,(R (R Z7479 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z989,(R Z4741 u8 8),Z989,Z989⟩,⟨Z1832,(R Z5533 u102 102),Z1832,Z1832⟩,⟨Z2647,Z6516,Z2647,Z2647⟩⟩,⟨⟨Z193,(R Z4036 u8 8),(R (R Z7672 u64 64) u88 88),Z193⟩,⟨(R Z1195 u88 88),(R (R Z4872 u8 8) u102 102),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z5807 u102 102),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R Z2888 u88 88),(R (R Z6764 u16 16) u80 80),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z480,Z4215,Z480,Z480⟩,⟨(R u91 Z1411 91),Z5043,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨Z2273,Z6114,Z2273,Z2273⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z611,(R Z4517 u102 102),Z611,Z611⟩,⟨(R u93 Z1533 93),Z5206,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u104 Z2478 104),(R (R Z6334 u16 16) u80 80),(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨Z3545,(R (R Z7342 u64 64) u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3864,(R Z7506 u88 88),(R u1 Z89 1)⟩,⟨Z1005,(R Z4766 u8 8),Z1005,Z1005⟩,⟨(R u104 Z1855 104),Z5577,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u113 Z2714 113),Z6562,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u22 Z267 22),Z4084,Z7737,(R u22 Z267 22)⟩,⟨(R Z1226 u8 8),Z4919,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u106 Z2182 106),Z5976,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2990,Z6801,Z2990,Z2990⟩⟩,⟨⟨(R u106 Z505 106),Z4276,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u91 Z1444 91),Z5077,(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u109 Z2317 109),Z6172,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3337,(R (R (R Z7070 u16 16) u80 80) u88 88),Z3337,Z3337⟩⟩,⟨⟨(R Z695 u16 16),(R Z4553 u102 102),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1606,Z5262,Z1606,Z1606⟩,⟨(R u113 Z2518 113),Z6378,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3620,(R (R Z7416 u16 16) u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3886,(R Z7560 u64 64),(R u65 Z127 65)⟩,⟨Z1035,(R Z4793 u8 8),Z1035,Z1035⟩,⟨(R Z1946 u40 40),Z5641,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R Z2786 u86 86) u102 102),Z6630,(R (R Z2786 u86 86) u102 102),(R (R Z2786 u86 86) u102 102)⟩⟩,⟨⟨Z332,Z4134,(R Z7790 u64 64),Z332⟩,⟨Z1323,Z4947,Z1323,Z1323⟩,⟨Z2215,Z6018,Z2215,Z2215⟩,⟨(R u60 Z3067 60),(R (R Z6828 u64 64) u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z547,(R Z4386 u102 102),Z547,Z547⟩,⟨(R (R u29 Z1483 29) u61 61),Z5121,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2338 45),Z6238,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3424,(R Z7187 u64 64),Z3424,Z3424⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4603 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5303,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2552 113),Z6426,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3677,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3763,(R (R Z7459 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z934 u86 86),Z4696,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1799,(R Z5386 u102 102),Z1799,Z1799⟩,⟨(R u113 Z2603 113),(R Z6480 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z181,(R Z4012 u8 8),(R Z7645 u88 88),Z181⟩,⟨(R u22 Z1118 22),(R (R Z4850 u8 8) u102 102),(R u22 Z1118 22),(R u22 Z1118 22)⟩,⟨(R u104 (R u103 Z2063 103) 104),(R Z5756 u102 102),(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨(R (R Z2865 u40 40) u64 64),Z6704,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z414 1),Z4174,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u91 Z1389 91),Z5008,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2249,Z6066,Z2249,Z2249⟩,⟨Z3208,(R Z6877 u64 64),Z3208,Z3208⟩⟩,⟨⟨Z585,Z4446,Z585,Z585⟩,⟨(R u29 Z1503 29),Z5181,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6310 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3500,(R Z7282 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3825,(R (R Z7484 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z993,(R Z4747 u8 8),Z993,Z993⟩,⟨(R Z1839 u40 40),(R Z5542 u102 102),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2667,Z6528,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z226 65),Z4050,(R (R Z7684 u64 64) u88 88),(R u65 Z226 65)⟩,⟨(R Z1199 u88 88),(R Z4892 u8 8),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u106 Z2165 106),Z5855,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u113 Z2921 113),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u106 Z489 106),Z4231,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1425,Z5052,Z1425,Z1425⟩,⟨(R u106 Z2281 106),Z6128,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3317,(R Z6971 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z615,Z4530,Z615,Z615⟩,⟨(R u29 Z1555 29),(R Z5226 u102 102),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2506 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3564,(R (R (R Z7399 u16 16) u80 80) u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3874,Z7516,(R u1 Z99 1)⟩,⟨Z1009,(R Z4773 u8 8),Z1009,Z1009⟩,⟨Z1860,Z5606,Z1860,Z1860⟩,⟨(R u22 Z2749 22),Z6574,(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4088 u102 102),Z7750,(R Z295 u102 102)⟩,⟨(R u93 Z1286 93),Z4926,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2186 106),(R Z5984 u88 88),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z6806 u88 88),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z517,Z4291,Z517,Z517⟩,⟨Z1451,Z5083,Z1451,Z1451⟩,⟨(R u109 Z2321 109),(R Z6186 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3357,(R (R Z7080 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R Z720 u80 80),Z4568,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5268 u102 102),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2523 49),Z6390,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3641,(R (R Z7420 u16 16) u80 80),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z139,(R Z3978 u8 8),(R Z7572 u88 88),Z139⟩,⟨(R Z1040 u88 88),(R Z4813 u8 8),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1950 u40 40),(R Z5708 u102 102),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u63 Z2805 63),Z6640,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u103 Z336 103),Z4145,Z7823,(R u103 Z336 103)⟩,⟨Z1330,Z4969,Z1330,Z1330⟩,⟨Z2223,(R Z6026 u64 64),Z2223,Z2223⟩,⟨(R (R u60 Z3074 60) u64 64),Z6843,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u91 Z554 91),Z4402,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u93 Z1487 93),Z5138,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2359 109),Z6254,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3451,(R (R Z7191 u16 16) u80 80),Z3451,Z3451⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4608 u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5334,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2556 113),Z6436,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3718,(R (R Z7438 u16 16) u80 80),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3771,(R (R Z7471 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z959,Z4714,Z959,Z959⟩,⟨Z1815,Z5408,Z1815,Z1815⟩,⟨(R u113 Z2613 113),(R (R Z6492 u64 64) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z185,(R Z4027 u8 8),(R Z7653 u88 88),Z185⟩,⟨Z1148,(R Z4857 u8 8),Z1148,Z1148⟩,⟨(R u104 Z2074 104),Z5775,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u104 Z2869 104),Z6726,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R u65 Z440 65),Z4184,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u91 Z1396 91),Z5016,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨(R u60 Z2259 60),Z6080,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z6933 u16 16) u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z593,Z4451,Z593,Z593⟩,⟨(R u29 Z1507 29),Z5194,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6316 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3510,(R (R Z7297 u16 16) u80 80),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z66 65)⟩,⟨Z997,(R Z4754 u8 8),Z997,Z997⟩,⟨Z1847,Z5549,Z1847,Z1847⟩,⟨(R Z2676 u124 124),Z6542,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u65 Z239 65),Z4056,Z7713,(R u65 Z239 65)⟩,⟨(R u22 Z1205 22),Z4904,(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨(R u106 Z2173 106),Z5956,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u60 Z2947 60),(R (R Z6786 u16 16) u80 80),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z497,Z4246,Z497,Z497⟩,⟨(R u60 Z1429 60),Z5062,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2298 45),Z6136,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3321,Z6998,Z3321,Z3321⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4535,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5233,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2510 113),(R Z6354 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3596,(R (R Z7404 u16 16) u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3878,(R Z7530 u64 64),(R u1 Z103 1)⟩,⟨Z1018,(R Z4779 u8 8),Z1018,Z1018⟩,⟨Z1864,Z5613,Z1864,Z1864⟩,⟨(R u22 Z2754 22),Z6584,(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4103,(R Z7762 u64 64),(R (R Z299 u86 86) u102 102)⟩,⟨Z1307,Z4932,Z1307,Z1307⟩,⟨Z2197,Z5992,Z2197,Z2197⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6817 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z536 u27 27),Z4298,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u29 Z1468 29),Z5104,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2325 109),Z6196,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3385,(R (R Z7117 u64 64) u88 88),Z3385,Z3385⟩⟩,⟨⟨(R Z747 u16 16),Z4572,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1645,Z5275,Z1645,Z1645⟩,⟨(R u49 Z2527 49),(R Z6402 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3649,(R (R (R Z7424 u16 16) u80 80) u88 88),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z3983 u8 8),Z7613,(R Z163 u8 8)⟩,⟨(R u93 Z1082 93),(R Z4820 u8 8),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u104 (R u103 Z2008 103) 104),Z5715,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u103 Z2823 103),Z6656,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z343,Z4150,(R Z7831 u64 64),Z343⟩,⟨Z1347,Z4975,Z1347,Z1347⟩,⟨Z2230,Z6038,Z2230,Z2230⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6850,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u91 Z558 91),Z4406,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u93 Z1491 93),Z5144,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2382,Z6278,Z2382,Z2382⟩,⟨Z3456,(R (R Z7198 u16 16) u80 80),Z3456,Z3456⟩⟩,⟨⟨Z883,(R Z4616 u102 102),Z883,Z883⟩,⟨Z1725,Z5342,Z1725,Z1725⟩,⟨Z2575,(R Z6450 u88 88),Z2575,Z2575⟩,⟨Z3726,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3726,Z3726⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34385 ok34385)
