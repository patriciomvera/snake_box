import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s36500 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473695) (lf 57349) (lf 57349)) (node (lf 119309428007049) (lf 963869287243235380) (lf 119309428007049) (lf 119309428007049)) (node (lf 105565532897432) (lf 810734799580200990) (lf 105565532897432) (lf 105565532897432)) (node (lf 5973401673) (lf 140753058881640) (lf 5973401673) (lf 5973401673))) (node (node (lf 7305658333200028598407) (lf 3539287) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 127005875298439) (lf 711647911196475408) (lf 127005875298439) (lf 127005875298439)) (node (lf 140750441906360) (lf 7896026213243641315372) (lf 140750441906360) (lf 140750441906360)) (node (lf 140752589668560) (lf 8560036924712169029644) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 43432789794827) (lf 79170071978000) (lf 43432789794827) (lf 43432789794827)) (node (lf 131403384971431) (lf 7379409281792660979736) (lf 131403384971431) (lf 131403384971431)) (node (lf 119310502125765) (lf 1008923970718318670) (lf 119310502125765) (lf 119310502125765)) (node (lf 128108541542600) (lf 130852890460196) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 12147990677) (lf 900806791725080606) (lf 12147990677) (lf 12147990677)) (node (lf 6936804533563976614036) (lf 1008892084880736284) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5436416017) (lf 11141341222) (lf 5436416017) (lf 5436416017)) (node (lf 1693418338862694456) (lf 1153022670682914852) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 1335435) (lf 3309867) (lf 1335435) (lf 1335435)) (node (lf 86321998758028) (lf 105564055650368) (lf 86321998758028) (lf 86321998758028)) (node (lf 1564827) (lf 810742494416699432) (lf 1564827) (lf 1564827)) (node (lf 14564270233) (lf 107761266884616) (lf 14564270233) (lf 14564270233))) (node (node (lf 110510650499205) (lf 3309923) (lf 110510650499205) (lf 110510650499205)) (node (lf 3825541157) (lf 7379472327789397770256) (lf 3825541157) (lf 3825541157)) (node (lf 13490495621) (lf 7896017207143898185774) (lf 13490495621) (lf 13490495621)) (node (lf 1990851) (lf 6789140487533087719438) (lf 1990851) (lf 1990851))) (node (node (lf 783713206245908614) (lf 783715955561054232) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 385065) (lf 774702704026288152) (lf 385065) (lf 385065)) (node (lf 128107132035209) (lf 698139315498287116) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449927759) (lf 130854232637496) (lf 7449927759) (lf 7449927759))) (node (node (lf 47832447049751) (lf 98960543219752) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407757334) (lf 6715425576528734748700) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16443449555) (lf 828752501791981604) (lf 16443449555) (lf 16443449555)) (node (lf 135255903944894) (lf 8707908129171172032550) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 9463472261) (lf 3408193) (lf 9463472261) (lf 9463472261)) (node (lf 8191210140077751713934) (lf 123158389325902) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559213) (lf 963869282075574312) (lf 12953559213) (lf 12953559213)) (node (lf 1663131) (lf 7969741112153366380552) (lf 1663131) (lf 1663131))) (node (node (lf 13624254603) (lf 3375485) (lf 13624254603) (lf 13624254603)) (node (lf 15772000427) (lf 8264952072126085890064) (lf 15772000427) (lf 15772000427)) (node (lf 127008023044231) (lf 8265105211006091182126) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906676901) (lf 127553281785876) (lf 15906676901) (lf 15906676901))) (node (node (lf 114908697043081) (lf 878288799225069596) (lf 114908697043081) (lf 114908697043081)) (node (lf 3691421747) (lf 7379517368183718068248) (lf 3691421747) (lf 3691421747)) (node (lf 15906463941) (lf 698139315632504846) (lf 15906463941) (lf 15906463941)) (node (lf 16443662515) (lf 118761215164496) (lf 16443662515) (lf 16443662515))) (node (node (lf 118209782210711) (lf 810742501865848876) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651925158) (lf 7896107269240841109532) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426915254295) (lf 1071947981182058534) (lf 65426915254295) (lf 65426915254295)) (node (lf 3514795) (lf 7969885260326791331908) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1543626759) (lf 3408201) (lf 1543626759) (lf 1543626759)) (node (lf 125906229502117) (lf 6346382602065745772560) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581247) (lf 1008923970718318632) (lf 1581247) (lf 1581247)) (node (lf 14967038111) (lf 7969885227341442498568) (lf 14967038111) (lf 14967038111))) (node (node (lf 86321394720901) (lf 107212047712272) (lf 86321394720901) (lf 86321394720901)) (node (lf 130304812884133) (lf 5829873772398985314328) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729259986953) (lf 864791189248278582) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 8560027923010472411158) (lf 15638257831) (lf 15638257831))) (node (node (lf 15944596496389) (lf 107212853329948) (lf 15944596496389) (lf 15944596496389)) (node (lf 93091568025198314593222676) (lf 6420178592157042720796) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 61028197523471) (lf 9932333076) (lf 61028197523471) (lf 61028197523471)) (node (lf 16577781943) (lf 17181769832) (lf 16577781943) (lf 16577781943))) (node (node (lf 48929945329673) (lf 1008913530458210348) (lf 48929945329673) (lf 48929945329673)) (node (lf 35737953542169) (lf 6715389548831227346974) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804250415255) (lf 936857584546742342) (lf 135804250415255) (lf 135804250415255)) (node (lf 3178773) (lf 8560262142076933308496) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 155659) (lf 3227941) (lf 155659) (lf 155659)) (node (lf 7969822186296669536392) (lf 864791194952532022) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 499739) (lf 7379517371482252951582) (lf 499739) (lf 499739)) (node (lf 53332287234073) (lf 8559919828922833928200) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 40134926016521) (lf 3440987) (lf 40134926016521) (lf 40134926016521)) (node (lf 1035927981061849222) (lf 783705503087001616) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 680003) (lf 7896071249239915102252) (lf 680003) (lf 680003)) (node (lf 1892581) (lf 6051207674188580175886) (lf 1892581) (lf 1892581))) (node (node (lf 81605370723237347941498886) (lf 963849490866397200) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 855780147877691534) (lf 774702701744554008) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 128107132035271) (lf 738675560167014408) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040960235) (lf 101166210285606) (lf 16040960235) (lf 16040960235))) (node (node (lf 17044108140563) (lf 107212987547678) (lf 17044108140563) (lf 17044108140563)) (node (lf 9002857884217955877012) (lf 7084324429206577840156) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101206673) (lf 13288824902) (lf 15101206673) (lf 15101206673)) (node (lf 208914994790460) (lf 7969885242734605287460) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 7158066364012550996100) (lf 3375413) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1302559) (lf 1008911876090257472) (lf 1302559) (lf 1302559)) (node (lf 855787295240175770) (lf 963864884028997672) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 761939) (lf 127552476479496) (lf 761939) (lf 761939))) (node (node (lf 7379382255801213173892) (lf 3457393) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57728185999397) (lf 6641611572038928285712) (lf 57728185999397) (lf 57728185999397)) (node (lf 1613957) (lf 819750794927980590) (lf 1613957) (lf 1613957)) (node (lf 7047258149) (lf 8707601871202370748430) (lf 7047258149) (lf 7047258149))) (node (node (lf 1140973581) (lf 819744752580083736) (lf 1140973581) (lf 1140973581)) (node (lf 4362444841) (lf 6715398552731947221016) (lf 4362444841) (lf 4362444841)) (node (lf 8560226109437932765320) (lf 747682759690207244) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 131407344877742) (lf 108864805060676) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118207768879251) (lf 109955994943523) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015777091751) (lf 7896017197248293535772) (lf 105015777091751) (lf 105015777091751)) (node (lf 16443449541) (lf 1044925283906158628) (lf 16443449541) (lf 16443449541)) (node (lf 3187075) (lf 7305793459875714990136) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000375941) (lf 3178821) (lf 10000375941) (lf 10000375941)) (node (lf 352291) (lf 684626310882066448) (lf 352291) (lf 352291)) (node (lf 12684992669) (lf 100060793061416) (lf 12684992669) (lf 12684992669)) (node (lf 761885) (lf 7231952413996934955016) (lf 761885) (lf 761885))) (node (node (lf 1155085) (lf 3473789) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 7896026197850478526480) (lf 1417261) (lf 1417261)) (node (lf 8486466154191170060422) (lf 8264961099116549947444) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074085041038983332) (lf 90170020102166) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 114358941237388) (lf 774704902311346204) (lf 114358941237388) (lf 114358941237388)) (node (lf 12282388627) (lf 7379562404179991855128) (lf 12282388627) (lf 12282388627)) (node (lf 14027366541) (lf 747682759824424974) (lf 14027366541) (lf 14027366541)) (node (lf 2007157) (lf 135253889826896) (lf 2007157) (lf 2007157))) (node (node (lf 7896026205551489900690) (lf 864785697394393132) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9076653868811560468630) (lf 8265105201110486532124) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215151126) (lf 882806692436803640) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3211529) (lf 8781587035567761784900) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764917767) (lf 3359055) (lf 4764917767) (lf 4764917767)) (node (lf 1026915284114751620) (lf 7084252365015470014480) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12819226783) (lf 7379481350381815316524) (lf 12819226783) (lf 12819226783)) (node (lf 12986944728738600517712) (lf 8560262102494514708488) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 10537279629) (lf 878296495001272336) (lf 10537279629) (lf 10537279629)) (node (lf 1062952877763674276) (lf 6715317487938654404632) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 57730333745221) (lf 8265042165009354391606) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781959) (lf 7231952421693516349462) (lf 16577781959) (lf 16577781959))) (node (node (lf 86321931657363) (lf 1008913529384468508) (lf 86321931657363) (lf 86321931657363)) (node (lf 99517816152213) (lf 7379409283991684235292) (lf 99517816152213) (lf 99517816152213)) (node (lf 100949364644900102929465358) (lf 936833944576983060) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7986913385) (lf 17181818990) (lf 7986913385) (lf 7986913385))) (node (node (lf 84628054252196339615170568) (lf 864786796906020910) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 3825639449) (lf 7895981169550786134046) (lf 3825639449) (lf 3825639449)) (node (lf 135804653068487) (lf 1071965573368102982) (lf 135804653068487) (lf 135804653068487)) (node (lf 3277079) (lf 8707908156658962727000) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1204357) (lf 3162407) (lf 1204357) (lf 1204357)) (node (lf 253979) (lf 1008906378532012067) (lf 253979) (lf 253979)) (node (lf 417819) (lf 7896071241543333707806) (lf 417819) (lf 417819)) (node (lf 15101272279) (lf 8559928836122088685576) (lf 15101272279) (lf 15101272279))) (node (node (lf 79791760605864921497911300) (lf 3318163) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 22542605918217) (lf 900799095143464976) (lf 22542605918217) (lf 22542605918217)) (node (lf 1728707) (lf 8265042159511796252716) (lf 1728707) (lf 1728707)) (node (lf 1876131) (lf 107761669537806) (lf 1876131) (lf 1876131))) (node (node (lf 96216999387271) (lf 702645109250031640) (lf 96216999387271) (lf 96216999387271)) (node (lf 1071961176664227982) (lf 864774695634141208) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 128106595147913) (lf 891797947497889800) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941613) (lf 130853024677926) (lf 1941613) (lf 1941613))) (node (node (lf 47830836387863) (lf 1008893184392585246) (lf 47830836387863) (lf 47830836387863)) (node (lf 65424767508519) (lf 8264916049926136627228) (lf 65424767508519) (lf 65424767508519)) (node (lf 7718232147) (lf 15570526312) (lf 7718232147) (lf 7718232147)) (node (lf 17249001711) (lf 9076843009546522525732) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 2483101701) (lf 3408183) (lf 2483101701) (lf 2483101701)) (node (lf 10551960982613777399822) (lf 963880277192015939) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 532541) (lf 864786790262095912) (lf 532541) (lf 532541)) (node (lf 778267) (lf 6125057697579801018376) (lf 778267) (lf 778267))) (node (node (lf 900803498022609028) (lf 3408249) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 7046766601) (lf 783705505234534416) (lf 7046766601) (lf 7046766601)) (node (lf 56630687948871) (lf 864786791201767470) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852564517) (lf 7674737325460087685134) (lf 7852564517) (lf 7852564517))) (node (node (lf 5435957263) (lf 900803493190197272) (lf 5435957263) (lf 5435957263)) (node (lf 532525) (lf 7895990173451506008088) (lf 532525) (lf 532525)) (node (lf 1663051) (lf 936833944040112140) (lf 1663051) (lf 1663051)) (node (lf 909417) (lf 135253084520516) (lf 909417) (lf 909417))) (node (node (lf 100615582834823) (lf 117660831105064) (lf 100615582834823) (lf 100615582834823)) (node (lf 135802102669479) (lf 819740899323330588) (lf 135802102669479) (lf 135802102669479)) (node (lf 134154915823812) (lf 1107975678689460260) (lf 134154915823812) (lf 134154915823812)) (node (lf 3260675) (lf 8560181064089500958776) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221666949) (lf 3293509) (lf 13221666949) (lf 13221666949)) (node (lf 1400995) (lf 6715299469142098378768) (lf 1400995) (lf 1400995)) (node (lf 4362592303) (lf 105558351282216) (lf 4362592303) (lf 4362592303)) (node (lf 6510338079) (lf 1153022668803866632) (lf 6510338079) (lf 6510338079))) (node (node (lf 24740957921293) (lf 98966985793588) (lf 24740957921293) (lf 24740957921293)) (node (lf 3020201997) (lf 7896071233846752313360) (lf 3020201997) (lf 3020201997)) (node (lf 48933166964805) (lf 8265006135112823734324) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449927751) (lf 114359276273686) (lf 7449927751) (lf 7449927751))) (node (node (lf 10134659219) (lf 810733699330375708) (lf 10134659219) (lf 10134659219)) (node (lf 64324987412501) (lf 900803493592891416) (lf 64324987412501) (lf 64324987412501)) (node (lf 114362766885004) (lf 936833944174329870) (lf 114362766885004) (lf 114362766885004)) (node (lf 16443662517) (lf 130856380121176) (lf 16443662517) (lf 16443662517))) (node (node (lf 1253401) (lf 900814488306475052) (lf 1253401) (lf 1253401)) (node (lf 3825655861) (lf 819741997224230942) (lf 3825655861) (lf 3825655861)) (node (lf 119311441748167) (lf 936856485035114564) (lf 119311441748167) (lf 119311441748167)) (node (lf 3457291) (lf 7969930297422576746566) (lf 3457291) (lf 3457291)))) (node (node (node (lf 11208302727) (lf 3490127) (lf 11208302727) (lf 11208302727)) (node (lf 30239724216359) (lf 8264843985735028801552) (lf 30239724216359) (lf 30239724216359)) (node (lf 1441187619047702584) (lf 6715425585324827770924) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457315920) (lf 78074720927756) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 11610988677) (lf 810737552788455440) (lf 11610988677) (lf 11610988677)) (node (lf 1062952877763625100) (lf 7895909108658213191704) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 48933703852041) (lf 7896107289032050409536) (lf 48933703852041) (lf 48933703852041)) (node (lf 860261) (lf 91270471270436) (lf 860261) (lf 860261))) (node (node (lf 12147925139) (lf 774706001822973982) (lf 12147925139) (lf 12147925139)) (node (lf 103916265447573) (lf 774704900767809564) (lf 103916265447573) (lf 103916265447573)) (node (lf 53331750412361) (lf 747682760361295894) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986815033) (lf 6789149506826970382372) (lf 7986815033) (lf 7986815033))) (node (node (lf 101715094462613) (lf 1008901980485607470) (lf 101715094462613) (lf 101715094462613)) (node (lf 3825541145) (lf 7084333437505344225310) (lf 3825541145) (lf 3825541145)) (node (lf 9076798002144061571222) (lf 1044949473161969744) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3391773) (lf 9003074085033454960744) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204359) (lf 3309863) (lf 1204359) (lf 1204359)) (node (lf 1269899) (lf 900825489529700416) (lf 1269899) (lf 1269899)) (node (lf 1548459) (lf 963857187447881758) (lf 1548459) (lf 1548459)) (node (lf 123709622509721) (lf 8559964864919107715080) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 84122371432583) (lf 3473761) (lf 84122371432583) (lf 84122371432583)) (node (lf 7046766631) (lf 6420241635954756255760) (lf 7046766631) (lf 7046766631)) (node (lf 11953940559313576148996) (lf 6715425586424339398702) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892515) (lf 130851414065166) (lf 1892515) (lf 1892515))) (node (node (lf 6420178585566483398790) (lf 89620398538776) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3154485265) (lf 6641602569237720039448) (lf 3154485265) (lf 3154485265)) (node (lf 128107668906181) (lf 1071941932593037320) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676909) (lf 108863999754296) (lf 15906676909) (lf 15906676909))) (node (node (lf 47830836371475) (lf 95668450738216) (lf 47830836371475) (lf 47830836371475)) (node (lf 93694038668630720082395158) (lf 7379481341585722294300) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728659) (lf 16509747227) (lf 1728659) (lf 1728659)) (node (lf 140753999085790) (lf 8560118003799113007142) (lf 140753999085790) (lf 140753999085790)))) (node (node (node (lf 4630618117) (lf 3391803) (lf 4630618117) (lf 4630618117)) (node (lf 855771350710796430) (lf 117653516173347) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4094009373) (lf 1008901980485435432) (lf 4094009373) (lf 4094009373)) (node (lf 1827019) (lf 9002749773083725561864) (lf 1827019) (lf 1827019))) (node (node (lf 5033271307) (lf 3506553) (lf 5033271307) (lf 5033271307)) (node (lf 3154485291) (lf 7084360451406527102992) (lf 3154485291) (lf 3154485291)) (node (lf 98531217821732469624815622) (lf 7896107279136445759534) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241477) (lf 8707908115977032499214) (lf 15638241477) (lf 15638241477))) (node (node (lf 5435957257) (lf 963853888912908312) (lf 5435957257) (lf 5435957257)) (node (lf 335889) (lf 7379508360984463310872) (lf 335889) (lf 335889)) (node (lf 15772246155) (lf 1071941932861472780) (lf 15772246155) (lf 15772246155)) (node (lf 860241) (lf 127556637229126) (lf 860241) (lf 860241))) (node (node (lf 118208171532435) (lf 783720896249823267) (lf 118208171532435) (lf 118208171532435)) (node (lf 135801968418967) (lf 864776895597117468) (lf 135801968418967) (lf 135801968418967)) (node (lf 134154915709076) (lf 936839992360697894) (lf 134154915709076) (lf 134154915709076)) (node (lf 3350935) (lf 1153049060304551992) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006706695) (lf 3227975) (lf 1006706695) (lf 1006706695)) (node (lf 88255274378863047984037892) (lf 7895891089861657165840) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228243487) (lf 963880277192015912) (lf 4228243487) (lf 4228243487)) (node (lf 15101321431) (lf 8560172030501967134728) (lf 15101321431) (lf 15101321431))) (node (node (lf 9731940491) (lf 878287698908119056) (lf 9731940491) (lf 9731940491)) (node (lf 95119232770189) (lf 8265042144118633463824) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729796874311) (lf 963869282075787316) (lf 57729796874311) (lf 57729796874311)) (node (lf 6912794663) (lf 17181098006) (lf 6912794663) (lf 6912794663))) (node (node (lf 7748434236364146507923) (lf 864776894858919964) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987297813) (lf 1008889885857792024) (lf 64324987297813) (lf 64324987297813)) (node (lf 61028331806791) (lf 1071941932995690510) (lf 61028331806791) (lf 61028331806791)) (node (lf 7986667575) (lf 129757942218856) (lf 7986667575) (lf 7986667575))) (node (node (lf 31337759301641) (lf 963864889196724268) (lf 31337759301641) (lf 31337759301641)) (node (lf 31339772715033) (lf 963857187447570462) (lf 31339772715033) (lf 31339772715033)) (node (lf 135804653084887) (lf 1071964473856475204) (lf 135804653084887) (lf 135804653084887)) (node (lf 3293453) (lf 1153040265150922822) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355835527) (lf 3408215) (lf 13355835527) (lf 13355835527)) (node (lf 88859811120685952352403462) (lf 6641539514444890226704) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1153027620231151800) (lf 7896017206044386557996) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 141302345490641) (lf 129751768203276) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 25840603766799) (lf 864770297789153296) (lf 25840603766799) (lf 25840603766799)) (node (lf 7449468943) (lf 6420178589958019465240) (lf 7449468943) (lf 7449468943)) (node (lf 99135164195684672269221896) (lf 8265105220901695832128) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047028777) (lf 114360215797796) (lf 7047028777) (lf 7047028777))) (node (node (lf 99516071190661) (lf 810734798842003486) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702591025301) (lf 864776894657396764) (lf 134702591025301) (lf 134702591025301)) (node (lf 53331750412305) (lf 1044920335768289302) (lf 53331750412305) (lf 53331750412305)) (node (lf 7852466233) (lf 8781397866791225835556) (lf 7852466233) (lf 7852466233))) (node (node (lf 119309428007063) (lf 864790088998453300) (lf 119309428007063) (lf 119309428007063)) (node (lf 106115288703129) (lf 8264925058224903012382) (lf 106115288703129) (lf 106115288703129)) (node (lf 1777753) (lf 1044953871208480856) (lf 1777753) (lf 1777753)) (lf 3522845))))) (node (node (node (node (node (lf 90117) (lf 3522847) (lf 90117) (lf 90117)) (node (lf 828746454143238280) (lf 1008905283517022260) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105565532881048) (lf 7896017198347805163550) (lf 105565532881048) (lf 105565532881048)) (node (lf 48934106505241) (lf 1108016360619688046) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 1122313) (lf 3211609) (lf 1122313) (lf 1122313)) (node (lf 819750800901554310) (lf 7895918111459421437968) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 565315) (lf 8264961094718503436332) (lf 565315) (lf 565315)) (node (lf 843877) (lf 8560181039900245147660) (lf 843877) (lf 843877))) (node (node (lf 43432789794823) (lf 79170072240144) (lf 43432789794823) (lf 43432789794823)) (node (lf 131403384971407) (lf 711652309242986520) (lf 131403384971407) (lf 131403384971407)) (node (lf 128106595147973) (lf 698134917183275016) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638249672) (lf 134151425392676) (lf 15638249672) (lf 15638249672))) (node (node (lf 12147925125) (lf 900827138461597726) (lf 12147925125) (lf 12147925125)) (node (lf 9002857885867424759972) (lf 6420241642551826022428) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510223377) (lf 12349300792) (lf 6510223377) (lf 6510223377)) (node (lf 1693418338057388088) (lf 7305793448880598712356) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 1597579) (lf 3457327) (lf 1597579) (lf 1597579)) (node (lf 103364630364308) (lf 105558351306816) (lf 103364630364308) (lf 103364630364308)) (node (lf 1466539) (lf 819749693805658152) (lf 1466539) (lf 1466539)) (node (lf 123709622395033) (lf 108860778528776) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 110511187370117) (lf 3359083) (lf 110511187370117) (lf 110511187370117)) (node (lf 2751766537) (lf 774698305979777040) (lf 2751766537) (lf 2751766537)) (node (lf 15369576645) (lf 8264952088618760306734) (lf 15369576645) (lf 15369576645)) (node (lf 1990819) (lf 7305649321597894688782) (lf 1990819) (lf 1990819))) (node (node (lf 783713206178758790) (lf 810731499300347928) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4362461201) (lf 7895981166252251250712) (lf 4362461201) (lf 4362461201)) (node (lf 128107668906121) (lf 698140415009931276) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449731119) (lf 134152767569976) (lf 7449731119) (lf 7449731119))) (node (node (lf 84023517546404981246148614) (lf 100059182333987) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107957927) (lf 7084360458003596869660) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564352149) (lf 882795697320525860) (lf 14564352149) (lf 14564352149)) (node (lf 17248821441) (lf 9076843010646034153510) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 10000343173) (lf 3506497) (lf 10000343173) (lf 10000343173)) (node (lf 1335331) (lf 1008923970718318659) (lf 1335331) (lf 1335331)) (node (lf 12953559197) (lf 1008905279020367912) (lf 12953559197) (lf 12953559197)) (node (lf 122059885199514) (lf 8560036922513145774088) (lf 122059885199514) (lf 122059885199514))) (node (node (lf 11476787339) (lf 3391869) (lf 11476787339) (lf 11476787339)) (node (lf 11745452171) (lf 7084369458605781860368) (lf 11745452171) (lf 11745452171)) (node (lf 1035945575462789314) (lf 7084369478396991160372) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443547845) (lf 135249863294996) (lf 16443547845) (lf 16443547845))) (node (node (lf 79724123619464) (lf 89620666974236) (lf 79724123619464) (lf 79724123619464)) (node (lf 12282405043) (lf 819738700300075032) (lf 12282405043) (lf 12282405043)) (node (lf 13624713357) (lf 698140415144149006) (lf 13624713357) (lf 13624713357)) (node (lf 16577880243) (lf 127557308317776) (lf 16577880243) (lf 16577880243))) (node (node (lf 118209782145159) (lf 810742495423397932) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076653869361651925142) (lf 8265042150715703230492) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426780905495) (lf 1098969578946330662) (lf 65426780905495) (lf 65426780905495)) (node (lf 3547567) (lf 8560181070686570725444) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617368583) (lf 3424585) (lf 2617368583) (lf 2617368583)) (node (lf 125906229436549) (lf 6420169578360718196752) (lf 125906229436549) (lf 125906229436549)) (node (lf 12819292335) (lf 6641611587432091074604) (lf 12819292335) (lf 12819292335)) (node (lf 1826975) (lf 8560181037701221892104) (lf 1826975) (lf 1826975))) (node (node (lf 95117487743109) (lf 774698303698001936) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739076749) (lf 6346382606463792283672) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933703852101) (lf 7896071254737473241142) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577847527) (lf 9002749780780306956310) (lf 16577847527) (lf 16577847527))) (node (node (lf 29139004497941) (lf 963856087936163868) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973740197) (lf 6641539521041959993372) (lf 101716973740197) (lf 101716973740197)) (node (lf 100949364644900102929465414) (lf 10403086356) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16577650871) (lf 135255768875116) (lf 16577650871) (lf 16577650871))) (node (node (lf 48932092846101) (lf 810743593928343587) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362543157) (lf 7084324430306089467934) (lf 4362543157) (lf 4362543157)) (node (lf 135804116164807) (lf 972886381565771846) (lf 135804116164807) (lf 135804116164807)) (node (lf 3195157) (lf 8707908152260916215888) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260709) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 972878684850667656) (lf 864791188510081078) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 516147) (lf 8264961087021922041886) (lf 516147) (lf 516147)) (node (lf 6510288921) (lf 78074452492296) (lf 6510288921) (lf 6510288921))) (node (node (lf 40134926082057) (lf 3473755) (lf 40134926082057) (lf 40134926082057)) (node (lf 8486322024707295297670) (lf 810727101253877776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1614019) (lf 8265006130714777223212) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 90169483231246) (lf 1925349) (lf 1925349))) (node (node (lf 87420906365067) (lf 963877532305375248) (lf 87420906365067) (lf 87420906365067)) (node (lf 1071961176664260774) (lf 783709901133512728) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 114912455614601) (lf 747682759421771784) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943819) (lf 107763280150566) (lf 16040943819) (lf 16040943819))) (node (node (lf 30238247673875) (lf 963857187447791646) (lf 30238247673875) (lf 30238247673875)) (node (lf 9002857885867424645268) (lf 7379472334386467536924) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709085524113) (lf 13959913552) (lf 123709085524113) (lf 123709085524113)) (node (lf 208914994659388) (lf 8560181053094384680996) (lf 208914994659388) (lf 208914994659388)))) (node (node (node (lf 1089541) (lf 3391797) (lf 1089541) (lf 1089541)) (node (lf 10551816850382935736334) (lf 109962102161480) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1548349) (lf 1008900880973791272) (lf 1548349) (lf 1548349)) (node (lf 761931) (lf 130851011411976) (lf 761931) (lf 761931))) (node (node (lf 900799099506311300) (lf 3482023) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 57727112224777) (lf 6715398548333900709904) (lf 57727112224777) (lf 57727112224777)) (node (lf 1630279) (lf 7896026214343152943150) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 8781388847497343172622) (lf 7315693637) (lf 7315693637))) (node (node (lf 44531361898509) (lf 819738699561877528) (lf 44531361898509) (lf 44531361898509)) (node (lf 3020234769) (lf 7084333434206809341976) (lf 3020234769) (lf 3020234769)) (node (lf 8560262138234951729288) (lf 828747552983023628) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449976937) (lf 114362363281476) (lf 7449976937) (lf 7449976937))) (node (node (lf 87421443301511) (lf 109962102112296) (lf 87421443301511) (lf 87421443301511)) (node (lf 105015777091735) (lf 8264952078723155656732) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564237461) (lf 1062939682415673380) (lf 14564237461) (lf 14564237461)) (node (lf 3195139) (lf 7674728341350577111096) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074117765) (lf 3195205) (lf 11074117765) (lf 11074117765)) (node (lf 417827) (lf 6346364587667236257808) (lf 417827) (lf 417827)) (node (lf 864795044384964764) (lf 963870381587218472) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1826911) (lf 7305739390291907379208) (lf 1826911) (lf 1826911))) (node (node (lf 15944059559947) (lf 3506557) (lf 15944059559947) (lf 15944059559947)) (node (lf 3020251173) (lf 8264961079325340647440) (lf 3020251173) (lf 3020251173)) (node (lf 1035945575395639430) (lf 7379562419573154644020) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892455) (lf 91269531746326) (lf 1892455) (lf 1892455))) (node (node (lf 114358941237384) (lf 878296495806578716) (lf 114358941237384) (lf 114358941237384)) (node (lf 16308953267) (lf 864774696573861912) (lf 16308953267) (lf 16308953267)) (node (lf 15906513037) (lf 828747553117241358) (lf 15906513037) (lf 15906513037)) (node (lf 958579) (lf 17181573200) (lf 958579) (lf 958579))) (node (node (lf 7896026202252887867526) (lf 864785690951942188) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1515577) (lf 774706000279437342) (lf 1515577) (lf 1515577)) (node (lf 103367511405016791359471638) (lf 891813891691561016) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3227913) (lf 8560262135479863541828) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4765048839) (lf 3408207) (lf 4765048839) (lf 4765048839)) (node (lf 1026919682161262724) (lf 7379400270195359711248) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1564847) (lf 783720898397323308) (lf 1564847) (lf 1564847)) (node (lf 12986944728738600517712) (lf 8707908112678497615880) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11611021453) (lf 783715955024183312) (lf 11611021453) (lf 11611021453)) (node (lf 1062944631225090188) (lf 7084252369413516525592) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48933166948361) (lf 1008906378532208694) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781927) (lf 7969930271034297679894) (lf 16577781927) (lf 16577781927))) (node (node (lf 99516071190675) (lf 89620801191966) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702322573477) (lf 711654508266242076) (lf 134702322573477) (lf 134702322573477)) (node (lf 100949364644900102929432590) (lf 1044920335634071572) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7986913369) (lf 135256305746036) (lf 7986913369) (lf 7986913369))) (node (node (lf 10330573028832560988168) (lf 900815593925050414) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35737953443865) (lf 8264916051025648255006) (lf 35737953443865) (lf 35737953443865)) (node (lf 135804116066455) (lf 1107994370387132486) (lf 135804116066455) (lf 135804116066455)) (node (lf 3408153) (lf 1153049062452035672) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1335429) (lf 3211559) (lf 1335429) (lf 1335429)) (node (lf 1286299) (lf 1008906383028650038) (lf 1286299) (lf 1286299)) (node (lf 11584834534455200006170) (lf 8265006123018195828766) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 14564384969) (lf 82472499068936) (lf 14564384969) (lf 14564384969))) (node (node (lf 79791760605869319544422404) (lf 3375457) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727112241189) (lf 79170072018960) (lf 57727112241189) (lf 57727112241189)) (node (lf 1613893) (lf 963864884029276204) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 114358739402766) (lf 1925351) (lf 1925351))) (node (node (lf 96217938927759) (lf 878287699444989976) (lf 96217938927759) (lf 96217938927759)) (node (lf 8781505959233624260750) (lf 900803493189976088) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311039013061) (lf 936833943771676680) (lf 119311039013061) (lf 119311039013061)) (node (lf 893035) (lf 135251071254566) (lf 893035) (lf 893035))) (node (node (lf 30238247673863) (lf 94560953106467) (lf 30238247673863) (lf 30238247673863)) (node (lf 30239992635415) (lf 6641611578635998052380) (lf 30239992635415) (lf 30239992635415)) (node (lf 12470512451469747699730) (lf 15838961772) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 17249001695) (lf 1153049058962374692) (lf 17249001695) (lf 17249001695)))) (node (node (node (lf 4630585349) (lf 3424567) (lf 4630585349) (lf 4630585349)) (node (lf 86441664369572064459407374) (lf 963880284506996808) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4094074925) (lf 900815587817930792) (lf 4094074925) (lf 4094074925)) (node (lf 680011) (lf 6789140484234552836104) (lf 680011) (lf 680011))) (node (node (lf 1138699) (lf 3424633) (lf 1138699) (lf 1138699)) (node (lf 57728185999369) (lf 7895990169053459496976) (lf 57728185999369) (lf 57728185999369)) (node (lf 47834057990151) (lf 7896071250339426730030) (lf 47834057990151) (lf 47834057990151)) (node (lf 6778560549) (lf 7969885230639977381902) (lf 6778560549) (lf 6778560549))) (node (node (lf 1140957193) (lf 83568118489112) (lf 1140957193) (lf 1140957193)) (node (lf 368657) (lf 8264925054926368129048) (lf 368657) (lf 368657)) (node (lf 5302214667) (lf 972862741059141644) (lf 5302214667) (lf 5302214667)) (node (lf 909393) (lf 17181474884) (lf 909393) (lf 909393))) (node (node (lf 118207768879239) (lf 123156241842216) (lf 118207768879239) (lf 118207768879239)) (node (lf 135802102669463) (lf 7896026204447548293148) (lf 135802102669463) (lf 135802102669463)) (node (lf 118761350267028) (lf 828753601303609382) (lf 118761350267028) (lf 118761350267028)) (node (lf 3285391) (lf 1153030368606601272) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221798021) (lf 3342661) (lf 13221798021) (lf 13221798021)) (node (lf 1466531) (lf 7084234350616960499728) (lf 1466531) (lf 1466531)) (node (lf 4362592287) (lf 963875879145439272) (lf 4362592287) (lf 4362592287)) (node (lf 6376054863) (lf 7305793433487435923464) (lf 6376054863) (lf 6376054863))) (node (node (lf 9887652990688889487364) (lf 734170311808974864) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7315234853) (lf 8265006115321614434320) (lf 7315234853) (lf 7315234853)) (node (lf 57729259987013) (lf 900818886755680308) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927719) (lf 118757322850326) (lf 7449927719) (lf 7449927719))) (node (node (lf 12013707411) (lf 819740898585133084) (lf 12013707411) (lf 12013707411)) (node (lf 31339638464533) (lf 7896107267041817853976) (lf 31339638464533) (lf 31339638464533)) (node (lf 129756332376204) (lf 972862741193359374) (lf 129756332376204) (lf 129756332376204)) (node (lf 16443547829) (lf 134154915053656) (lf 16443547829) (lf 16443547829))) (node (node (lf 13745439023113) (lf 900827139401121836) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953558569) (lf 864777994169024542) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804250415315) (lf 972885282054144068) (lf 135804250415315) (lf 135804250415315)) (node (lf 3178765) (lf 8560226107782356140102) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355786375) (lf 3539279) (lf 13355786375) (lf 13355786375)) (node (lf 88858040197222780681601030) (lf 711647908646338576) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 141300197744825) (lf 7084360466799689891884) (lf 141300197744825) (lf 141300197744825)) (node (lf 1585320401323098192) (lf 90169349013516) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 11611119757) (lf 819744752043212816) (lf 11611119757) (lf 11611119757)) (node (lf 1433647) (lf 8264843990133075312664) (lf 1433647) (lf 1433647)) (node (lf 57729796874249) (lf 8265042170506912530496) (lf 57729796874249) (lf 57729796874249)) (node (lf 860233) (lf 101166076067876) (lf 860233) (lf 860233))) (node (node (lf 86321931657349) (lf 878296495940796446) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702859493557) (lf 783712100156768284) (lf 134702859493557) (lf 134702859493557)) (node (lf 5436465225) (lf 882790749182656534) (lf 5436465225) (lf 5436465225)) (node (lf 7986683961) (lf 7969741127546529169444) (lf 7986683961) (lf 7986683961))) (node (node (lf 119307280507029) (lf 819754099167117364) (lf 119307280507029) (lf 119307280507029)) (node (lf 106115288719541) (lf 7379481342685233922078) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076770979996205891734) (lf 1071971070926241872) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3440925)))) (node (node (node (node (lf 1335431) (lf 3326247) (lf 1335431) (lf 1335431)) (node (lf 1286173) (lf 900825483422752832) (lf 1286173) (lf 1286173)) (node (lf 1548443) (lf 1008893184392675358) (lf 1548443) (lf 1548443)) (node (lf 119311441666201) (lf 90169080578056) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 110510650499207) (lf 3490145) (lf 110510650499207) (lf 110510650499207)) (node (lf 31338833174537) (lf 6641602564839673528336) (lf 31338833174537) (lf 31338833174537)) (node (lf 11953940559313576148996) (lf 7084360467899201519662) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1990891) (lf 135249460641806) (lf 1990891) (lf 1990891))) (node (node (lf 711647915559436422) (lf 774708756306296856) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 385069) (lf 6715389545532692463640) (lf 385069) (lf 385069)) (node (lf 128106595131529) (lf 1098963530357309448) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307833233580) (lf 114361557975096) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 47832446984211) (lf 107214061027368) (lf 47832446984211) (lf 47832446984211)) (node (lf 93696104730989123407855654) (lf 783712102304301084) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16309215443) (lf 16510050422) (lf 16309215443) (lf 16309215443)) (node (lf 140753999085758) (lf 1153022670817132582) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 2483200005) (lf 3473723) (lf 2483200005) (lf 2483200005)) (node (lf 999886538786652302) (lf 117653516173379) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 499757) (lf 864790088797028392) (lf 499757) (lf 499757)) (node (lf 1826971) (lf 1153011673687425032) (lf 1826971) (lf 1826971))) (node (node (lf 80396297311661228071944203) (lf 3539321) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 90068884478223274941366282) (lf 7379508356586416799760) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 127008023060679) (lf 8265042160611307880494) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241445) (lf 90169885884436) (lf 15638241445) (lf 15638241445))) (node (node (lf 79724190736521) (lf 1008889885857701912) (lf 79724190736521) (lf 79724190736521)) (node (lf 532497) (lf 810731501045317656) (lf 532497) (lf 532497)) (node (lf 14027415749) (lf 1098963530625744908) (lf 14027415749) (lf 14027415749)) (node (lf 1657385143260479568) (lf 134153707094086) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 118209782145171) (lf 783720904101576748) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505322663) (lf 7896071240443822080028) (lf 135802505322663) (lf 135802505322663)) (node (lf 1761367) (lf 972868789379727398) (lf 1761367) (lf 1761367)) (node (lf 3416479) (lf 1153051259327840312) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1543577607) (lf 3293511) (lf 1543577607) (lf 1543577607)) (node (lf 88255274414891845003001860) (lf 8264825971336519286800) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575607) (lf 1008916274136809512) (lf 12953575607) (lf 12953575607)) (node (lf 1843423) (lf 8707745983091911983112) (lf 1843423) (lf 1843423))) (node (node (lf 95118293049483) (lf 711647910458277904) (lf 95118293049483) (lf 95118293049483)) (node (lf 130303739125925) (lf 963849490866487312) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535120453641) (lf 1008905279020580916) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040927463) (lf 6125057705276382412822) (lf 16040927463) (lf 16040927463))) (node (node (lf 1220629) (lf 900805692213452828) (lf 1220629) (lf 1220629)) (node (lf 93089501971846011145191444) (lf 8265105198911463276568) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 44535523106831) (lf 1098963530759962638) (lf 44535523106831) (lf 44535523106831)) (node (lf 16577880279) (lf 130857453863016) (lf 16577880279) (lf 16577880279))) (node (node (lf 48929945346057) (lf 963877534184423468) (lf 48929945346057) (lf 48929945346057)) (node (lf 3825655849) (lf 1008893184392364062) (lf 3825655849) (lf 3825655849)) (node (lf 122610110881943) (lf 1098986071620747332) (lf 122610110881943) (lf 122610110881943)) (node (lf 3162383) (lf 8707908146763358076998) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11208417415) (lf 3424599) (lf 11208417415) (lf 11208417415)) (node (lf 100617059360903) (lf 6715326490739862650896) (lf 100617059360903) (lf 100617059360903)) (node (lf 1153027620231151800) (lf 8264952087519248678956) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 141302345441489) (lf 135249326424076) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 43432789811215) (lf 900799095143424016) (lf 43432789811215) (lf 43432789811215)) (node (lf 61026049777679) (lf 6641539518842936737816) (lf 61026049777679) (lf 61026049777679)) (node (lf 99135754527527676485877768) (lf 963880277192065096) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 128108541542600) (lf 118758262374436) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10268876933) (lf 819744752982736926) (lf 10268876933) (lf 10268876933)) (node (lf 134702859460773) (lf 900805692213231644) (lf 134702859460773) (lf 134702859460773)) (node (lf 5436465169) (lf 1071941933532561430) (lf 5436465169) (lf 5436465169)) (node (lf 7047159865) (lf 9002758795676143108132) (lf 7047159865) (lf 7047159865))) (node (node (lf 101715094446217) (lf 900818892459933748) (lf 101715094446217) (lf 101715094446217)) (node (lf 105565532897460) (lf 6715425577628246376478) (lf 105565532897460) (lf 105565532897460)) (node (lf 53332287348809) (lf 1071975468972752984) (lf 53332287348809) (lf 53332287348809)) (lf 3359007))))) (node (node (node (node (node (lf 90119) (lf 3178789) (lf 90119) (lf 90119)) (node (lf 972861642219094152) (lf 1008905279020490804) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 516157) (lf 8264952079822667284510) (lf 516157) (lf 516157)) (node (lf 5973401625) (lf 76974940848136) (lf 5973401625) (lf 5973401625))) (node (node (lf 22541666230281) (lf 3359067) (lf 22541666230281) (lf 22541666230281)) (node (lf 1035927981531652258) (lf 8264852992934283558928) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 581699) (lf 7379562415175108132908) (lf 581699) (lf 581699)) (node (lf 843843) (lf 81373390077966) (lf 843843) (lf 843843))) (node (node (lf 43433863667727) (lf 107212048023568) (lf 43433863667727) (lf 43433863667727)) (node (lf 131404458746023) (lf 7895918115857467949080) (lf 131404458746023) (lf 131404458746023)) (node (lf 110514274869385) (lf 698136016694919176) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638233288) (lf 135250937036836) (lf 15638233288) (lf 15638233288))) (node (node (lf 6641530511650192507012) (lf 89620801503262) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002857885867424759956) (lf 6641602571436743295004) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101206729) (lf 13153894427) (lf 15101206729) (lf 15101206729)) (node (lf 1693417238545760312) (lf 7969876235535350530084) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 1335443) (lf 3211569) (lf 1335443) (lf 1335443)) (node (lf 103364630364300) (lf 963875879145463872) (lf 103364630364300) (lf 103364630364300)) (node (lf 1466523) (lf 864785690750451752) (lf 1466523) (lf 1466523)) (node (lf 1008925627905540248) (lf 114358336749576) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 110511187435657) (lf 3285391) (lf 110511187435657) (lf 110511187435657)) (node (lf 7046766629) (lf 7895981161854204739600) (lf 7046766629) (lf 7046766629)) (node (lf 13490495621) (lf 7084369475098456277038) (lf 13490495621) (lf 13490495621)) (node (lf 8929278100447367282850) (lf 7969732108252646506510) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1187857) (lf 810737553325326360) (lf 1187857) (lf 1187857)) (node (lf 532527) (lf 8264916047727113371672) (lf 532527) (lf 532527)) (node (lf 8560262142083443769540) (lf 10403020812) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040943791) (lf 135252279214136) (lf 16040943791) (lf 16040943791))) (node (node (lf 87421443301523) (lf 105564055535656) (lf 87421443301523) (lf 87421443301523)) (node (lf 101717107957911) (lf 7379508363183486566428) (lf 101717107957911) (lf 101717107957911)) (node (lf 16443400389) (lf 891802896575283236) (lf 16443400389) (lf 16443400389)) (node (lf 17248813248) (lf 1153049059096592422) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 11074084997) (lf 3522881) (lf 11074084997) (lf 11074084997)) (node (lf 303139) (lf 5756068777307456864272) (lf 303139) (lf 303139)) (node (lf 12685058221) (lf 864791188308672552) (lf 12685058221) (lf 12685058221)) (node (lf 794717) (lf 9002758780282980319240) (lf 794717) (lf 794717))) (node (node (lf 13624270987) (lf 3416479) (lf 13624270987) (lf 13624270987)) (node (lf 15772016811) (lf 7379517363785671557136) (lf 15772016811) (lf 15772016811)) (node (lf 963880284776317062) (lf 7379517383576880857140) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443547813) (lf 17181081620) (lf 16443547813) (lf 16443547813))) (node (node (lf 936828446616682632) (lf 85766403588124) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12148170899) (lf 7896026202248525037592) (lf 12148170899) (lf 12148170899)) (node (lf 15906463885) (lf 10403037198) (lf 15906463885) (lf 15906463885)) (node (lf 16309182643) (lf 130855843250256) (lf 16309182643) (lf 16309182643))) (node (node (lf 6715326495144419672198) (lf 819749701120606252) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076626847213796245654) (lf 963856087936253980) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038939215151174) (lf 1107976778201088038) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3383707) (lf 7969930296323065118788) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4764852231) (lf 3457353) (lf 4764852231) (lf 4764852231)) (node (lf 810742502000967812) (lf 6641530507245635469328) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12819292319) (lf 6715398563727063498796) (lf 12819292319) (lf 12819292319)) (node (lf 1843297) (lf 7969930263337716285448) (lf 1843297) (lf 1843297))) (node (node (lf 9731940485) (lf 774708755769425936) (lf 9731940485) (lf 9731940485)) (node (lf 130304812884109) (lf 6420169582758764707864) (lf 130304812884109) (lf 130304812884109)) (node (lf 57729796874309) (lf 8265006136212335362102) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 9076536757075279380502) (lf 16040911047) (lf 16040911047))) (node (node (lf 29139004465157) (lf 963877533110681628) (lf 29139004465157) (lf 29139004465157)) (node (lf 101716973740181) (lf 6715326497336932417564) (lf 101716973740181) (lf 101716973740181)) (node (lf 100948774286038799349235726) (lf 738675560972320788) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 135805189939383) (lf 17181802604) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 48932092846089) (lf 810743601377476654) (lf 48932092846089) (lf 48932092846089)) (node (lf 31339638497305) (lf 7379472335485979164702) (lf 31339638497305) (lf 31339638497305)) (node (lf 118211661586583) (lf 1044943975603830854) (lf 118211661586583) (lf 118211661586583)) (node (lf 3277077) (lf 8781695128555888640080) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1106053) (lf 3309861) (lf 1106053) (lf 1106053)) (node (lf 972878684850651272) (lf 100060793061411) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 516139) (lf 7379562407478526738462) (lf 516139) (lf 516139)) (node (lf 5973286937) (lf 6051171642093026263048) (lf 5973286937) (lf 5973286937))) (node (node (lf 79790579942186610048679940) (lf 3490139) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 2751782949) (lf 819734300642836496) (lf 2751782949) (lf 2751782949)) (node (lf 1630403) (lf 900814488709169196) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 91268994875406) (lf 1990885) (lf 1990885))) (node (node (lf 96216999387275) (lf 1008885487811190800) (lf 96216999387275) (lf 96216999387275)) (node (lf 1071952929991475342) (lf 810731499300388888) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 128107668906183) (lf 828747552714588168) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040943787) (lf 114360350015526) (lf 16040943787) (lf 16040943787))) (node (node (lf 17044108140551) (lf 1008893184392323102) (lf 17044108140551) (lf 17044108140551)) (node (lf 1499191) (lf 774704903049543708) (lf 1499191) (lf 1499191)) (node (lf 123159329702032) (lf 14496235547) (lf 123159329702032) (lf 123159329702032)) (node (lf 208914457788476) (lf 8560262117887677497380) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 872488965) (lf 3424565) (lf 872488965) (lf 872488965)) (node (lf 10551960965571011592206) (lf 109956397858883) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362575925) (lf 810743593928343592) (lf 4362575925) (lf 4362575925)) (node (lf 778323) (lf 135249057988616) (lf 778323) (lf 778323))) (node (node (lf 900803497552822404) (lf 3252619) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3825541129) (lf 7084333429808762830864) (lf 3825541129) (lf 3825541129)) (node (lf 47834058006599) (lf 8264961095818015064110) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315693605) (lf 9002749776382260445198) (lf 7315693605) (lf 7315693605))) (node (node (lf 1140973577) (lf 864780748853870616) (lf 1140973577) (lf 1140973577)) (node (lf 368681) (lf 7379481339386699038744) (lf 368681) (lf 368681)) (node (lf 8560262142083443769480) (lf 882790748511567884) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 909421) (lf 118760409858116) (lf 909421) (lf 909421))) (node (node (lf 100615985504407) (lf 109964249595944) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802505339063) (lf 7084369465202851627036) (lf 135802505339063) (lf 135802505339063)) (node (lf 16443449493) (lf 1071946881670430756) (lf 16443449493) (lf 16443449493)) (node (lf 3219847) (lf 8560172056890246201400) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221601413) (lf 3227973) (lf 13221601413) (lf 13221601413)) (node (lf 1351843) (lf 6420151563962208682000) (lf 1351843) (lf 1351843)) (node (lf 1564735) (lf 1008906378532012072) (lf 1564735) (lf 1564735)) (node (lf 6510338135) (lf 7674674271766769500168) (lf 6510338135) (lf 6510338135))) (node (node (lf 24740957888523) (lf 3539325) (lf 24740957888523) (lf 24740957888523)) (node (lf 24741897609229) (lf 7379562399781945344016) (lf 24741897609229) (lf 24741897609229)) (node (lf 1646665) (lf 864790089736650804) (lf 1646665) (lf 1646665)) (node (lf 7047274567) (lf 101165136543766) (lf 7047274567) (lf 7047274567))) (node (node (lf 114358941221000) (lf 783712101566103580) (lf 114358941221000) (lf 114358941221000)) (node (lf 8929043885775664726162) (lf 7896071238244798824472) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15906414733) (lf 882790748645785614) (lf 15906414733) (lf 15906414733)) (node (lf 958565) (lf 127557845188696) (lf 958565) (lf 958565))) (node (node (lf 7896026205551489900678) (lf 878307491996762156) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 35737953558581) (lf 783713199668396062) (lf 35737953558581) (lf 35737953558581)) (node (lf 103367511432038939215052822) (lf 1044936279022436408) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3293449) (lf 8707908145663846449220) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9597689991) (lf 3440975) (lf 9597689991) (lf 9597689991)) (node (lf 8412526040113556504708) (lf 702640711941718032) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564831) (lf 7895990184446622285868) (lf 1564831) (lf 1564831)) (node (lf 1585320401457348696) (lf 9076842994153359736840) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 95118293049477) (lf 783705504496336912) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062952877763674252) (lf 7379400274593406222360) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 57729259970569) (lf 8265105215404137693238) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 1153040261929697302) (lf 15503777959) (lf 15503777959))) (node (node (lf 10268876947) (lf 86865915215902) (lf 10268876947) (lf 10268876947)) (node (lf 134702322573461) (lf 7895918118056491204636) (lf 134702322573461) (lf 134702322573461)) (node (lf 100949364644899552838074382) (lf 10403102742) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7986913337) (lf 17181868148) (lf 7986913337) (lf 7986913337))) (node (node (lf 10330573028832560971784) (lf 900815587818102830) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362543145) (lf 6641611579735509680158) (lf 4362543145) (lf 4362543145)) (node (lf 9076798002144061571270) (lf 140750777180230) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3424537) (lf 1153051261475323992) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597573) (lf 3227943) (lf 1597573) (lf 1597573)) (node (lf 1302683) (lf 1008906378532118582) (lf 1302683) (lf 1302683)) (node (lf 1564861) (lf 900806792127774750) (lf 1564861) (lf 1564861)) (node (lf 14564384921) (lf 7231799291609604079624) (lf 14564384921) (lf 14564384921))) (node (node (lf 79791760605869320014209030) (lf 3408225) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3825541159) (lf 963849490866176016) (lf 3825541159) (lf 3825541159)) (node (lf 1459221259681833026) (lf 1008900880974069804) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 1990887) (lf 118756785979406) (lf 1990887) (lf 1990887))) (node (node (lf 96217938911371) (lf 734173610880778264) (lf 96217938911371) (lf 96217938911371)) (node (lf 3154485289) (lf 1008889885857480728) (lf 3154485289) (lf 3154485289)) (node (lf 128107132035269) (lf 972862740790706184) (lf 128107132035269) (lf 128107132035269)) (node (lf 892973) (lf 17181229094) (lf 892973) (lf 892973))) (node (node (lf 47832447000599) (lf 94568939094056) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638307581975) (lf 6715398554930970476572) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761491) (lf 15973179502) (lf 1761491) (lf 1761491)) (node (lf 17248936159) (lf 1153055656032239652) (lf 17248936159) (lf 17248936159)))) (node (node (node (lf 1409392645) (lf 3522871) (lf 1409392645) (lf 1409392645)) (node (lf 105014031999119) (lf 1008916274136809539) (lf 105014031999119) (lf 105014031999119)) (node (lf 4094074909) (lf 95662746484776) (lf 4094074909) (lf 4094074909)) (node (lf 12765570287955020955674) (lf 7969732104954111623176) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 1006739467) (lf 3449251) (lf 1006739467) (lf 1006739467)) (node (lf 89464347826474012186542088) (lf 8264925050528321617936) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 98530627489893313900199942) (lf 8265006131814288850990) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906709733) (lf 1153035863346249742) (lf 15906709733) (lf 15906709733))) (node (node (lf 44531361882121) (lf 83568118751256) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362412049) (lf 6715425574329711493144) (lf 4362412049) (lf 4362412049)) (node (lf 1925323) (lf 1044920335097200652) (lf 1925323) (lf 1925323)) (node (lf 893033) (lf 114362497499206) (lf 893033) (lf 893033))) (node (node (lf 118209782161559) (lf 123151745310760) (lf 118209782161559) (lf 118209782161559)) (node (lf 100617327796375) (lf 8264961085922410414108) (lf 100617327796375) (lf 100617327796375)) (node (lf 134154915823764) (lf 882796796832153638) (lf 134154915823764) (lf 134154915823764)) (node (lf 3293443) (lf 8560226100085774745656) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7231862348606289805445) (lf 3162439) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351717) (lf 7379382255796850196496) (lf 1351717) (lf 1351717)) (node (lf 4228309039) (lf 1008911876090232872) (lf 4228309039) (lf 4228309039)) (node (lf 6376054815) (lf 7674728314962298044424) (lf 6376054815) (lf 6376054815))) (node (node (lf 86321394720907) (lf 684626312694005776) (lf 86321394720907) (lf 86321394720907)) (node (lf 7315234829) (lf 900799095546380304) (lf 7315234829) (lf 7315234829)) (node (lf 40136939708425) (lf 7896107282434980642868) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798663) (lf 127553416003606) (lf 7986798663) (lf 7986798663))) (node (node (lf 12013723795) (lf 878301993364799516) (lf 12013723795) (lf 12013723795)) (node (lf 64325255864357) (lf 8265042148516679974936) (lf 64325255864357) (lf 64325255864357)) (node (lf 129755929673868) (lf 1044920335231418382) (lf 129755929673868) (lf 129755929673868)) (node (lf 134706416615604) (lf 135254426697816) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 31337759301653) (lf 94563234840611) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953558553) (lf 900806791724859422) (lf 35737953558553) (lf 35737953558553)) (node (lf 119311441748119) (lf 1044942876092203076) (lf 119311441748119) (lf 119311441748119)) (node (lf 3195149) (lf 8781587036667273412678) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10134610055) (lf 3277139) (lf 10134610055) (lf 10134610055)) (node (lf 88859811084653856798556166) (lf 6346391609265000529936) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 141300197728441) (lf 7379508371979579588652) (lf 141300197728441) (lf 141300197728441)) (node (lf 123710025179345) (lf 114358605185036) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 6346382602072256233604) (lf 864770297587589136) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3154436111) (lf 711652306692849688) (lf 3154436111) (lf 3154436111)) (node (lf 57730333745161) (lf 963875879145553984) (lf 57730333745161) (lf 57730333745161)) (node (lf 860201) (lf 107763145932836) (lf 860201) (lf 860201))) (node (node (lf 99516339658901) (lf 878297595452440606) (lf 99516339658901) (lf 99516339658901)) (node (lf 101716973625493) (lf 810733698323644444) (lf 101716973625493) (lf 101716973625493)) (node (lf 44535523123217) (lf 891797948437413910) (lf 44535523123217) (lf 44535523123217)) (node (lf 7852597337) (lf 8560036937906308562980) (lf 7852597337) (lf 7852597337))) (node (node (lf 101715094462601) (lf 864790088797028387) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107974297) (lf 783713201815928862) (lf 101717107974297) (lf 101717107974297)) (node (lf 9076798002144061472918) (lf 1107999867945271376) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3473693)))) (node (node (node (node (lf 1597575) (lf 3522857) (lf 1597575) (lf 1597575)) (node (lf 10478164998020038606868) (lf 900827140743299136) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564851) (lf 8265105202209998159902) (lf 1564851) (lf 1564851)) (node (lf 15101272265) (lf 91268592222216) (lf 15101272265) (lf 15101272265))) (node (node (lf 110511187370119) (lf 3514795) (lf 110511187370119) (lf 110511187370119)) (node (lf 57728185999399) (lf 6715389541134645952528) (lf 57728185999399) (lf 57728185999399)) (node (lf 1459221259480481796) (lf 7379508373079091216430) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1925315) (lf 17181032462) (lf 1925315) (lf 1925315))) (node (node (lf 783705509597364358) (lf 878296495538143256) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 4362461225) (lf 7084324427007554584600) (lf 4362461225) (lf 4362461225)) (node (lf 128107668971721) (lf 1107970729612066824) (lf 128107668971721) (lf 128107668971721)) (node (lf 1957999) (lf 118759604551736) (lf 1957999) (lf 1957999))) (node (node (lf 30238650327047) (lf 98959536488483) (lf 30238650327047) (lf 30238650327047)) (node (lf 93696104730989123407855638) (lf 7895990175650529263644) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430134419) (lf 2097307) (lf 14430134419) (lf 14430134419)) (node (lf 140753998954686) (lf 8560226090190170095654) (lf 140753998954686) (lf 140753998954686)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 4630683653) (lf 4630683653)) (node (lf 999903581552459926) (lf 117660831105102) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 499741) (lf 900818886352863272) (lf 499741) (lf 499741)) (node (lf 1728715) (lf 6789149491433807593480) (lf 1728715) (lf 1728715))) (node (node (lf 9597722763) (lf 3187075) (lf 9597722763) (lf 9597722763)) (node (lf 11745468587) (lf 810727102998806544) (lf 11745468587) (lf 11745468587)) (node (lf 118210990497927) (lf 963865983540903982) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443613413) (lf 101165002326036) (lf 16443613413) (lf 16443613413))) (node (node (lf 114908697059469) (lf 1008913529116033048) (lf 114908697059469) (lf 114908697059469)) (node (lf 11215908652483279650832) (lf 8264952076524132401176) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 15906513099) (lf 1107970729880502284) (lf 15906513099) (lf 15906513099)) (node (lf 16577896691) (lf 135253218738246) (lf 16577896691) (lf 16577896691))) (node (node (lf 100615985488007) (lf 878297596391964716) (lf 100615985488007) (lf 100615985488007)) (node (lf 135801968320663) (lf 8265006121918684200988) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426915254343) (lf 1044926383417786406) (lf 65426915254343) (lf 65426915254343)) (node (lf 3449251) (lf 1153055657374416952) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617319431) (lf 3342663) (lf 2617319431) (lf 2617319431)) (node (lf 88255274414894044026257412) (lf 5829873768000938803216) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575599) (lf 117653516173352) (lf 12953575599) (lf 12953575599)) (node (lf 15101321375) (lf 9076680864566774104072) (lf 15101321375) (lf 15101321375))) (node (node (lf 10537246859) (lf 878288798419763216) (lf 10537246859) (lf 10537246859)) (node (lf 130303739125901) (lf 1008885487811280912) (lf 130303739125901) (lf 130303739125901)) (node (lf 57730333745223) (lf 8265105214304626065460) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577798375) (lf 6789140491931134230550) (lf 16577798375) (lf 16577798375))) (node (node (lf 15944596496403) (lf 900827138327379996) (lf 15944596496403) (lf 15944596496403)) (node (lf 93091568025198314593337380) (lf 711654505716105244) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 61028331806735) (lf 1107970730014720014) (lf 61028331806735) (lf 61028331806735)) (node (lf 16577880247) (lf 134155988795496) (lf 16577880247) (lf 16577880247))) (node (node (lf 48932092846103) (lf 1008900880973791267) (lf 48932092846103) (lf 48932092846103)) (node (lf 3825655833) (lf 6420241643651337650206) (lf 3825655833) (lf 3825655833)) (node (lf 135804250415303) (lf 1107993270875504708) (lf 135804250415303) (lf 135804250415303)) (node (lf 3211535) (lf 8781695123058330501190) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13355901063) (lf 3473751) (lf 13355901063) (lf 13355901063)) (node (lf 127005875364007) (lf 7084261372214724771856) (lf 127005875364007) (lf 127005875364007)) (node (lf 140750441922748) (lf 7084369473998944649260) (lf 140750441922748) (lf 140750441922748)) (node (lf 123709958062288) (lf 17181016076) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 43433863553039) (lf 900799095143686160) (lf 43433863553039) (lf 43433863553039)) (node (lf 91277957943849737030778894) (lf 6715326495137909162008) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 99135754527527676485861384) (lf 1008916274136858696) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638249700) (lf 127554355527716) (lf 15638249700) (lf 15638249700))) (node (node (lf 12147957909) (lf 819741998096760862) (lf 12147957909) (lf 12147957909)) (node (lf 134702859460757) (lf 85767141785628) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510223433) (lf 140747891458070) (lf 6510223433) (lf 6510223433)) (node (lf 1693418338862825560) (lf 1153012775078117412) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 119307280490633) (lf 98961281417251) (lf 119307280490633) (lf 119307280490633)) (node (lf 864792845495992472) (lf 7084360459103108497438) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510288983) (lf 1071984265065775208) (lf 6510288983) (lf 6510288983)) (lf 3408159))))) (node (node (node (node (node (lf 155655) (lf 3195173) (lf 155655) (lf 155655)) (node (lf 972878684850667668) (lf 1008913530995081268) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 499763) (lf 7084369466302363254814) (lf 499763) (lf 499763)) (node (lf 6510288969) (lf 6124949611188743929864) (lf 6510288969) (lf 6510288969))) (node (node (lf 40133852274697) (lf 3391835) (lf 40133852274697) (lf 40133852274697)) (node (lf 1035923583015338118) (lf 774698303698042896) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 614467) (lf 864785691690139692) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 6051198666989325418510) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 81604190059559036492267526) (lf 963849490866135056) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 131403384938639) (lf 8264852997332330070040) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311039013063) (lf 10402988040) (lf 119311039013063) (lf 119311039013063)) (node (lf 13355938164705535279146) (lf 17181212708) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1237015) (lf 86866653634590) (lf 1237015) (lf 1237015)) (node (lf 9002839869819446395028) (lf 6715389547731715719196) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14027399313) (lf 13154607172) (lf 14027399313) (lf 14027399313)) (node (lf 208914994790492) (lf 8560172045895129923620) (lf 208914994790492) (lf 208914994790492)))) (node (node (node (lf 1597587) (lf 3244337) (lf 1597587) (lf 1597587)) (node (lf 846763051944411276) (lf 1008911880586788928) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1400987) (lf 900814488306286632) (lf 1400987) (lf 1400987)) (node (lf 778333) (lf 118756383326216) (lf 778333) (lf 778333))) (node (node (lf 684626317392527492) (lf 3408241) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 31338833158153) (lf 8264916043329066860560) (lf 31338833158153) (lf 31338833158153)) (node (lf 1876165) (lf 7379517380278345973806) (lf 1876165) (lf 1876165)) (node (lf 7047258181) (lf 8560027918612425900046) (lf 7047258181) (lf 7047258181))) (node (node (lf 9346855575561) (lf 810731500307120152) (lf 9346855575561) (lf 9346855575561)) (node (lf 385041) (lf 6641611576436974796824) (lf 385041) (lf 385041)) (node (lf 7969930299079227113608) (lf 738675560435449868) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911023) (lf 17181376568) (lf 16040911023) (lf 16040911023))) (node (node (lf 100615582834835) (lf 107215269134376) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802102669491) (lf 810733700068573212) (lf 135802102669491) (lf 135802102669491)) (node (lf 14161584277) (lf 972867689868099620) (lf 14161584277) (lf 14161584277)) (node (lf 3162371) (lf 1153055656166457382) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221568645) (lf 3547567) (lf 13221568645) (lf 13221568645)) (node (lf 319523) (lf 5829855753602429288464) (lf 319523) (lf 319523)) (node (lf 12685058205) (lf 900819985864507432) (lf 12685058205) (lf 12685058205)) (node (lf 6510321693) (lf 1153012773199069192) (lf 6510321693) (lf 6510321693))) (node (node (lf 7453250302387237781643) (lf 3441021) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8633859947400709554314) (lf 819734302253563920) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1035937878814244998) (lf 819754093462863924) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15369543845) (lf 8707908119275567382548) (lf 15369543845) (lf 15369543845))) (node (node (lf 936828446616682632) (lf 107212853018652) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16308936883) (lf 8264961083723387158552) (lf 16308936883) (lf 16308936883)) (node (lf 15906513093) (lf 738675560569667598) (lf 15906513093) (lf 15906513093)) (node (lf 1108019665060905138) (lf 134154378182736) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 7895918115861830975622) (lf 864785690750451747) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653869361651826838) (lf 1008892084881047580) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103366625961301253300994070) (lf 140748629696550) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3178761) (lf 8560226106682844512324) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617434119) (lf 3539273) (lf 2617434119) (lf 2617434119)) (node (lf 1026919682631049378) (lf 6715317483540607893520) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1564855) (lf 7084333445201925619756) (lf 1564855) (lf 1564855)) (node (lf 53332555800657) (lf 8560226073697495678984) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 95118293082253) (lf 774698305241579536) (lf 95118293082253) (lf 95118293082253)) (node (lf 846771849111306380) (lf 6641530511643681980440) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535120437257) (lf 7896107283534492270646) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 8560036930209727168534) (lf 16040911015) (lf 16040911015))) (node (node (lf 10182836929063844724740) (lf 1008892084880957468) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 134702591025331) (lf 7084261378811794538524) (lf 134702591025331) (lf 134702591025331)) (node (lf 100949364581849158054887438) (lf 891797948303196180) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1112522164304265398) (lf 135255903092846) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10330573028832560988180) (lf 819750800632234030) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 3825639465) (lf 774706002561171486) (lf 3825639465) (lf 3825639465)) (node (lf 135804116164759) (lf 1062958374113345606) (lf 135804116164759) (lf 135804116164759)) (node (lf 3162391) (lf 8781713142954398154832) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1138821) (lf 3326245) (lf 1138821) (lf 1138821)) (node (lf 237595) (lf 100060793167926) (lf 237595) (lf 237595)) (node (lf 516123) (lf 864777995108745246) (lf 516123) (lf 516123)) (node (lf 12691792317210438467608) (lf 6124958618387998687240) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 79791760533807327459983364) (lf 3539291) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 31338833174565) (lf 864770297587630096) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663171) (lf 7896107278036934131756) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 101164599672846) (lf 1876163) (lf 1876163))) (node (node (lf 87420906365063) (lf 1008913528579162128) (lf 87420906365063) (lf 87420906365063)) (node (lf 1071961176664260750) (lf 819738698689347608) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119310502125705) (lf 882790748243132424) (lf 119310502125705) (lf 119310502125705)) (node (lf 1071986469458493610) (lf 127554489745446) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 30238650343447) (lf 1008895937332641822) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339772698647) (lf 7895981168451274506268) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728595) (lf 14496784472) (lf 1728595) (lf 1728595)) (node (lf 1711431637323710524) (lf 8781695104366632828964) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 1409359877) (lf 3359031) (lf 1409359877) (lf 1409359877)) (node (lf 10551960982613777399830) (lf 109964249645128) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362575901) (lf 819750793317302312) (lf 4362575901) (lf 4362575901)) (node (lf 778315) (lf 17180983304) (lf 778315) (lf 778315))) (node (node (lf 900803498022609030) (lf 3375481) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 7046897705) (lf 7379481334988652527632) (lf 7046897705) (lf 7046897705)) (node (lf 43435608825863) (lf 7379562416274619760686) (lf 43435608825863) (lf 43435608825863)) (node (lf 7852564549) (lf 8560036925811680657422) (lf 7852564549) (lf 7852564549))) (node (node (lf 44531361898505) (lf 864774695835664408) (lf 44531361898505) (lf 44531361898505)) (node (lf 4362444817) (lf 783709903281045528) (lf 4362444817) (lf 4362444817)) (node (lf 8560262142083443753096) (lf 891797947766325260) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449944145) (lf 127556503011396) (lf 7449944145) (lf 7449944145))) (node (node (lf 118208171548823) (lf 13086867496) (lf 118208171548823) (lf 118208171548823)) (node (lf 101717107859607) (lf 7379517370382741323804) (lf 101717107859607) (lf 101717107859607)) (node (lf 16443285653) (lf 1098968479434702884) (lf 16443285653) (lf 16443285653)) (node (lf 3252619) (lf 1153029269094957112) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074183301) (lf 3260741) (lf 11074183301) (lf 11074183301)) (node (lf 1368227) (lf 6641512492847125954576) (lf 1368227) (lf 1368227)) (node (lf 4362592311) (lf 900825483422728232) (lf 4362592311) (lf 4362592311)) (node (lf 6510338127) (lf 8560117987306438590472) (lf 6510338127) (lf 6510338127))) (node (node (lf 15944059559941) (lf 3383707) (lf 15944059559941) (lf 15944059559941)) (node (lf 4094009381) (lf 864770298527350800) (lf 4094009381) (lf 4094009381)) (node (lf 44535120453701) (lf 7896071253637961613364) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274535) (lf 108861718052886) (lf 7047274535) (lf 7047274535))) (node (node (lf 1543675923) (lf 878297595318222876) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 8265006119719660945432) (lf 1482805) (lf 1482805)) (node (lf 129756332376260) (lf 891797947900542990) (lf 129756332376260) (lf 129756332376260)) (node (lf 958517) (lf 129756868477016) (lf 958517) (lf 958517))) (node (node (lf 7896026205551422750854) (lf 900814494413422636) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 31339772813337) (lf 810734797835272222) (lf 31339772813337) (lf 31339772813337)) (node (lf 103367511432038389123694614) (lf 891820488761327684) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3326217) (lf 8781695121958818873412) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10134560903) (lf 3457359) (lf 10134560903) (lf 10134560903)) (node (lf 1368103) (lf 7895909104260166680592) (lf 1368103) (lf 1368103)) (node (lf 1581121) (lf 8264925065921484406828) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348688) (lf 1153049057083326472) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 10537246853) (lf 878297594512916496) (lf 10537246853) (lf 10537246853)) (node (lf 8707709974640019669132) (lf 702645109988229144) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57730333810761) (lf 900825483825446976) (lf 57730333810761) (lf 57730333810761)) (node (lf 1908841) (lf 8707908120375079010326) (lf 1908841) (lf 1908841))) (node (node (lf 10537312403) (lf 774708756708950046) (lf 10537312403) (lf 10537312403)) (node (lf 103916265447589) (lf 8264852999531353325596) (lf 103916265447589) (lf 103916265447589)) (node (lf 1712209) (lf 738675561106538518) (lf 1712209) (lf 1712209)) (node (lf 7986815065) (lf 17181884534) (lf 7986815065) (lf 7986815065))) (node (node (lf 84122774184073) (lf 95668451000366) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362543129) (lf 6715398556030482104350) (lf 4362543129) (lf 4362543129)) (node (lf 8191327264458147414166) (lf 972891879123910736) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3375389) (lf 8781713156148537688168) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138823) (lf 3260711) (lf 1138823) (lf 1138823)) (node (lf 1269907) (lf 900825483422728227) (lf 1269907) (lf 1269907)) (node (lf 1548467) (lf 8265042151815214858270) (lf 1548467) (lf 1548467)) (node (lf 123709622509769) (lf 7969669054559328321544) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 79791760605869320014209028) (lf 3440993) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 2751782921) (lf 1008885487810969616) (lf 2751782921) (lf 2751782921)) (node (lf 1459205866317692932) (lf 8265105209906579554348) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1892547) (lf 127552879132686) (lf 1892547) (lf 1892547))) (node (node (lf 96217938911367) (lf 711652308504789016) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362461229) (lf 6420241640352802766872) (lf 4362461229) (lf 4362461229)) (node (lf 114912455598217) (lf 1044920334828765192) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726061) (lf 107764488110136) (lf 15906726061) (lf 15906726061))) (node (node (lf 30238650327059) (lf 107213926793256) (lf 30238650327059) (lf 30238650327059)) (node (lf 65424633159703) (lf 7084333436405832597532) (lf 65424633159703) (lf 65424633159703)) (node (lf 1990867) (lf 16375832692) (lf 1990867) (lf 1990867)) (node (lf 17248936127) (lf 7674674288259443916838) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 2483134469) (lf 3359035) (lf 2483134469) (lf 2483134469)) (node (lf 122606218043535) (lf 1008916280780783688) (lf 122606218043535) (lf 122606218043535)) (node (lf 499765) (lf 963865983540641832) (lf 499765) (lf 499765)) (node (lf 1827027) (lf 8560027915313891016712) (lf 1827027) (lf 1827027))) (node (node (lf 2885787659) (lf 3473785) (lf 2885787659) (lf 2885787659)) (node (lf 1400875) (lf 6715425569931664982032) (lf 1400875) (lf 1400875)) (node (lf 98531217785703672605851654) (lf 900815588220796974) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443580645) (lf 1153040261392826382) (lf 16443580645) (lf 16443580645))) (node (node (lf 5435957261) (lf 107212584894488) (lf 5435957261) (lf 5435957261)) (node (lf 532521) (lf 7084360455804573614104) (lf 532521) (lf 532521)) (node (lf 1663115) (lf 1062934733606715404) (lf 1663115) (lf 1663115)) (node (lf 893009) (lf 118760544075846) (lf 893009) (lf 893009))) (node (node (lf 100615985488019) (lf 123158389325864) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968418983) (lf 7379562406379015110684) (lf 135801968418983) (lf 135801968418983)) (node (lf 134154513055892) (lf 891803996086911014) (lf 134154513055892) (lf 134154513055892)) (node (lf 3326211) (lf 1153035866164822072) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1105927) (lf 3211591) (lf 1105927) (lf 1105927)) (node (lf 29140078370853) (lf 684626313432203280) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228309023) (lf 109956397858856) (lf 4228309023) (lf 4228309023)) (node (lf 6375989279) (lf 7969876220142187741192) (lf 6375989279) (lf 6375989279))) (node (node (lf 95117487743115) (lf 702640711203520528) (lf 95117487743115) (lf 95117487743115)) (node (lf 59926403915789) (lf 7896107262643771342864) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933703852103) (lf 8265042163909842763828) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986798631) (lf 135249997512726) (lf 7986798631) (lf 7986798631))) (node (node (lf 14161207443) (lf 864780749122306076) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864341) (lf 963853888912998424) (lf 64325255864341) (lf 64325255864341)) (node (lf 129756332327052) (lf 1062934733740933134) (lf 129756332327052) (lf 129756332327052)) (node (lf 2023543) (lf 17181638744) (lf 2023543) (lf 2023543))) (node (node (lf 48929945346069) (lf 94568939372588) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362543159) (lf 86866653413406) (lf 4362543159) (lf 4362543159)) (node (lf 122610110881991) (lf 1062957274601717828) (lf 122610110881991) (lf 122610110881991)) (node (lf 3244301) (lf 8560262136579375169606) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208351879) (lf 3359063) (lf 11208351879) (lf 11208351879)) (node (lf 88859811120682653817520134) (lf 6420178585559972954128) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 106115624304824) (lf 810742496161595436) (lf 106115624304824) (lf 106115624304824)) (node (lf 141302345490649) (lf 127552744914956) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 1171471) (lf 864780748316999696) (lf 1171471) (lf 1171471)) (node (lf 7449468967) (lf 6346391613663047041048) (lf 7449468967) (lf 7449468967)) (node (lf 99135754527527676485877828) (lf 1008911876090347584) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047028777) (lf 108862657576996) (lf 7047028777) (lf 7047028777))) (node (node (lf 10537345173) (lf 810737553727979550) (lf 10537345173) (lf 10537345173)) (node (lf 134702591025317) (lf 819740897712603164) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510223439) (lf 936833944711200790) (lf 6510223439) (lf 6510223439)) (node (lf 7852597305) (lf 8707610890496253411364) (lf 7852597305) (lf 7852597305))) (node (node (lf 119307280507017) (lf 864790095440904244) (lf 119307280507017) (lf 119307280507017)) (node (lf 106115288719513) (lf 7895990176750040891422) (lf 106115288719513) (lf 106115288719513)) (node (lf 9076798001593970114710) (lf 140751448268880) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3490077)))) (node (node (node (node (lf 1204363) (lf 3162411) (lf 1204363) (lf 1204363)) (node (lf 10478164998020038606860) (lf 105558351282211) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564843) (lf 783720896249823272) (lf 1564843) (lf 1564843)) (node (lf 15101272217) (lf 101164197019656) (lf 15101272217) (lf 15101272217))) (node (node (lf 84122371432581) (lf 3539297) (lf 84122371432581) (lf 84122371432581)) (node (lf 57727112241161) (lf 7084324422609508073488) (lf 57727112241161) (lf 57727112241161)) (node (lf 1646789) (lf 810743595673223214) (lf 1646789) (lf 1646789)) (node (lf 1925283) (lf 6125057700878335901710) (lf 1925283) (lf 1925283))) (node (node (lf 783713206245908618) (lf 783709901133471768) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 3154452497) (lf 7379472332187444281368) (lf 3154452497) (lf 3154452497)) (node (lf 119311039013001) (lf 698136016963354636) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449960527) (lf 127555697705016) (lf 7449960527) (lf 7449960527))) (node (node (lf 47830836371463) (lf 98966985670696) (lf 47830836371463) (lf 47830836371463)) (node (lf 93696104703966975552176150) (lf 8264925057125391384604) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14564352197) (lf 747687708499165220) (lf 14564352197) (lf 14564352197)) (node (lf 140753462083774) (lf 8560262118987189125158) (lf 140753462083774) (lf 140753462083774)))) (node (node (node (lf 4630814725) (lf 3375425) (lf 4630814725) (lf 4630814725)) (node (lf 999903581552459918) (lf 123151745400899) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953559221) (lf 98961281417256) (lf 12953559221) (lf 12953559221)) (node (lf 1728667) (lf 7674593206973476683784) (lf 1728667) (lf 1728667))) (node (node (lf 11476770955) (lf 3219847) (lf 11476770955) (lf 11476770955)) (node (lf 11611234443) (lf 7896017190651223769104) (lf 11611234443) (lf 11611234443)) (node (lf 127007083520135) (lf 1008901980485697582) (lf 127007083520135) (lf 127007083520135)) (node (lf 15906676933) (lf 114359142055956) (lf 15906676933) (lf 15906676933))) (node (node (lf 114908697059465) (lf 711654507528044572) (lf 114908697059465) (lf 114908697059465)) (node (lf 1466419) (lf 7084369463003828371480) (lf 1466419) (lf 1466419)) (node (lf 14027415693) (lf 140747891376140) (lf 14027415693) (lf 14027415693)) (node (lf 16443662547) (lf 17181491270) (lf 16443662547) (lf 16443662547))) (node (node (lf 118208171532423) (lf 810742494416699427) (lf 118208171532423) (lf 118208171532423)) (node (lf 7010591510958326464662) (lf 900805692616146972) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106488855) (lf 1062940781927301158) (lf 48934106488855) (lf 48934106488855)) (node (lf 3482023) (lf 7674737355146901635140) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764803079) (lf 3375433) (lf 4764803079) (lf 4764803079)) (node (lf 99517413499013) (lf 702640709391581200) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575583) (lf 123151745400872) (lf 12953575583) (lf 12953575583)) (node (lf 1827031) (lf 7674737322161552801800) (lf 1827031) (lf 1827031))) (node (node (lf 11610988683) (lf 89619861667856) (lf 11610988683) (lf 11610988683)) (node (lf 103915460010125) (lf 8265105194513416765456) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933166964745) (lf 7379562420672666271798) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257863) (lf 7305649325995941199894) (lf 15638257863) (lf 15638257863))) (node (node (lf 29139004465171) (lf 85767142006812) (lf 29139004465171) (lf 29139004465171)) (node (lf 93091568025198314593337364) (lf 6346391615862070296604) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 43435743043599) (lf 140747891392526) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577781975) (lf 135255500439656) (lf 16577781975) (lf 16577781975))) (node (node (lf 31337759285257) (lf 1008900880973979692) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953542185) (lf 6641602572536254922782) (lf 35737953542185) (lf 35737953542185)) (node (lf 119311441649815) (lf 140750642962500) (lf 119311441649815) (lf 119311441649815)) (node (lf 3244303) (lf 8781713137456840015942) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13356032135) (lf 3490135) (lf 13356032135) (lf 13356032135)) (node (lf 127005338427527) (lf 7379409277394614468624) (lf 127005338427527) (lf 127005338427527)) (node (lf 140750441922744) (lf 7379517379178834346028) (lf 140750441922744) (lf 140750441922744)) (node (lf 140752589668568) (lf 7674584201973245181964) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 25840603750411) (lf 900827137522073616) (lf 25840603750411) (lf 25840603750411)) (node (lf 96218744414351) (lf 7084261376612771282968) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912455614661) (lf 8265105225299742343240) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108541542600) (lf 129753378816036) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10537312389) (lf 864777994370547742) (lf 10537312389) (lf 10537312389)) (node (lf 134702322458773) (lf 963856087935942684) (lf 134702322458773) (lf 134702322458773)) (node (lf 53331750363153) (lf 11007123492) (lf 53331750363153) (lf 53331750363153)) (node (lf 1693418338862825528) (lf 8560118002699601379364) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 119309428007061) (lf 98966985883700) (lf 119309428007061) (lf 119309428007061)) (node (lf 101717040857240) (lf 7379508364282998194206) (lf 101717040857240) (lf 101717040857240)) (node (lf 53332287348761) (lf 1108013062084804712) (lf 53332287348761) (lf 53332287348761)) (lf 3440927))))))
set_option maxRecDepth 524288 in
private def p36500 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xddc135447f8902105423f40b18162003405747ad80de02ba3d5c00b0f5a1eaa878c07d21e11fb645a87eca1e312342f586e9099543be23587a0a1db1aec37f50eb8d520962874c24f21d1431e24690c6a1d30ebc14450e78a121c0a872c5a50c85438e12786e1050d438635b86fca1bf0d2c21450dd86860f0286dc01f038d43660a881caa1af13fc86050d5891609340298028a1a7165432150c98a0643223f1c8bf0fc543466ac864290a3224442850cf917e201a866c73d0ecd432e28490c98dbe4302863c5df0a0e1322862c1530851430e3dc880e818f08640635085818a046a3fdd0850ff5131624684c4a183123426350b9891a42e23e1c8030cde1f0c44f50bf8ca2195c64a50a9a1521fea85ec56521771efc400428b85161b9c37587a0a1731bb426350b78dd60a2285ac24f051542ce0aa81c4a16305440e250af8b0a19f2856c449044542ae32786470aca19bc434c8692153233c44950a782fe05bc01450a582da05ec01450a38d361d52850c2bd061d427e24684caa13b421c337509b891a1bb42655099849e1bb41455097888611f23f2c5850aa11ece3d987e4a12b16542db5093915a1f5a3f2c7e502cd42061099080a123233c434508f82ce213c846c8a50fc9422e45f884aa1131bb41444877919e21da437c7f111291efe3df886ea10f404c44a5085919e230243fc89d10fd420e3de887aa103110c112507f90a22244406507d88821dca441c84b117e220a83dc2150432046a80dc33b203541e63a784370f1541de384871aa0eb20b445a88c69eb73d643968f5aa0e70af418550718dba1bea837c6b70eaa1a5437d47058e0a1dd43bb8f1c8e0b3c7c3bc8f4c8e071c0c3448704a0db3c8c7a9877b1eb941ae173842904aa0cfc1ae50679ffe232a832c0c90e221dca831c18320bf12a42dc48a98f7e22a2828c43920a141768099028a07b110423b5029886a417280ec3f9200d1f06128825308511dce15e82ec86cb14dc3214121824216242c2867b0cf21e8c80e87730f8240a481c903d06ca1f1619d8ac486cb0fb4217844f08e221043dd88c306ca1d5c3d087270e0640b41cdc76b0ed23d321b2c44f07da10bc82f8471107e1f1441782bd20c6419c0c39065208208f419f839b04de0d9418987910e4e3c9438183631ebe0a4c7824365830e41a41b284011e3a387c0ed8d9686cb08141b2820aa0d301b4055800f02354196212833520c9419e15e839d07420cfc137904120ce35b2831c3fb0dea3c7c8318f24a0cf085410c8d9b0f220c4c03a811aa0cb2aec37a90411b22366c831c6dd0e0541863e2882f0739417e21783e306762b14324874f2087113c821505d8c921d3c3c5504da06e11c281ec33b0b121614548503b90821fc646287f0a0531f0481e904e903f1ea440f82ba943b1114173423f822e08fa50cc157047920ae462882a8fef123c24886428f831dcc5668cef0f8203dc07d901718191f0666f903b181a40a410a823f022a08f403a8a1d1432400c15e8bb7041e10f4324904d11961f043fb821d043e056c064905d0052055c321853b0b65417625485b90b6618f439f85550e321d5482dc44504be0b9a826c2bd143a28643c6878b0e221d3c665844520820d1401480f104be0bba824c4a9005140ee108865708ae08c43fd87fd0f8a1eec460903b19961d3c21b87890f161c543248c8520062eda81dc8c10fde40ec8148d8f20060af42229041176e10f4324878d043e1c4406482ef06c6313c1ed8f1ca07723043f78333190a400c15e8445176e10f4324878d0f16087c38887790eea0324177826120b61c1431f8f1f11ff0d8c82047738ee623fc56650298666321247fc339189d1dce81d88ff0ee640e4826904b07c60cec55d47738426363c21887731b0641241fa8d97867629523b9c7730ef61de46cd8d912052365a82dc6490fe2230c10e90598f16056c82ac7490b6923fe81d90550c7e363c302833b11fd415e2f687a10be2123482b48ff91fe2b5c3b185ed0f4217c482bc6e500fa131a82ac3ef209a40e2829c1811fed414632487150f19413e19d8a6aa09b400c218904920970d0c8205049867629ac53f8abb0c92411e22990458e9e410e23890370f1540ee10a823d2056061c0e0903d067629ac52a8ad7207610c432483ef0c0a3c741d2904115761d3c0b1878b03ce230c46287eaa0830af42228428a07f083c324821ca07b400c81c503b86622a8281cc33106762a8281bd013108140d63139008a0670fbc1f18b38a063111c0ba8ff6a05f0d041ce502d8c921e2a813c17d0419407680e9027067632ba815c215035a08f2814c7612045409e193901ca04b1b6c811c6b70df54086402901f917a204280ecacd20370c9455741218b1216140908ad508da11ac3cb8a7f023e2abc082901a82430cec090501b8e463a62090c7a308da11ac3cb8cef181a32bc07d87231d32047e08f8017024121163e18844904722ac411501982a200a280bc215047d40562ca85b4a0272314461501180da046a807c83f201b233c3fd500b81920bb2804c62b0ad1401e21f8476a00b11141745003842603cc800c44904493ffe3e087f69ffb15dc7fdc64f0cdd088e109817704453fe634d8693042a08f40d781ad0ecd3fde10982229feb083c323842f04393fce108865108a608ba339c5350a9d19c633986270ce1) (ReplayFast.packedGroup 6 0x47128e8c6df0a0645ea8e7c5190e05473634686fc87231ad437e40978dae0e4204ac46b0851000604a8001012d472e1d88288a393120c019849aa38f1c2439450d983e243628e2c6dd0df9470e35a91b6a3831fc43fe51bf858a10a289cd139109546f601985f4a377091c36b839704ed46e635b91b78dc21bf28dac2470db209da8d9c6e121d146c61278288a35f11b4331879ca35b0bd413a51ab85e6048a8d4c4850daa16f425c51a788da4696331823ca347422c42b51a18ece1b8c87b519f912220622edc6390a9d17562ed85d50c85467617b82748beb120c357849a8be717cc31b85f4a17301fc85c519b8c2a46662ca85f0a32f1cf436186a4a3130e5c8c44e7f806200b473f51958daa170c25c519381261f3644887cc878f07dc03780ac878b0f1420e83c6a21709148855189848e46228c8c461203922b640a87df915a1f7a8c7c5df09914636008800d0389462e00681c6a3131b3c03382768987123426147e9914a1fa28c3c52301610e2e03c84c6870f0e2c20b8386a30b196433e508980fe42228c1c1af0cc217c28c0c1770b6917762ee84c2a2ff16148b7517d8a2a45ee35c86faa2f310c421d8c72839b119c3ce41c9839a00640e45177a2ee45e477e82a71e3d45e615582b31de545de7148e1f0552386a7b6cf6d1e0e0d647625175849a012c132517387e20fb459b517182a206128b7c61d0cf945b62c28556a2d71b1c13645a78b4e190a8b4c0bd01e9459e39e8754875b1cf43618754874f0eb41d38428a2cb196c33e516388c60efa16bc151038d0966122803705ae09628b0c18107090dae209836b1181286610a8a190c85457e22e90a0a2bb11048adc46108f920ce45a8832844b084c11251598cba19f28abc5970e8d455605e811aa2a7094415f8028a263017c8984391872209da8a8c45d08ed453e00d86a4a29b1b6425bc485096d452e242806b097145261a18428a28f07e40e351458836109c1735143849e1b9c3525141a03e1f1a89fc51b0df544f63738071050d44ee0488807900e44e645f87c8904f22b441351378b3e190a89ac7950c8544c624284b7225f024442ac855117a1f1a893c019003e046a887c2bd061144362bb85831525230e33287a485cb0b943c8910d11861bbc2d4911291871af43dc8d908f77146437d47b98db61bf23c3cb7d0aee2e021b5c8cf106d0b9635e82e509961e4488785f90e36400c16487490e220dac20c8423057a0b6c39486950db61b9c37287550b5a0e043dc91270f0e1e9430e83250f750976122907f04b91eee1e591310dea1bcc627478787961e8c1f985f90c921e1c46187bb112a22c43c087850dea1bcc8978c4d18b61d643098c60a25f17e47fe866d18ae19343098c5ca24f17e489a87a3224e1bd461a8c390c9e44ba89ac7a50c3a44d43799126a26b1e5c61951338c9e19a2898c78511621eec4618786a25f19243c3912d91861eec895c8950cd91e1e3248786a2531144238480f885e11c23dcc80f0f7122ce46387810f7b1ef4459480f901e0c8419b8b969e1710c43c4480f879617e43d1880f0fae204646187bb11621bd43c2480f86422e7a3ebc6450f0d1ee63dc88b10f76230c3c387890c8a10c45c087a316f11ee61e585f90f021e143798b7b0c3a184c3d28b7f07e61d645bb47af8f0a22c43dd88c30f0d126624184988f5322f442a47978f2e3c3c1468efc8f2f0a9414c8ef0899719042a8436b85ca1e5c3c8910f0d7a1c6c164836b05ce132c2228441024a05340a487550f4a01b434a86a10c221874264906f0e520bcc18391270f521ce473a47a98f5e0a9401b86a9048a1ea412c8f0d1e16203c88b87b910a51ebe39c8ef88f531b3c12386a9006e096440288090f521ebc40887d704ea001406951279cee3ce47878efd1e5e3d7c14682470dae01ac01b86b304b2408413a5125848a09621b5c6bd05c210a43a0836b0ea9132e173844508821d543d285ad0c3e187483784ca815f003405780549e8f01bc05444cb880602c42658f471e363c7c78b84e702720ac45484f47855a3d1c73b8ec10266077c5244f478e723d1a88cca4907de2a3a265ce1f1c521dc471642e58f2a443c35e871b01d603c4171854505ca132c2d0c5a10c85132e26586950dfa4462891c3090e51448652c8a510342291a88ec4370f11132e21287550b5a0e0488e84caa23f1b6c37d511d8c3e0fe43d244cb89961b6c88c44cb8dfa447c352801b014e447429486130995447e00e848d014e14a488ec7032233362c39c8d90a21f1af43ca87910f2e443c33e87a5223a44643aa511d883611dc31f911b86f216ca88cc6950dfa444e6cd8d8f0ede3642887c7970f2a1af438d910f0a8a0b74172867d0c8610a43d2873f08ee0d9c3aa510f8f2e1e5435e871b221e1a543a09112a22f120c35384e5093144568498808a2271e5c3ca867d0f4a1104888c729057a10a2887c6bd0eaa111433e85510f4a18f42d9837908ed44362a0879521c93d1e3b887771e921cf47a3510b86a61aa401d825aa213442409b81291d25442673881311ce9441e236823ca20b06bc3308240a207198c236879ea05711948155101893e154287fc65f0ec61e7287ec21108ae063c11750fb842211640828230a1f3226c44e8842847b085411e50f78cb61e8c230879ea1eb1724879d0830ffd120612680450d8a)) (q (ReplayFast.packedGroup 6 0x8042d48387232a1ae48f48edd1dee3aec7798ef11e06156c1c783571dc7331c1e286dd23cd3b7676e8ee30eda1c0436e8ee4a4bb2af41f18acea4b70d240ac48a3a49e3be438188a2917b22f47bf82991ee13bd63818ea69d17493c77b84cf1de922ae4558e8aa4b3468c25c52558b66494631e85509f0f198c11d4f858c7219f2455d24f1df2495492888ab00e622747c38f8509ca3e3292ace8b24923be4927925503fa08042d483871dee156c6698ef31d760d5c7815255a49e495292bc65d0475495677c924924a33e0c77b855b19f6494477b5253829e00d405a87aaa4a33bec2df8ec8a49f01cc262524d80e62272925c4650471492638191959df249240399194a3f33a9c8fc82010b523a843bb8eaca4933be42629194a3b314dc063504b9b4a190a7c1d24b209601bc7c1889d23b201049248ef8a09701bc7c1889d23b2011c0088ef9115607dc0e381cb08ca412c80b4f839f06492e03791d90022072c0e38465008e010480b91ad8c7215427c1d1ad1df2476402380411f06492604f924915aa3a2c2ad8ef6a4933a2c0958e729f0701bc7c151ad80de13127c1c4c5235a3e2c2728f829f0f13bc2718f86a3b301bc8ec80ad03ea3bca923c83f08e149162fe860b16a5490e03182f50d9e09d2915c6e50991486675384d91d4547e675284ef1d4d47661e391d91df1479635a86faa3b301bc2628efb1d1643ac77b855b19f616f47828c57216e0a5477851ad89b2133c7c3437d86fa16c28cbc6d905ea206e40d914ca32b3bf426c8ef6a1d73bec26b8ef6a0db03540144f89a47e1b6417a881a919f404c82848c58cba405a45fc55b0ab23aaa456c109115a09d2451c8a31f1213647c6481b90ba206c13a48bd855e0a547ba48b58dce0a1a455c8ab1f12133c7c248ab89c6135c7c148a5a11a002a451c4ef09ae3e2a450c6ed0991227636f84c89137075c8f242e58e120b92145c24f05151c16382906c9123016490c488f80ba46b2446c48b232d222e03591d8910f12148ca488580d647e243ac24521d50876107821c845708441154231842208c212dc24504b5087e107821e892b120c24a44978906125a24ec483093908ce1088232845f0844117422d842208b213cc24704f109ce12382728973121425c4275848e09d211fc469047d12d624284b4908f13a49154835908e20d240ec8471039200e42388028ff3211c3fc4821913a2082438c89d113520f644e88708f6f20f43db47cf907a1f3a3dac8910f69216e448885a8fb322443ec40bb915602ea432c8ab10c9218e45a8862905b22d441647d1918a1f423d8c8c50f611c1e46787069073233c41c482f919e20ba2c9c8a50b251f5645f87d48f4f22f43d3470791461c1a343c8a10d0d18d644786349077222c31a4839910a18d2410c88d0c691f4644386348b2721d42c944139076104a3d8c83908250aee41082ba81771f4405d400b8f62002a3d3c7a700151ed63da800a8f6f1edc00552418d361c6a91fc6d900d6156c25b523d8dca130a8fec06523f946163089184a30f08048c351b580d646d21ddc4df07750e2e246838aa2d709348b542598d5a09628a6c06b2299441610a9104a1f7195c87d510b8552442a91dc45d207943a603d90e8a18f01f48635001842640020acc21702b10b1e12882c6850f093c1434285849e0a12110c2130441089e109822684db0934136426b849a09aa133c24d04cd09a612682688507093c14144c9891a13221a6c2530699099612682648477085411d4241842a090211cc215047140b621e902ca16f01ec85b45eb8dd217aa8d9c07b236543fe23390fea13301fc84c52398846107c1e0523780521a5c14352358b2a17b2919c1a500511eb6085802885e307d43d642eb85d6106417852318a0a4302917c073213d48b6274921ca45700f490e522980e644f637290c0a0971974312430588c6412a144c071049e44f43738301060a0a22913c0712395206e41e881a85130a24425c3a30851126e01e8485102622fc425849aa44b029c911c00f023942de12783bd216d488612783b10dd60a128e5c24f2395177637485dca43f0d3c0b3521d89061a9c24d519d890a467284dc07f213509de1238276a437049c048519d8b7e12e2444c247233921ee31a887b116a222290cc6cf235903060608642a42f01e484f5215826602428e5c6eb2395482e89c80928bd307ec90545e38bd2178a8c7c07d231d168e2d18642a4271b7c37d45eb891a01f42f584c8a4231b7c263c48d00e6131a3edc8bd0fb5478e0fc91e2a41f007c091520d83fa482e02180aca413133437d52078cb61a02902c4cd0e05480e37086fa906f233c41b84128f771ae43dd51ad848e0a5c8d651cd8dba4732900c5230e0547fe394869b0ecd47f63688561096d47ee34d8728a3f30e3c8da51f783fa47d602180a8a3e7123436f8511098d42261279088a3e307bc05648598d6e1ee23efc1090fbe21628f7c6fd23db1a2c39451cda39a1d9a8f5c6dd21c147a637091e78a3645ea8f2c03d029e126c0d188490fcf22f43f351e38bc20ecc0e44097848e025a8f0c14f0345463e36f848d0a1a463a8efc6970d3200a28eec3a50851476e179811ca3b312141cb9195236a467e8cf885aa3af150c32145e38bc6190a8eac5e1039546a632f879e8777017c8d443b7876e0eec21451d38d6a) (q (ReplayFast.packedGroup 6 0x1bc055538581c64e129c3c2bd08d60c3a9c2c0d700514e0e41088caa7031f24047537f8dea1e0a9bec34126c310dc9b0537b88ae19540d0875904660e74419c8330ffd4de63738284a6ef196c33f537580ee0c3a989c44926254dce32d93718b1219f29b7c59902b14db613d811106114dae809878aa6d3039c11382ed05ce05cc9b153678cae0414119536585ce4d8e360826aa6c30d7c41688c70f154d7e21e86490e221e329aec44126694d6e2ca85eea6b31d241c253578cb2186433f53559f0a154a9a9c17d07094d4637a877ea69f01dc014534d80da048a9a5c8cb10e219a285dd0bb0ad14d2632e902aa65711a499553478bfa19c29a2c6e909854d0e2209338a683058c10e533fa02641e299ec3892677108c174533988c21e8c23e5337a1ee4c9c230865b0f3a47ee8d086e323f54cd622e847ca66711741875331895a1732997c19507394cb61a08836a64f1964993532b82262312994c61f0cfd4c9e308867ea64b044c18753238dc20a12990c7bd118d4c7e02280aca63b1ba4263531b8d8a099a98cd029262f1d3c98ac8c70f7a1e12989c0e70449401e22d83f3200d4c460278264a61f1efc2b2530d8d76099a926c07d0989201e02e84df0db2024c42a84b88a671acc94e42d783de0b5a209ca57149a04145234395808a09a21c9c2cf0a2206d405642cf8a224932165c059025a02320cdc1df2536201c00040bb848a12143e487c7219e407c3d49125236a12dc25c82cf05960e541c9819b08261eac29980baa03301d480c530b8db209d2984d29d026644ea983c1530699483e03a920f039d4c16018813322764b7a85ad0b5060e0704091530382660002980c65b0f394bfe03c913ca5fb1b6c876520b8066079490585f4a5f7422c97cc033243922d603b88b4a5ef1f1c80f8890a5eb1a548fd52f38d8e014c13452f185461ac41ac808d25df201c12d52cf809e4b3a976c6b324954bae3309016a5d3003413547418e820d32973c6bb0f714b96363805324ed4b8e143830523614b8643c85c4a5bf1aa494e470d8e1a0b1a96ec0330125486e016805924354b6e027837f252d4b661bb826a8baf175c2e88642a5af14ec321480b9016096a96ac1e500014b4e0299278a5a31ac494e48898da62222967c6bb259b0dd413552cb80fe4322964c35525914ad636f92b4a5931ac412d52c78d661262962c6bb0df94b0e368802d026a156489852c18a6a1c3a95fc3430785202e4058166a57b1b4c13a52bba11a205a95cc091228209d295bc51d0e054ad6284838aa5671b7c2868700a563142437f52af8dda0a1a956c07724f1049e01681272553016495452ab8d7646da954d1fd10aa023a16fc36f05bd4a9e3d392a58fa6034a7a3c1f71e8d4a8e2678ef4a5430114055529f80da04ec05e919ca53b00dc1689124a53700f494cc35304b50e3e033838f04ed4a5e362826aa52b0d0c23183c2a5271a241345291888a1dca947c1a902b14a3614c82f518654a2e03781f501594a26022807124f14a1e35d8268a50b18dc33e5283807e1acc24c83532503214c861825aa4ff01bc053527d854a13a493e42df85be099293ec6b324f7449483f8498a4f31b8435d9277a3620a1c135830504d149d6363826aa4e706243d35271888211dc937c41f05d949b6370917a8a2f011c28b80aaa4d701bc0fa80a6a4d301141325267808e02aa932c0730a2202aa931c07323e5202e846880aa4c3011c28d80aa98970f2c1e2838f1895497e03680a6a49700fc24c52278d9e0a7c13a52198f4a11cc3d0489da03e46748da801f1139206e36c806b05ee156440d51db807a125a8cec6d900d6407c8ed8274a16b0c1c37390b48f5b05443d682d6916b0c1c45a4f7980d246727bbc3f708ed3c0e22d84789e0319b43e888949df701948fe82f90fbd3bde1a183809d531bac143472f858a1a920fecea903fa3be439792271e0a486429186e11df61dac77b472f9df23aa40fe8ef30e5e148c3708efb0ef23bde8708f028e5f3bcc77e87710e5d02fe38680bf058d3aae22f847c9d533be477b87390e6e1ccc7538ea923f23aaa77bcef91dee1ce47ba8ef90e6e1ccc7bb91f91ef13bde77c8ef70e6e1ccc78091f91dfd492636d91c69def07f42668ef71df23bd414c8efc9def07f477b8ef924331ce477e51f98d6a1ee277bc5111ded1cbe7828f070f221cbc78051e788ce10a28cbc7f11fe9465620c8224a22f0e940e550eb86f216c27c4c8390fdd3e0e372909e9deb018c7c44ee58c1617f452c4ee388da3b7e3319016913b0e340e541fd83fa227403880b1015a01040a44edd82e20562756c039222d2276381889c9d13065425c489d913a3a9c7c18e89249207f476e489d9df23e0c924924f113a07f43cb8eac9dbb1bd4756cead24963b6a44ecedf0ab6227276dcb1318b206445ea4ead962631640ca8c469d4b0bd413a4ea3882a0f22750c34307053a2e17a88ac915701c405641fd9df207f439c8ef483fb22ac92781fd0e06080477c8ef70ab63bcc62b82af1df93a1e2218ff69147117c11c489d9db6018c76f8ee10532465a0fecef91d163e0c77c88a31d12227490c8ea309ae3a940fe82010b5247a47438ea11d5a0e1c74f8357071e3b7445f8ee29dbb1ae488f489d80e622748fc4ebb80e202aa451d24f114607f48758ef89147493c7c18ef91146) (ReplayFast.packedGroup 6 0x512e2a38d2ca887017c158944181221f24845921c9b4f1cc4a238d07056234746d3944300be4c146bf4da79b4e50bc6ca4da7a882369aa24c12520f64be2a23c7391b1551163988df2a8870ac4320863b0c7e412c982873100ba01646f48db7116a353aa20c2b1260a1cc402e80591bf636eca108d52a87f04e40998d30a74704cc6925303a0f6141c54892f9825a04cc68f5049829a41ea77dc7311a31380e05a81291bdb158477d4ddb854a4b7a6afc4a10051347668e8d5e9afb093410b863f043250ec014804f0b65357e2fc8005084e085c20d82190ef61dd43b78d5f21aa0b9c35f848b042e086438d869f2091357e31f8dc91bb635f46ee4d1d8bf20014249877b0eea1dbc68e82b11abd347631f8d0d1a3634746bec6bd0e7a4e8c2d94d5f8ede00cc6af92f91092407c3d48731260650fc6be8ded00be42d430280929afb35f437286e91c0550fe02e8275064e0242981cd5f0e621dbc36586cd0d9e35f46f6cde91bd61e446f64d5fa5f61f226aecd5f0f22357285ac05f097135f62fc863b0c7e086484f8d7d1b8a17c47018d3d216a486c6ae4d7da1e235f43c88d39260635ea6becd7d260634faa1ec709228550ee245848d0a5550e631f90eb8b66085c109863f21d60612981c1db260550d602f82a7286950de14d943583ca024a8efc2170432477aa19c4270842086410a86db0dc20c2c09154318d72146490147cb8f960962002c0051b2550be283913ca85b016c0e9808ca857011c02185b2a85302d409480d29a6f19ec23e40059a6e00146838641008e1552a13cd8909a63642a12c63f0b65508e31f85b6800b0014692541f80be086410a8123060e34a414b86d92819001600294138e6a3642812c4cd09e64bfc6f247cb901a1f3498140058c82154c3e582a30d5a4a7440687cd282634dc0158219042a432c00293092436017c02e8d4f283e36da002c0050db6409426a84df284645f46e954238db619043dd8554a04b0a8c356929d101a214401590250f7612746e750258c7e378c2758dcf00a216d2002c2a30d5a4a74404909302660b5401580d3000a4c242669024a5cf4b9c6f084f11bc54b9e26d84df1bdd36be36d917c9acb1264413d13901211f2e3e5813305aa020ca09841b084e0bb44138de7150e1b6c32087371df215542c3917a904f4b9ca0947cba82634dc20d842705da36bc97386db050e0bcc15683cb02660b5420d84251aca1f2c42c882707060cf41f18c20a843086410a941f860e048a6d7d4130db64b146d091cb1b62507c95b88591b4e1dac6d7541f8c82154aa0ec4250c7e472c1338746904b433c412541b842e08540e881df03a636846b783af0389506632893ce9acb04cc01586410c7618fc6b280912606017c02d81e5209635bc8c78da69acb04cc01586410c7618fc6b282cb011a351c02f904b256a154a6b2c1df03ca07646b28da71ade01448c78da309aa3692a0bc0511ac95056a078142a3c3016c0e991e0a8271cb46ca5237849e48daa08d41105f20bd46e054118c8218ec31f8d4905ee4342a07c219042a048aa04cdb505ea35326d5c2170432502269bcd370836109c1768217043236ac16982d52812349a891c4270842448aa06c219042a048c83d82f3024a4ae2a05d141012136ae3208dab0aa95026134824d0d1e00a2a03c45308e1501610b8219132a265c0144dab8836109c1769405042e086424590d5005236ac4ca91ab9b7e146c6f3cde7051a0a8c6854de79b3e0a5c6844dbf9b7e0a9414c8d9e9b7f36a41468dbc9b57106c21382ed0432085c2458029280a36fc6d586990d220a9414686ff1b7936fe10c821721aa35fa6d5c219042e122c4ca80289aaf04fc83d4d378836109c1769405042e086469b8dbf1aae00a41268dab05a2375e14689949aaf106c21382ed280a36fc69b8219042a122c2468dd71bce00e436c806b235636ac16886b3051a44946ab8804a3571a3c1344d57a03e3a9413a91ab1aad501632082170432093c0149403891615524dec217043226f44dd8028a803064411652e58dda01fc972426786ee099a9ffc70b0c854ff6128824f06114fee0628642a7f3191c9a053f7837206fc01453f58b2a17da9f9c5950c2616ca9f8c2c3061d4fbe245848f0a9d4fb62328661038208f29f5c52f0a4e1b7c84f53e98c8e4f2a9f3c465035a08e29f2c661035e08ea9f1c56527c31efc43e53df8cc206bc11e53dd88ca06f411c53db8c8e4f2c437866ca7b315e432793d78c8e4f2c437866ea7ab03ec2bc823127a742a433853d18c7a18e42f853cf84624f36854866ca78318549e053cb8872034410f53c98b1a155a9e3cfc71cce13547e943118cbe1e72186c311083e0c329e2c17704414e9e22393a6a7870cb46275383a7061e329d7c763275d33161f183d7198908ce07b8232a78305dc2d95239a4720c2a9dfc1b304154ef60748220a7770cc419b8c26a773196430c867ca76f1bac14253b58c8a41e29d9c57715a94ec603b8282a75f06d41e153ad8c3e4dda9d5c577177d4ea6416835ca74f05d4113535982b64d629d2c45d20394e8e1bc8754a74322cc816539f8f46481a9cec10526f54e6e3608266a0eb41d41ae539986161e441e0539786820f441ae539581d242029c9c65b0f414e4613d91629eef116c7bb538f8e9e4df29c6c87111714e2e10380412713)))) (q (q (ReplayFast.packedGroup 6 0x156c17a8c6a9abf106c213942505ce099c3208d251abe15446df80471afe0b44a024d5f800a099c35a9433227e132a68dc4270842346a4d3c6410916154242ec2d11b45141e80e89a684cf109c2108219042a099c96f885d1a263784a1f8d5f1be6141c1858db902460bdc0a38d510ac22ac2283c2670a0e4b7c98186e11abe109c210828720920c3a6afc0050a0e099c96f91f92605340e14b86d922612176002850704ce4b7c981885d23f2484a42ec0050a0e099c96f93030d6a217426684db0e66447c6f4485d84ce50fc002850725be4c0c35a885d1a5e340c14b91b71a51340e02f82170432340c69390d51a1a34b404887c92116126439986831a7244c42ad941f1a3d340e02f80050d6a00c404887c90f8e422c3d492c71a5a1ccc69c942f1a5248fc36c940d1a3d21761338dcb10ba0a8c20d842704aa0b9c10b8219132a265c6138d5f099521766e5802d04ce50fc28392df260600143208427042e106c31d863f0432503c173904b00be4b0c1568de71a06368412791b3239621746b785f71b621f3c2e1808f13b6506c014941709954b0e02f802d287e1ad496180911b5a1f1c3d484cb285e5072a07c26728494e8e9d180909b9700b4133850725be4c0c320821704320b446e587c70f525054a078da18c8218ec31f904b1b42017ca0e91b3239635bc4438db0a83b017c6f39442a82b372c3e387a90f920b440168267000a141c96f93030d6a0ab4a0a941d258650946d684cb285e510e6cf923f0db250346a3542f89161b6c10b8219049e00a425086faa84b190410b8219281d507616882170432369486a941d1b9d505613392df0c82085c10c805f281e36926e5c2d10592099ca1f850725be4c0ca0a805f00ba016c6db8da51aea36ac8d9804f1b96359c15681df000150560168267287e0cb404853038c82085c10c8d3526060b44a0a541da116125a981cd351a2e37c46f2943f0c82085c10c9303282b36a4a07d0d50aa14e8e89c8496a607017c26d802d0432085415192c301224c246fe87c90d061f54a148d55281a048c1838dbca5bf141c6c882670c8247442a852138e6634628edc09122822222865d08b23b541fe299907f258d428e0a18a8884cf141c1338d909b9b0ab46e64267800a109c20d86b504ce0b9c37e8219042e43548ef804f256e5092810c6dd0f41369e6948dc11b6e380c6a44d1b8616503a686c02d006634b2133c0050a8e099c9d18da7000a151c1338d1b0d6a109c2108d0d24060c2a69bc41b084211da686cda7000a151c1338d1b0d6a3434a0a940f21462abc909841b084249cc69b858c9a1b503c0a18d0c9a3700142a386410fca161c8108d1a9a1b3434192831b153d346e97c842708420c3c68d90a3a1c65042745d0a30e35346e1098ab51532298c55886471ffa233e46788949a1b2a641988aac9a0b1b448984d0385460ab46d042679b4e346468180050d6a109c10b842104321c6c34e869f0d2600a468d92df1a160c2c369940f1a0a02d4094806321963a2c14a8de704ce3432865c5612196344296fcda7000a1ad438d8693084e108496f5115a22a034a68dc4270842346c96fd2df061e0a1a96fc6ff2043161c83d4d1b9a1e346c3578d19084e1084685830b281e341403192df1a1634246f3929d2042222296fc63f009e16da6d3c00523f2369a939d27309be13546e952739b9e13ac6f1522b806200b46934e7f8d6a447a6d3c0051b4e151c2838d351a2e37540168e7f225e36a429986b3101a1f349159309243601746aa94211b7948ae26684d5227a3792897c7091df71b0438d4e7f8e120a5c15182ad1b7a36a46e6824f0dce1b046d5941d002a1a926d3c5071b4e36421ddc05f225e0eea6e4c7911c01369e36d80050836109c17386c10df934762668d1d09aa447c6f24d1d899a447c6ea4507800a141c68e8da70a8e133489e8e7f09ea13b42708dc89cff34442698d0e9b4f347428384cd042e08646d390d51cfe340c6848d1305a200dc15292df09b22024688909325fe50a46824e7f8836109c10c82170a0e369c86a82e71a3a133410a84f5056213cc270943f1bde34c473f8ef91bc2091416892df25fe48ac402880d028e35442ef87cd11ce29d405a80591aee49cc1654da79b4e13b42798dd09b4f344c2728d0e9a3b34742838efb09e651126b9d42d1ad1347628380051df613b439885471bb1141e10b82191a3a341c15894471b4e4354a21802d026635cc2838d7d00be02443e4908b0e6248746ec52f78e623652283cd731a0e3474a2382b125ee109c2108219042a141c98190c10dda0c2c0918142a5ef1cc46fd514780b2016c6a990c71a8535f63988de89ae73474a238219042e369c86a8d731b92341ca218133005a00141588d7d285e451c36586e71b6e0174a06809125ee353a8a3c6a70e1200b4394914728831f248458498a28f00b490d80911a9e01741838db69afb34746d38d730432085c86a86ef1bc635f489e4dc99ba650bc6e74d739a0e3474a238da7288604cc0168219042e435415886cd00be02443e387a9216a16eca208dd3042e08546ef87911bba1dc44438dc9228e35caa20cd071a3a511c6d3944302660ac4016805f2881510e10c821721aa34cc69687311a7200cca179449288634ba6d3d4471a0e347400287311b4e34cc6938d39006250bc69794492886) (ReplayFast.packedGroup 6 0x13cc2768de10a8e373a8e1c4e109aa151c6ea51438ac244c2851c08304ce0424851914504ce020c0a1831b150d37366de87311b8135ae6a88d771a6236e46ab802d016a0bd4a0b4d57a436349245fc005084201e4213807f0612099c0418109117e50448514d1da13a1e3245fc421000a01e4213807f061226b46c947dd9b720bd46a841099b2622fca198db10fba357c002807f117e50cc3ee86c11abe001400682690592355c13583751b6201dc03d805704ce109c31d84210c7e0ac46f28d6b1a6a35e46aa802f03a634740849375061e37f42fb8dff05f2509a68ec0b51bca1b042b0855b1bfa37c42a380d31a3a1f549c047dd85620a8c6d441098e1222fc212863f1b62355c15882a31bca35546d4805f025a1b046af80051a6a0074006802d016a450c135826906ee0b243a3922105e604243ee87d52851355e1588dcc917f474c6ab88bf2386357c683800500f601f403a91f925be4bdc91882971b6d4bde14b8d48a463001403a842100f6109c18482670ac250440a18ab09aaf470c6af8005117e109c210821507221b7c37086db01020c2c6ab92b72461355e1c886e10db622fc6838d5725ee1c0c31d90af24314bde45f8d0707221b8497b4d57852e355a6afc04b1abd470e45f91c31bcd4dd6213842124424dd48e5543f8d6a47e4a17d1c50f413426a178d091a2d50e63b183c8828b01240a25433917e341aa17d42f1b7a0a446d4542f853e0aac6cf4d099a160a4c6844dbf836a081a6c1c1ef014d357e36082e304d122fe6af88bf2386360245fc8bf052a360a6afc8bf1b060abc6c848bf917e08046af8dbf2396470c889541fa0f646ae09d80049b7f357c45f8db30e06028c8ef83909abf22fc04e80711b661ad48fc9071084218ec3d048bf8c7e22fc6af807100de35c414c828d1af235bc9678481284616da6afc8bf042e08540028041015a477c6af8dbf1ada071c0e283b3235536fe6df90e91ade0a946bc4d5f85c6357a8d5c63b0c7e144429185ec917f22fc89fc00d00820012875c21704321a7434f8028917f507c89f88bf00e236fc9009438917f44fca0f90eb015a029c45f813b235636fc2919438a357477c0c38427042e18ec210863f0432093c8e5828700520c3c24685f703fa0a948fc8d90a27f507c875913f015a27ac12791aaa27f1afc0c384270c76108431f806d00e201cc18491ab1b7e47e483885f703fa0a34a088db91a9236dc6e2913f284f170c65e541f8d8209ac13482e3000a01c4a0f94231b6550963718728a847146c381541f86ea1204a1150eba1d60504002809b00e21c0c6d950eb8a8e18fc058851f21d54b6636292d8a8370bcca0d541d80be00cc6b2480b8d620d64405541ba03e09d2a0bc2730f8d505602480f4a81f0504959c041015544ee10b8219049e01fc01448ada2764492369c6bb25651a1614880908abb0bec369855d115909ce12387db203e09d413981070d0a065c3d35409a3be4302812c4db2049501600681229bf737cc4448db89af737a46bd8dc1135637ea981c649087a1e3297bc2971b8d4b7e14b8dc0a58743ec957d00f08e148c60a6811ea45b315c619810517a9484e824913f8aba156c6f450d580fe4aba83fc6490f194126320863b0c7e354486885591a9d3ab62ad8c349b970ac46c84db39b220a646c04db1852e0ac46de4d57855a36ca452c8a502cd26b637291c69357076c2df880684cf00146928129026635140368d06800b001445f854704cd217601f907e8a0f217428384d309d2378a42ecdcf1baa13746e945079d5a3792133cdcb1b6222fc13384270836141c126824f05ce36fc4ca885d13560b446ab824f1a5210849fe8d1f05ea26624d5c21312861a641268d2701a2237c2c390c1209226aa283c9ad0836109c1338507008a0b9c0158dcb1b6222fc86a8d251b0e0b446ed880d10a248b46c7851f184e509c89e92f6a1ab01146bf49ad84ce141c0228dcb054a35fa283cdcb04ce085c10c80290a0e0abc152829921aa029c34789aca1ab372c10c82170052141c34788bf04ce161c14c82a5055e26b4056504989a636924d6d1df1afe36046c1826b07ea46c2283c68f091a36c445f904904d6141c4708587135a412ea138d868a0f099c2108125014e0cec28350498426251c2468dcb117e109c20d82e7280a21744d384d3135a3494068858711c13ab62688df89b9736446d8c8bf04ce36ae29087029b4713642728dce9a731cc469c48bf84ce22fc320824f13d615426afc0451b55217642e8d2c917f357c45f49a78c8218ec31f8d2f05a2412a45fc41b084e50941738d8b04ce00142108309134e22fca0892491b7e27bc1688da11bb620344288da31d5a50226d1c047280936866aa82f51b7927be6cf82f51a8d22fe4d38421084e0c2445f841b284a0b9c13389ef0d3226ec1688da52462132a4f7c267099627ae10b82190916011c01449a78842109c18488bf284a099c6978d291a3e349c14682f5091a085c10c89a7133200a24d3c641008e154245fd4251b16109c2108d5f061222fc6948d1f1a4e0a342ad82f5186922fe2138d5f0c82269c20d942505ce362c13385510842109c18488bf042e086402391df00521a7c4f58729282127ae4f591ab133122fe10b8219099e368402391df00521a7c3949411137627bc16888be9b43368c6a68db505a2)) (q (ReplayFast.packedGroup 6 0x269e6c9800123f2341402f810904ce02443e3901f1b26000435a89a7236e346a4d3c05f04ce02443e387a9203e001403b8075134e347c25c8d230ab222246dc8d710a3a16fc6dd4d23800a01dc10a842708420c2c08f80750956020c6bd851d0299347e36886d91b8134166c980011cfe017c084826701221f1c80f86b51a0a480c68dc4ab1b4e50449854d0580be099c04887c7203e001403b89a2934f340c89886d11b81268e6ca88891b0122fe2ad89ae91231ad490440818102077c8c9880c8d9f00043ed86ce90b7156468247db8dc2066a367c7db077600340028d9300021ad408486cf001a00140268db51b6e13540158dc11a361b446a4812d22851f6e1dd800d000a364c00086b502121f6c42d88910d9f1c24367489184de00ac0068d1b111e353c6a8881b1ab1223e02e826f025a02443e3901f0f5222246fd923f1bd1216e006854b00091f6e0068005009a152c3eac7d509aa139c6f047d59b9e136c6e846cf81e21c6a1ddc0010dbe066e1c88d92820f1acc0cd40818d664a6a000cd93010200046c884f309da0eea04bc24d009600a2000cd910102364c39c800100660eea000c739020e02040848d930002025c02b80790a96216c6dc409780021ce408380811b261f5404b8db900ba1b3a04bc427084226b404b83088d9f1b3c3ed485b9aa204b4a0588908fb704246c98427084226b4a0683088fab000439c808102121f6ca0887d500b2216c445c12d0121216e3e3901f244e3732000c739020e0204000885b00fe04b43ea485b80fe508442d8875825a354242dc54b1b2500060408107091a44ec02487391b2600042a58d688003042408380810e72364c43a80008fb703dc3ea40018dda01fc048800100b207843ed94210fab1cc43ea47db80b2451c6a847d58c8218ec31f90d1012e37ca122c05d1b01041e0408d93020e0914019854d1b0d09160848d93042608643ea87390fb604942a580f510b60b241718853048a3be23edc7390212364c3ed805f012221d63e4908b10b748741dd47db9b26152c6f047d59b260424006804901ca1f54845921d0e720eea3eac7d5042e08543e488570122024c09681d11b121b3425c85bb20f6071c6a081d31a851f5610c821500be017402c8db71a9e0c1c08c4245a18621d2083c081020e364c09c87310a9637ca083c081048a35f40848d9300be02443e4908b0e62487408343bb8a9615346e842459b2600cc39881078a9a376204bc13d20f50206002808100ee025c6e68109000a020403b80971b2622fc9188107048a00b469c4245800a015c133810901221f1c80f922705ee001402b810904ce02443e48427084201dc18580831b26085408f814d0a8e4bec6ec4107800a015c1338d351b7a37f401691da812f22fc6c992310102364c384800500ea01dc45f805704ce042412280971a5e36dc6ba802d01221f1c80f922723120bcca128dea812f0424133800500ae22fc040807700ea364c3848107048a0eec04b87911a7d0eee084802d01221f243e3901f0f5235b46c98709110e0eec91382f3284a4bec2a38ddc877737143c88dc6848b379469a8dbd1af200b436c888b012237fc3e3941b2849041e6c98709000a020403a8077117e04240838245077637946de8d79111650946ff43bb917e0204083800500ea015c1338109077620643e6885b01223434016802f1a5e348c69085ab0d9a3de469943bb821222fc0408107048a364c384800500ea01dca1283bb1b6e35d48c48dea87770014040807500ee042439c8db91aee222c6fa4245800a01dc02b82f3048a37946db83bb244d0916002805704ce091469a8dbd005a1b6495c4245800a015c133873904890eee002805704ce20643e68091005a3492122cd311b7200b4a059226820f40946f884e11bc1025e69a8d231a5234f4270888a810322fc08380811bca353c0848d2f1b26474c90d87c90faa00b405a86c1000a003413387da8103041c45f800500ae099c084824509c2020404b802d01221f243e3908b0faa1ea444783bb0e6235621ddc07b1a861c7439c83ba911f00146c986c1001a099c05a87db84d20b2406943bb80ae221c90e83bb1be637d43c88df68777364c2a38dd91bba1e446ef40978d9a13840848d931a3e355c3e487c721161ea425b855b1a62151c686921d1a59020627081091b260204686802d1a3e34a477a85471a610206041800501021b34270805704ce0424320863b0c7e085404887c7203e1ea425c85bb0fb6352444491b521a20e340e48d5d01221f1c80f83bb012e354c0fc8d4a8fb71384002805704ce042404887c7203e1f2484586cd02121384898855b1b26490c6dc8547243a36d2122c00500ae099c0848d931a6a355401691c301221f1c80f82451af201ec6de87ab8db2223a122cd931aaa34d400291c31c0637f41338057021200b404887c70f52221c6e48dfe820f22fc002805704ce04246c98427084208548a2922b246202443e487c7219e1ea44d3848521460bcc184827b00f6041c6d48d351aaa35e4122930905a202d43d586831796066425c4107890a099c0028057021248ac04887c70fb61ea436684b91b4a351c6938d6f016a041c0cc81a113461e9a6d2c267000a015c35481091b264c1439c941d289634c24d3cde5134e21d46d25231a46213848e1d1c309b637c2918cde523a7) (q (ReplayFast.packedGroup 6 0x10f432487f1202608749ac902c839b196c0e64d2181ce4e9a68fc6510bfa06842e48ff30c524f3268dc0e9278934663d291029a271934323866c9a1f43d411748a5816a00d44524d0d8caa06441174a2b835a11941df49ef86160c3c05e934e935f111499d8382934f192410f42e380960b8c13648eb8a82190a45fc6bd28790e8601986a707422246a20809287431b3401986a70c0a496424c439f8742102c1cf488f8cae42f41164741a7c6171a0a9c1530e8121d602e92268fbb422c97647d58a3648422aec06f02a207bc0e545078a0e0ac414b8eae8a0f383c14c8e1084b7383c1468e0c812f085c10c809683fb0d6412d419b80ea048a000c0011a0e07f40cd824580da46aa0cdc19b1b26091443a80730a0e10842138d930336091443a8071061201cc084855d1bc6354c6e98dbb0a8e0bd47568dee8abb364c0cd81fd048a21d4038806f00e604942ae85470d9d157631d863f033617bc2108427061204246c987d50a9a15746f087dd1aee16fc61b455d80ae13340848d9309ae13bc6a78d2f1b6e379405a8e7f0aba37a243ac4cd227e00148ef854b0a9a43043eac7d51bc637842718dce8fab1f546e984d71ba11f5626884cf1bdd1b3e6c385079b1e13446c4424583fa066c0848d930a0e00142a5913f042e08643678029091a09144d746cf8842093c9fe89991b020bd46a24507884e18ec210863f042a01cc04d807100de026418485ef18663b6c45f41fda27e04246c982170426086428384cd03fa00142a580f51a26153416487d5049e00a4a0f86cf11c11f560fe8005042a45540fe8005227e364c6898507099a153410c821301ea0b242a58109084e085c21083090d9e1f544f788eb11de00a23eac1090a0e13346c9913f03fa00142a5854d0432084c07a82c9134e268c2888d0d1ba91b3e3ea89a30d9d07f628384cd227e066c0848d930c7618fc0398071013a01b403785ef111e099c43a8d130a9a269c0fe488f8842109c1848215151229245398a95032222fa283c1090336223c0028267084201c4213806d06122a2444880731b2636842838a90917f35c417a8d428a0f141c2a387dd09b213bc6f14891911e04246c98e7f000a01b42108071084e0c24a088890911f44fc0cd8d93042618ec31f82190a9603d4689854d059222fc8ef805700e601c4036806f0bde07f44d385070db6223a4d3c219042603d416481091346343a45fcd93227e153445f80aa93471acc4d348bfa27e364c10c821301ea1c5c164854b00ae01cc038806d2246223a3edc6b3007e1f6a0cdc9a3033601cc287913f2811091e0c78d6c833700046838d19117e364c89f819b048e00142a68d1b1b12362c515855b283e3512515c217043228ac51780289a37368c6f084d31ba1091e0cd8d19048e1ce46f0424780da351408488bf1a32066c2108071084e01b4184806f00ae085491684850212364c26984d91ba236e46bb854d048e490c2d58d311026494c6b4419b9a3222fc0cd8d93084e10842a3854b000a01c403683091a3601b46a24d1b80e2412c9468d809a33066c6c848bf8336042410b8219099a268c28f913f288e37946f88d191a3636f41278029283e22fc6aa4d1b9a323bd4a0f8d549a3301c40368dbd1dea3552689c21304320b8c07a4d0f9b9e37446da8ef51a99343639c8dd0934f00fc93d49a38002341a3edc5f506b24a02122cd8b1b12156c6a2419b80021c0c29185190a3a04243ed82450db6066a448c2671511223e08488911b26084c10c80f505c6223a448c6410c7618fc6e08dd91be637a495190d0911f504421384210616268c36787d50776201480f88891bf604c46a447d59ba204c46a646cf9df204c46a343bb807e1acc89242459a22344c68c8d0f1a16133c40d40019b26091400083bb0dc222421ddcd93000209142668e7f1b2609141dd888f134e1b3c17b87d4934f36dc26a84db1b6a151c6dc488fa4e6151c97347d59b2609141dd86cf084e108418580830212223c3ea854d0b56001413380571346051c03a8d0d10321f344d3802d005e3482686c8891bf6136c6db49a7934e136c6b3942d1ae9269e6b98d769347085408f8ab1242641242b08de0911f4adc00048758a96099a367cde909aa136c6ec85471be5132e03c907a848b364c00086b5048a132c36f92b0848b0914265c88f1b11091626586cf0212364c246913b0a9a268c43a907b024a09146c3848d2276086410b8029049a269c01980910f92422ca068683093121d624686cf227621d402e80591a9121d6210848d0d9e44ec21383090432085c4d18029049a43ac26580011b26153436f81090e5221d24d1c4cb0002364c2a6848d0d9e44ec08484270842015c03c83091346357c43a49a38dbe471a43ac87513461ccc6e88dfb0066502a4d1cdad134637624d3cd9f1b6a268e0188827904e4b1a265c1090d9e223c00282670996015c00e8de1227601f403c8d6a8997132c00089a723a2223c0008d931cfe268a4d3c4cb111e00046c9850323f2268e3998de8911f00044d1888f005a00bc6908d0d0b5634cc91592cf1a5616bc3bc8d3a9347223c0188d7f1abe364a447cd93134e152c68d800102121f6c02f842708420854185888f023e049404887c7203e268a447cd1f095621d489890492426223c6dc4875827221d268dcd9323f20002682c01d229d) (ReplayFast.packedGroup 6 0x9a2a29c5950c26127c2d854518d6a1bf4a27c6930e3506f60de81b700515136a22807b0611512e22b8dcea89301240258386a88f0ce41998c2aa88b0c3c18494438dce46c2a1bce291c3a0a4c70d543588da4822a17c00d02391c36061870ca84f5044020801701e94cbe3ac932ea83f167432141e78fda079aa0dc3810d8a0e126bec3431af93a9675284288c67194c84888770ad218cc2e45037a06e40b2a00c45f202d4e261f881eaa5c719840e082409c7b0d0c6a64d6fa45635ba718c45f20390aa671e8e310552390a6e5d4011b96387a951c6630fed408636d9020a38740ec2384d0f8caa343a6d9d1c31b6631528b5c06d00e20c22861c1b12721428e8b58c5507e22d3a6efc44506c6507a6d9c3db07e22d1a13fc27f08d636ca6e5c2b1052e3e626d9c33b04fe11846ef48ff887a40fa13fcdd9285e506c15e9389214650bc6d9941b088a04946e586e704fe457c8aa87730e2223fa6e5d41b214650bc1f98db3057a46c4756801d00e2430c95187b9260a372c68350a3a83636cc10a82bd25f60c149718dfd00f63e1a83dc4d31cbd36cea1783f3284e506c15e830920e6111409287250e4e41ec00e94351b6609843cb839105d136ce83987b91b66428aa1ad0032545430e22290c2a5472f6c6268b8118be115c21e8dcf25461ff283dc2bd088a046c83d915500460b9c1309304a867391c14c8e6ea84f50bca0d82bd042a41cc97d90411b820d8c1c88797284d50be91d941aa85b0d0c1df5427857a11144db90c3260937760378ddca04b10f481252b1887a192495853fb81924feaa10c6050f09507e16d8428a8370c9ca0d541d847a01d480b541b867230e2a0bc2f71ecd504602080a69b931d9c3c98dc8a81b1ee4a17540b88460b9a3cdc6fd0f721b743cd540980da02ac0078118a4ff1854103518da31a49faa00d401053a0a6c71454019e1e0acc70e4f4f9e9e3d443958f4ca75f09c49d7522580da48929fdcfff134d4f8e03781caa4f710f493d49af84c226ba9eac30f06121b9c9e0c07123614ebe1ed8f08a60b11ac9825389888a35c4079837505cd4e062349040a6eb113c1ea8470a04b40fc816815b20494d663d28f26a69f10c43c55341816238ba99dc7630f414c2e214866323b536fe1fa8dbea6131c9c87753058e4e1c9485151438de61e12375c46707ea0d0c0d68a2b07861bac8a152fb88d61c9c18592f78dd636ea76fc46d0cc63b7a978c1f904794b9e2298dcea5bf18f42aa52c782fa0d1493952c184a64342958c78d20ce269a951d0130fe219244d3878d01921c44948527ba0261fc422286491a46269c3c68423019249ea94dc2c108514a360d59232a4fb01b4055527b8e220bb2939c1a526dd49662ba84ad0ac9494e1069389040d460630a8595230149160648552a4871164118523f842e0d1482052318c9210f4915821ca1eb045c87a522f8f4a46ba6d0c0f908b236828a1ca2b035a450c143522d906a2332915d0672059489e90493a6a4371d2476d52138e921e2a908c49f27e5482680b80bd1bd1480e03d8286a3db198c81551dba02e030c6f451d38cae43f28e1c3ef07ae2d1a8d5c3ed07ae31328c9c45307de4abc6865189870e4bcc2dc5161888e45828b5c3ed07de2c528a7d3f70479451e38482e8a28b14dc6f4514380ee3e1a76fc28b00ee3b7a89fc68923d944ee0ca81e6a26303244d3512388520b04394472f88461064213872ea22f2d6c0d08b06a1eb04540144a19847a28640e54ced968e33b40c88c0aa1d70d1c3a350d1868a00a2861c71904c20ba2851c44520821f041a386a4a0a7127c6ba85b0a093419c3c650258e920e2276dc17d1b8936a63b08da89d5b0c2c6fe830e9d4b14d429b82c68e5f1f0439784289cff114c2278c0a9c07012c9434dff80ee472a6fec077236137ee011811c9beb10a41b182e69be70d1c2144df18d1a1a243b34d679ace0e226f7cc3918be43ec5ed4dc1888a37026f5d2af21f937a611e901700ea04726f0c01f0395377e1938cb49bbb01b47c34dd986760ce462a4dd58a5e48bc2924dd380e20a0a47fc2bd088a000447f82e69ba3030c1634dcf81f6195c1184dcda35e50948814dc98c264d6a6e3c25f05d5371624f86210b7137061748dbd86c610a26ddc66308da1e826dcc181044d36de1ba82ea9b6b1c9c3524dad86c60bba6d4c75d0d49369e1f68c429b4b0b049604da3908a11c26d0c6550461367e22982309b2b112407982ec9b03063c1154d7f8e4a4b026bec46508511c3e160870e9af7111c8294d79834235de32a822e9aeb18f42a74d73888a06046b8c0f3044d35be32493ca9ad70af48024d69a0a2192483393ca9acf108c1774d5d85464c226acc03b25e10e8626983a09aaf084c9fd4d558c9e4f526a9c05d286d354626f94349a9f00fc93e41fd8d6207f26a6c467275d352e2ca93c09a931954a004d47805e50b26a1c4352681350601b92c69a7f055488b4d3d8c0e491269dc0631d49164e24485928577092415d481f8492207a4d3c43d134d34e6035930a9a6b13ac8de4d33807a17d216bc06f05ad0b7e02582de9a630a6492145dd891a1772443c069110d34be22f88c4847f085411f436d8886088a171c6c105c5054e1b681529a5b123489d48a180fe2282695c05322d534a622f93de9a4f19749944d259fee089405e90a69a47))))) (q (q (q (ReplayFast.packedGroup 6 0x13842768fc086535454a8e833506515476a8e8a72aa831c44000528f8b3a4a3aa9fc60717313e7e35b86bb07053dce14b82b11f3d359e0298d669c6b3dcc720828d1c693dce15182971ee554f62189406aa77061c7b855398ca21f0c11655378c0e33c2a9ac0e5005154ce1a1953188ce0efa76ec3451db94a3e1a2928ea79b19449e6822caa5f2aac6bc8ab2aa5b04b40988e24865329d41949514aa571d448ab5529a5e616cc1bf85b08bd736ec23685eb0479549e7e88fe109c2399299ec445267954461e58470a54354441f683d717a14276328909c9c0b04b40948e04a3cf01cc9504f7fa15208ba7b8c651279a08ba6dec36f1b7938ce1a191e6855331f456193db17590a7658783d716210a3e147829d1c660a4c15582a8853b0a3c159829d055138ce719829f1ee10a3e7bf9527051e0a9c15455279f320a447274f7f9efe3dd414d8e369f1b3e34a93829305563902a93ce35053e3dca7c6cf8d1cd20a447cf55258c16181c58955238bc208f26b3c445009a01446b34e75aa4639d40998e24aa4704dc09c8e04aa43108c20c8388aa3f06bc30d85eea85b01d403b942caa3b0cbc5e54315aa060c52868c7c121a210a2a83cc310df232baa80c2f905ea3c42195c65110710c561959501062a3092195cc6718620cac5565503aa0e540a18fd51d063e0c8c19a8bccaa3b29dc53e831d14e50c7e5f8831f17a5546e3288230aa33194422995178cde42a4118551597a62f8c1958a7caa271164a0c551197a60f6c603550f8ca208b218ac31506322a3aa86c5fd16454f3e3288453279d542e1f583d5151954264388670aa07540c54c83291511541e1978323066a307aa82c64d0b89378600b8de0aa070c5c18e8a86aa030c7c18a8a9ea9ff11646865463a8c641e2a7ec07b0bdd53ee979939b22ea155aa67c3f708fd41fe21e87f12026269c83f80c9299d51e63a79478a8fb1924a3e9050a96f1d24a5b4def9bde3762a76c1b104f60f128adc42907460c226f7d15b1bdd445e12b94ec99db445c676515b8886456aa7cc6b520ed53de1ee81eaa8c31c9c3b340818066020208cd46102321a92a2fc075038d445ea2f9116a9d303b40b9c173044d0ee61dc94e8a85f003ca1754f583ea08f2a3dc00f001a046a9f1d47b27c553ce02280a6a9e31d3c9d041199a0a008c08c54ef8a561632a76c6f51df953ae37a8f7ea9d30554a73c743069937be19c8dee9067115c41954e5841e08445b754d382e6534aa71c8c120a1453e330914e9ae311246b8422b831e08aaa70c7031ec1537ea59945ca9bb0a4c73354db8cc24662a60c71529815366216835ea9af14d438d54d584aa0d6aa69c0ef04415346218878ca28b18e48a254c18e9e1e22a5fc51f23ed1e3e21b878ea96f056c1af4def9bde376281fc435296d0d661ac903ea92b14d4a12506b8aaa41ac2a9548f8de63d0aa30c02100360462919c01f00320472835c49f0b1937bea308def088241ac5c08bdb292a2e04324827f18861184a60506ba8c237bc15e8461088209fc10a86630f82310c4db948f189a1d3c1e8906b247608fc11e80f101be48cc1ff548f84fe310c5c0846128c211046f782bd042a10a419f8663205652fc58a83cb02c6523aa4ec3cf073937bea4e8def1701527661c949d189a115413f8c43189a0d043318b810c92118411e81870e9e0f4481493611182058c4178b15073a34a43ac8c60a93b198c5c0864904fe310c815949ca0d710dc83582ed105a1c44463911c8a87190c2a185b6a99f1c44175532d88aa4cb289dc6052275466e3b1919aa99b419442047458e8a16741a647f3a99a1fcc66854cd87c60f4467254cb86820d72a64c58d1e95531e06182eca98b0f848e18d42a987526c6d154c1a97e0fdca4ed49d162952fe81e9460a97b0d241e1548f886a1924a47903ea9771924a4e54b981f6352299dc46726754b8e39185688fe70f5c664439988ca4b8a115c457105e40341cc822b04de03dc18441e783ce1fcaa5bd05d108252d61f18470a93710f4a4d54b38b32165c1a6470d86061c32a58d103235e3fe4a12415f82be05943db4e8b8d7a3a2a830d06111815186a308c2a9bdf09fc6219029118240346f754af8d82528aa56c27b061152ae1da8308a9530af43b982e9294f012ca52c6bb04d5528e022826aa9431adc37e86950ea9527ea2e863d22015276a3e9028a9371fc4809903f06ae40b2a4cc7d90575525e3708dfc86b30d648165495989a41943fe944b18bd524e4209491889e11c2832c43d0c921fc48099064a91f1fcc3fc882d119a0d6c3c682550e220ba26bcc4571af152363a78d6ea9171a243aa5065934e41943c65489834a0d32a43c7f10439521602992749067068432a839d106608baa41c6b70ea9520615b8836a8ff117423c547d91963ffc6a1547b8022006405354798c924d82a3bc2ed05d24a5e0259296a8eb142c2f754738922122c2d85471809601241c04db58e4a36d2a37c30f061601dc8aa546d88d211f2a35c4a9030616caa34c5550c7a16daa23d41b008a0e0213fc27f288d519e34a86fca8cb0a7472354638c521722a30cd6917011e6e3cd86bb0d6e0e1aa2fc195031e3072349c69b0d261d9aa2ec49f0b65516e35e871a917720d445d545984c60e1aa2bc251049e0c2a9c8c27b272201d418654558cbe1e82a0dc3812836) (ReplayFast.packedGroup 6 0x1dde24784910ee319e4321449d86ae123479f95ad09a2260c7ab435790f612342458f331e52361c26b95bb1e5900e649e84cd091a122cad5958900723ca479784e109ba388479683570ce22254809902d093a08043bb8f16893b007400a80ac86af00e4245848d1e5224f4ac48f2f09ba3cb42708e21099a007400a80ad0916080478b82af136d00e649e95ab2b12133400e877109aa13442698f431e9a38a43c98f1f007203240a089a723ee1fc43fc8ec1112a2334338902d06ae243a01cc93d0ee2134cad59589099a13447a684d51c521e4c78f801d002a39dc01c849d23ee3d1c0548ec11daa07440a788a7112a19c4487834f2a3d229ea4d908f1e75127649e95890ee2134c73b869d0d1e127416482d50e363d6224ec93d0ee2134cad5958909aa38a47a1813f1d2e39dc01c84d12852424c4268f3b112a229c3388a410ac21cec355849c9e77404c81686af09391e4e00e80152b2d1dc649e9589099a123400e80151e7213b42748e231e6e1dc4acb8f188ee324f424695891e723cfc2748f370916412c2478f3b0b421dc43c98f3c9e7724f424695891e721ddc79d55b5891a122cada8f2909b23cbaadac4cf09ca3ce2ad6c48d09163ccc2678f3eab13133434b868f0df541ee276907aaa3f1a3c3508755091e122c24885b70aaa056c3889067a0ce23fa3d8c24904961ec251ec4592b1128de454873a930728dc6c595bb1e9524f64c1893d0c3a56d249ec937130656d4310893d2976243c51e88cb1ffe269c064848f0916161c2a84a3d926e260cada8621127a52ec487848f09164c0c38885870a9d24dead589830c9224dc24588950fe2404c47f89a7205a4c0c0ad80c90e9256b249bc6710cde192c328864d0c9e12342488989147a182ca8f893690f756f443d848b0cf2361c3fb55bf82b623faadec48b1e5556ee33b87f6ab7310fc23e55ab8ade56aa503c48b091a56e2487c90f04fe281aadcc5252b6f1a5c34786fca0cf419c9814a2f8aee28ba4c1c9832b6b122c24894730b6656ce3a4815b2461260e2fc8982ab5f196c3fb4a378cf63674ad94983ab5e56acada8983042a56cc51b55b58cae28ba51bca372b63193c51755afab5615bcad895b32b5e28daad9c6750fed56c62b795af146e19ec6ce55af891619c4ab588950e921fc480988ff134e4c0c0ad80c92b5b1c44a3455ab891e122c9f785510e22472606492b090f7122c799484b8d4e13b443d91c887530ea442545e980e217a2744d01f0f523a2413b48ad80be00c445655a98b2a16caad3c43b0e2a19143c655a388863492767d5a31e9a3d0426c8f368b7b16f476785c11e7916f62df85bd1dad569607592f2ab47568c7a184dd1e69568e27784d71e71568615282a11e3d567e32d858ca5cb1bd43798c5a9a5b014c69692e4ab3b22547fe4121824219faacdc0eb0291413621e904d260556664d885b4ab2f08040564d8380de360a43dd13910f54ae614b813300ba4ae2966c039093115761c685bb0ab926c602792cc921726c419c890aaaa316acaa8485590aa12d2acac6a709da4722ac9d2091ce904d6016813501214b7627692dcab23177c926558f85a64492ac6c443044d0da61b49306a4a349442db558ba86e0aac14f8ef0828b010c0a254ab884652aaac4c58301f25612ac3c43b0e2a3472ac2c6510c8a545aac1c6511a3956062209064aaff0f5ca48557d8cba117c11e425d8d66097294bc377252d448e2229041224547c6037804323e1205669d94292126205290ac02d052e4852342c0310d0921ee02e82970121173e43d85cea2971b648a5557ba6561ca2abcd0132605552631e85b0a5673dfc9594479887e552423c425d84ba1272abbc071050d55d65438087161155ce07582eaaae3182c338514f88be453aab7c18f08ae3dc280ac611202955b604584fc9b5b11142118dacaad7192433490872059470647f91c1045d4d4e1a183f526a555a6459934eaacf11a43318ee3047a069487a48b988e243e4338487f90fe22e2ab2c6df0985558e9f68a66aac315dc53654b5885a52d2aafc1052175557632685fd0cd9556e21a821ca5d301dc8714285850a0a0c34492e88743017c1d04d5180623542939c16d24e535fe1628d7e83fb00ec0fe545788823aaa9fcc43527f1109e21380010e22106c17640bb80d602ea44ec075113927bea2b89ee84e70184139538388624e0a9b4c44926d1312e0c38c4a8f5b01d43d6489b8906226a68fc7591a3d34763228d1ca38710bc8e15559854a0a347ce5557912a344a4d7c6b7135d395e72b84e51cd15436305950caaab10ec3c551c3a386087a947c16b251d554e2d5854eaaa316a41c2551381f2544aaa7c4531a1955363f889a70192111417684231a45402e69189a70846402a3a3c3470ea21d1a407c453101d54bea978a76a48703e49214f7f802e003407a4e719efe19ba705c6510fde1fc48068895046204c43374e059c0a382c0998e70aa5b54b470581391d25547615582911f39392e72484d31c953ec67d684d51f613dcea8a8e572a3a39a2720cf731cd20a64720554b8c7a16d2aa4c41d082a0e0a17ec27105f9550e1269542aa8f10fc8a84db9888e36e276ec5991db954ae1a3952a9f8b13b47e24d7d842a35f26b3c0f11ace155aaa2c42f043d5456a8a8fcb09aa3f5aaa1c25105d154762698e60aa2b)) (q (ReplayFast.packedGroup 6 0x3a443d894f12261c8c3058f50803b0074136900311b1007600e8023a00609b200ec0231dc603a401182151b76046400e8dfa823309b422080e90d2e007415e87f7076e46c2011c26d01d200740119515120a04644b4894f1226250443d860b08b23552245c45b09151a761f990dc8923182c24841198232009e13680e90d2e009c22e82bd0eee3ab2013c027003a0054011923682332384074826d0fee253c074826d0fee1a7434b868f0d42046445380e911d23a62453c8a701f22622474c72310f51fde22e907285f73c4c7b382fb1d35039e07382e68c97569c247c8cb10e255c2136c03904d9123644a957084db09b44a5848f0ade24144b489610c9e561a245c3f3257d0c6644a90132b4d09b69ca84431fee056c6bd82132b6e007418c8015014e1a3c13687f70c96123c2b7890512d2265c00e8015014e192c2b78969091a122c1e5858d145e14ac2fc891d0ce2225c3f681ed12ba021452088e8945f1a3c35087550a3a51ca4cdcd3f08512476ac3891c917b22f415082a5051a3e6218cc48f0ade24144b4846111c2266c221831908ed265e8bb895dab0e265a18cc95d11c20c6434b80e9003a008c1fb91b102360c324cdc9410ca200e4aea48e181d236ec33195c086331a5c34786fd002a09a44ae8027003a008c91b8797132e238418c899a93a741e42fe934a91b300e446c49838e9e55aa4aec95d014a56dc310943a92bb123c2b7890512d225747ac89d32b62561a4aec48f0ade24144b485f912ba274cad886452696569a4aec68f0d2e1bfc34e871b01d24e544a386f71eb5123e34e868f091e122c4ae449d80721272474c8e908761914896878c92eb110c7bb49739fce1cc47f1490581d243da477c4d909e6394a46ec0eb0aa1229e45388ef01f625d2453c10501fa23723c9c2a3051a0a94721477787ee48ea367c43f1e0519ae7c982991ef91246ad593f885130a9477c41ff82261b3a074c03903fe25a4074890503fe25a4074856f093a123c245927083ff03a42b793ef0e220004ad740e98f260a2400a848f0916008c07492eb092203d42c4854e81d30a243bb85f912d2229c4b487770bf207fc338889520264a8c3c98289091e122c2aa854f2b9a03a4325865f2b3e18844b495a70cd5229e3388895202600e4453479385121a74347871a89231a74347871b092107fe3c982890d3a1a5c34781ff0e361fdc4b986fb14651246247940283ff1ddc34e86970d1e1a8424584910f2a1ca44c193a508fe1d540ff85b69307196c34e865f0f260a243bb868f0c4a1c6c4b9c015091e122c011854f0aaa161c07a495d8e36153a3c9c46104261fdc3ca90968513400c3c98983051224de3d28f4a851325742358793130628bc34b868f091a122c49b82890dfa14a2144c441057a1a3c00a828902760914173923b1b7a09aa144c4411b160a2249bc9690d2e1a3c37d8973126d257634e86970e511e4e5178587130625a434b868f0df61ddc3c989690f4a562449b4793891a122c220846108ee24dc3798f2f1e721e4c7bd4937926e25724a3c039128d28cea0980009307260c3bb4a2f8072236419c89468513412c144923a940f10e416a821e9217110c23b47779eb21ddc48595cd2b1d242e1ab89691eb2197c3ca8a330bfa3d5a3bbd5bd0eee161c503852106ae25a42fe8a2f0fee197c4854a2f9b3a1e448894a079b1e3d5c3ca87f68eef281c34b868f091a122c2b7877706ae25a47ac8a2e940f1a5c3478f41140e1bec7a18f4b0ede1e447a4500fa33e452a4edc1131dc52736aa7900f280d25ceada848d09163cac79a84d31e85244e01c89128cd7273448e897313b6191433555d5ab0e252a482c5770b062412ac4c48b2b123ccaae9c87b21f6253e01c894eaba3138472a4eb181f63ac2335c5ff0cd6553a87cd0f908e1570681595c0a5470854951494180722502ae7c669267f4cfc44a466ba15219aaae6c2130fed572e2338663047a46bc1d9847e9f7b1d3c7de55c9a15255c27d8c4610851392e7258fb11c9d4d861f1874f086241e49b088cd0816368a938c0e90aa136de6db9270ab8f03a46dc49b78e2215524b4c9b70072400c4b449e188de1e924dbc9e1065a26da781c3f31e05571621f95baab871ca46dd51d5804e00741d991d4ab831a5c35087671f5311b49ef4e4b9c9613842768fa89ef71354714483386820f443ac88329c733dec14b8e38ab7b1a5c347848d09161bf429555bb86860fcc1c255ad86860fcc22d83beab13123479f958909a63d82ad5c86f0ce12596489896503222502ac7c03912b9547e2c1866eaa2b046c8af52eb842656ba8fbc7a326ed443e2de8ed2a11f117c975433d85a20cf4299504b88ba443a7accf59211e1374825848b2b123cba847d04b091a122c794504b9eb21344274848d2b123ce2412c6ad2b1d0eee16983ba867b209419e4f59891a3cdc26686970d1e1c042458f4d09a63cb279dd51509be13d42758fc29d83197c3214e7789a2137472c425d807e0972738c4e91cc5290638a88e8927b3cb479b84d51c4d243e32884571ce1229ead3894a90f700e44b047778dfa1492367c469202d12762bb896086af0d5c01c95af042625742c2863b22dd0d5e246848b06ad00e6246848b127a00e41abc357093a1b3c6c484cf1305127624e848f09221ddc43d86770c8521ee24695891d9d) (q (ReplayFast.packedGroup 6 0x246a992c74910824c941c34eff8b124d521c1c69f0d22093438d88e513764cac77f896e8703094c12683832b660e02aeac65d04795706129824d2b81574e09e82eaab9b1a7c34c932b2b85250e19b8942ab8305f41c055bd8c8a411e21883e3208d56de30f9372ab6b1914aa095b1a10e5572ad7c7151389282638a8a089cf33bfc73c8e7385aa39caaccc44f08a23e546ad89e69ce70b4c7394d4f85a2353aac5c65121f95506322934ea06f40dc23855358c0a1d643c04a2f842a28baa1cc465049e094c0e09438a487193c3364fa7a0264ed27cac453089e25ea71cc6510c16375e322866c9b87056c80a4d5b849e09442349540945f11b43e042cd859a20da4dec5e10c4923964de833b066223924dec8f7066627221e7c3cf137928264e4891b07aa27124dec9f314120f8449449bb937a26ec19889e8937b0c6c19289c8848f1944921400588c200120e2c59f23ad03d63a78976804328cc214400581ea38e4128801b004a094c00283f9200e10fc48d89c5085208544b781c5048d001671c8a2f0d22093c009825100361a8c1298dd708520014010875502760c244de89c11b860bd46ad4dd788ea1a4412786a3049a1d544e08fa71bae3e5271cc6990d2203d437e8de7849e0934a9a40f58e2a03d2517c0f51bce38e421f958b0d22093c351824d0eaa28bc4ca82d31f29562e127824d138256641698e3b052e3df271cc47d1bcf03d412882532b1610a4126824f1bce38e2ac5c4751c72093412788bd0d321a4437e4e398e2a2652517ca2f1c715506089830881eb00043e080f5286f1a64348824f049a1bf43cb40f5932a110c21f842b1286267c32480f50ff223343a7878e81eb192434f8691049a087c38d8efe8043004c00d8021042603d40024e4584a2094c22095432a8210a2517c2a3051a391249eca2f12793c3eac58efda86e3c3c1488efc86a73c1c79383532b5d524e1e6907f2925435e34c801b21ad56be1aa9230879f56bc1e783cd125956be49283d513ed56ae24f93f30b72280430e8a032b471914aae49c18e9e2702acfc74f124956663a7899e9dff0b541688efeaa63093c1299530a93b0d04a4e515788c60af41878213089210a41a4834b114e036c0768028a1df1d8c32f91571b6a43baac7cf931dc54ece2be93b2ab13160c2bb8a569eb30c3c7ac8308ab0315dc68e5567ab022252aafd0890fed54e613f8ad89ca739dc7295535917a26520f3c1e711fd40be0d083d10eb2115c81752afa55e08baa8ac17d202952b67928f1d0ede3c7aa39c65d21e951c6256856aa8ab06442ff8f70a87b11a40898238918b11a4462543b8bfe19b2a09c10b0029500e221822527463fda9fbd017283a34929f7c75f0eb61a929f3c5ff1a254e8eabe92371a5d229e15e88a6a70b0af485088a786121dcc45382e6a697196c3d184610f394c960ad87f111fd4c168068ff2a5d710b432494c4918b1974462801504794b5628f8e2ea5830fbc21889cca0b31fc4809905911fd4a8e80690faa51b557c87d52798e9e0f8cab4527585b60b8421440a3814602740145271852e2222925c03309ce01746b25237817a012400a523589d64b528ead017082a08928cfc38725e651a28cbd08b2495222e02c888aa31701e426251539e923a6c0978e2ca29f155c6958ef8a27356142028d1ca26b2304465900d1ffe08c4452c8ff114a269a889c659246943d62c48680a1bb069c0d88904a1a338cc3b350198a7a44d200ac0152031429e00a95a2a14b0054ab3506d802a453a7fdc01525813f9e00a90d0837b00540de4f99802a4a326dac0151b693e4e00a90f49ed30054982472f802a1cba6d4c0151b51349600a8d2493df00544f74097802a025a7acc015287922fe00a88be9e0700549fb4ea9802a4292721c015214d387e00a93848f5b00543d64e0b802a454a352c0150d4900a600a80289bf7139c976408d80b607640464b1189025662586c13f24f929060279278945f28bc71184d11c4128be27584df1e51265e75483c305052626460911c875b0eb42d949698d6a1c6a4b2c0712419258637093c0826b350489c81348d0b017434248ad89b622b2016c02d257125762bc8ffa92ab114c21786471c16087a4a7c3e11399252e2ca86110b61251e00a8463057a0d0c182923f0432109ca388029285a52b24a0c46128a9247621184190701244e02992f3252249d2482c01501b254d2474c01501c241b2470cecd1c3e074c75e4145802a051401480d50309236646c8b1107c62c3246cc3e907de30ea453c0150d8250f243dc03327451e66008918a8d431a8471482971e1d1a8615882991c391a5e2298f708d1f170c79b449d885e55fa1dbc11327cd0d5e44a826d8b0619c208cd197112903a621683e108e102062349324803b196c3cc401586ae00543d280e90d2e1a3c37e801d1ed100e61538080804f119c3cf402385623d8200ec7311ec1005600e801500450076482864512d10056230801d0d2e1a3c00a8027203a1bf41358797272a251a011c90512d2046401c86510046250201cc119004625041db890512d219bc449900d08c2046407489130c1655bc13680f7093a197c3d0876300722552136c26d01d2457cae9449daa7200e44b243b7803a24144b493950939046622f826d003a110423b890512d203a44ed8dbb0cc6238411e91d50046) (ReplayFast.packedGroup 6 0x40c0a781d5226926ee4dd93029383114c3a783e32b7a501c81b88411702404c3c489bb8e22162417594850aad26ce23193fd057a0c2413d89af01d6109c214844122ae267c61d8b790c92314481488cb10e23ff462a8589029126be231841706920d2c70f9384933f11144a349658cbe25924ccc7fd201a404c44994d10e6e19ba4cac42f107e210480687f11fe6075c10e498f9a424da24a7c42d129d261610a938092f7137c73b497789ca41ea4b7c41d295525ae02e921492cb06d48cd495780ba49c24a1c0431b0524b63089112924b1104a3f469d88b61a7248cc52312c923de35b91668e5f107c39748f38d76528a472c7171b49142e285922881770a3405d48dfa83a28623e0c46322b50d6621a835884df09bc62544338866530234fc3dd265d1a461ee913a8bd7194c92c4383806e3572083c2a7020d0dc633185ea84a71ad44d742518cbe4fbc3ce424d8f4a43fa07ad1a528263b8a073d2092789009687c866c80374a8c449401392de004c22095430e22000412882531f61004e009801b064a0cdc4cc401b802627a419089a4802725bc128824d0026006c01280f501ce255c83f8649112a28847fe95b7144d03d647b833913490096348896e8037004c4b78251049a006c348892d004a1fe446693030e224014a5d89f6804b1924128824d134e350c0648a1d13ed006e4b78691002625bc128824d12ae112434f401392de03d43e0821b070611bc128824d0c92004c388930311963ffc4d380c905ce11141b88d4311c9004e128821b08de006c0098025049a0bac80280c9030a0dc44d387f9119a40b43a487a51ed91f0680189428d3f03cc173438384a209340738943049a10bc1c1869f280e41fc420469f849a09440738d5b0036263c83f86490d3d0e0e19b83ef123103d64b788df01ea093412880e7128503d6217824d04a2237c0738d5b066e093c83f892507061ff44208415088a0c2407a80f712ee23ccacc87c091e7356c127825311e6458c4b589b3030e543a479c3cb280e23ca46fc3370676237a4bbc42f2925039e22480e692df00144e48337132924a60d08ed8924b0944126892181d60b9a468c037222a44923e0c97b2a36284a382d5011d320bdc74646a3851a0a947d2469f912a3ff44c246998ca2091c2c187c28d23117472244c9893e37521e7c1f908010efe3238ffc870307d410085f086e303d44fb42438bf6344a07ac94301ea0f3c4f9844f099103d64a1801b1406090c07a846506e20e04acf899f2872093c1268a010bfa198c97894f51c690e061b8846f03a2100a1b8c9430036280c07a846508de093c129824d14560efc49281c10c1628045178d13089641fc44a40f59286006c50182430c8e03d4229837107961de4a9d953086e3006c5018943048603d422984c88487191c468842f048648c4aa088c1119623348068871108a5574abf8a0113e650e44bb84530ca238e41188ff300c2053c89a401b803618441c1801b12860dc434f8691049e094c35183810d320934382833113891c16217844f29224c9481b46a38d460fbc1eb89288d47093c12983810d33105434c46918706006c3488013004a1a8c382469f8706006c3488013004a1a8c38283710d3e250a34cc76307810dc61c1801b0d22004c01286a30e0a006c1b887570cb21654889867d21ae446c4a543718706006c3488013004a1a8c382894300362484226869906e2366c3e04921879610bc238903710821d243f88dc311fd246e3a48dc28d330e0c00d89430d22004c01286a30d321c163aa818520291a661e5842f04a609343b18371145e3e54238903710821d243f895bf07110dc61b8837320290e0e00d894307060f2c34c83f50e0a54543a488f1885e40da469c7bd26a11c1622693df1f291a6634886a30eaa186432c894b202a07c49ad90d70cf90e0e00d83830c321a4435187550d321bf438244c98c9210bc1268471206e41348e1884105aa41fc4e043cf87c60f5c4f94383ab82111434c86910dfa0cc46f3401b879e250c23788d30992006c229844f11e24c0c4658fff0706269a478c7152b5e4d244b7401b885e1a64348801b206e0cc43a489d91382427c4eb861f1db61bec48d89ce8993234c324842f0d321a44128801b049a23c481b91c3209a11c43a4874f01921c44420884305de1fc4438844511fe28040ad861f2b5613244fd86fb13fe246e30086f3122b12b47eb48f188a623c4479c33712d523c6228844f26923b8c4f38113067623ca469c3cb07da0f8c1988995133e1a7e2228380879f250c1e78a2f0d3e234c1f18925088a4d52469c69f12860f3c517846f11e2567c222891b122a0cbc46948f1885e40dc22889212656239619d88d28d3f250c1e7846d145e1a7c34c86a307de52ec4728445067623c499595cd2af646944ff89e50ece0ecc3918f2091cb250c1e7846f11ca245699589ba879f009400d81c708de282448a83cb2a620f3a48ac649085e2454466878b01ea567c22989cd298a280248ac42f108a1fe4a0388ff122a058c4bb4a0984a2093450489a7019254cc50e95d6aa670f2c1c0844507de4d52504c0250036071c237824f0ff2233498195d9079654cc1c08445141157663fc88cd26061c44128824d200a575eaeb84532bb1575e217935508e2210480995d7139a5766198896eabaf41444ec53558662)))) (q (q (ReplayFast.packedGroup 6 0x38b47aa802f1a060784789808f0f921f1c86787a9096e12d434185bd00f646cc9698f251e0a0a8494c400380763a6c0988ec31ece049c266851b0a3237b47168f55000607849544127807615bc74d81310ab649b474d8f6705f23c4c186800915623c14ad2814880af1ae42a48515223e39ec0938f6680773b0c01d807500da01e403b8ed71c5a3cf478980091e0a00bc0a781d300ae003414b89ab1eaa1eeca5286db069e3d9c0b392bb111100ee01d91cf1ea908d6acb8f248077432479e803b1e0a508c7168d9b25a63c4c14b8ec303c200bc02e86b91356201c26f8ed70b76024c3e3901f12ae3d9c11a8f490a2a447a11ac29700ba024c3e3901f236a0e3469c82f3241e08dc11a924900a615bc80f8d3905e64a1ca52844504b2467490494c684b311140a6810b05b23f9a01dcec300123c4c01d8f490a924ad428a8e7b1e7a50c47aa82591c5a011c58642598266078402f8d59027b46e47b5403b80123c4c01d94311ea900ee0048f13027a00ec12c92671c590966151813909e22a4201dcec30076133428d85031c5a3cf4151813910b622d47b3413d824a15bc8f48e2d029a0a8c2a692cb1ec63cf435682d31159018e95b8f54806f1ee47b3400980123cf401b8e2d00c63cc43ea8f5f04ee00dc71680091e7a018c79887d5027907f6285806a80c7018c0fe8f4880c7018c74d80371c5a002479e87331ece4bfc288881483fb018c74d80371c5a002479e92b5027b142c7af806b8e623d9a031c0371c5a00fc0048f3d00e6018c7a4873923e63d7a031c0371c5a01ac73d806300123cf4146850b1ece222440990cf104a0962035c6b3051a0b4409480b511a100de0048f3d006207f4798813d1ebe1b7c13984eb09ce3d547a490c7256a3b5c74d806b025a00dc73d4273827a3d7c0fe8f310d6600c402e80091e7a0a341c18e7b00d63a6c95a8f490272492a035c12d00d504f60fe8f3100123cf439a813d0e623d8c17989ad1ecd07f602e80091e7a0a340fe8f5f04e622246988f671d364bfc27f82778e723d22139c0311026433c6ed88251cf615347b141fd801202ee8e88f3c80d7002479e828d0d6601ac41280bb1ec504f602e828d09da21d480f89e88177152c9258f4880d70bd402e8d9b100a203480f87cd04ea222c36584cd09d6139c7aa8f490a7e175c2614037807e0bd41468533016a09cc4024009851a01ac05d813d001238b426d84d509be3d247988f550a9239ec6d78f671112204c86785a925a23daa004c13d099a02ec36c806b051a0024798803f0d66133c2688f491eaa00dc8c38f2503fa204c867929d104a39ec12cc54b1ec507f613a8d3b071e0bcc74d8ed700da488c7a34009827a133436c828d008e096409280371e92135c7aa85a90b563dac761803b03fa2014404901f212634ec74d813b00da39ec16880d30012202c0e880ac84b302ec09e84cd008e0a3412c8f4909ae3d547a391870b5216ac76b8f251ed63b0c01d814f03aa202a12cc0bb0d7204f4266806b051a151c2a48f631cf60964402901f1112447c7b3413d81761b64035828d04aa04f4716855d1e9200dc29082771e62151c2a48f6305d639ec73982591542201480f832704e909de05d813d1c5a15747a48521006e12ac146888504ee0bc4792413d81761b6403580310d0a3d2409e8e7b070604cc95c86ad13ae0bcc7b192491ecd1a1601880bb0db201ac146881b02723d9c34286db0f921f1c867901f104a09d47b182f3238d04f614685491e6204f442492ec827b1b64035901f04ea34ec1798e9b027a02f408f919d00ea469a05dc06b1ebe1aa44f287ab1c5a1ce41c180bb1e911eae7af89e50aba3d243d58ddb101a1cd442889e693cb3d7c36c828d099a138426c84d31c5a3d2479880370f56011c0558ddb00da201474d901f1a751eae7af8e7b0176134c2a48f30817739ec35486d900d60a346cc89e51c5a00c44f4901f0f5621d474d82f3027a02f408e80751dae3a2405d809293d300c435487c7100a0244199912493cb0a344f288490e6a279e7b1854725da3cc24f2d01f253e34c474d455d8aba205639c8f5e8abb0a3477a8e9b00da157473d929f0276212497692611e611576146881b1ece2174798851b0e723d7c36d828d10ba45ec79840378db20a340a0813f1cf63a6c1688037102909de13b92831d8509de36c806b0fba204c42b82770aba452a442cf3d051a22148c38f5513b317cc2de8c58910b3b5c1468f25110a1f7440949d78d0a45044ab477b8ef63c9209ac135007239ec91b8ec2939f084c32f859523ae352a459c6450e9e22cc83c49c987d21d3c98a8432938b14ec89b489180662242003c033000e1f743e48092938313ac90549bb802200340e548ab808a22aa4d9c67b0a3a18924d0c2171c3e109a4cfd3f910de4f9a1a9c9db06a52676327864d18b90d4e23193fd057a0c2413d89af01d6109c214842b22ae42844cf89b3133a2d745e78649205252ec3a783e3118e232c57a9037105a21c4205835d04aa0bac5eb91f91ffa2f6c30f83530f2252b24cec46327fa0af4184827b135e03ac2138429088210ac8ab899f08a6270461f899d13422dd432b864913761e9462190ff13323fcc7fe85772a323104030889528aa06643f888a49377192432b89a1133a114c4dd88c1119623348068fff108a08c4117821d08e2) (ReplayFast.packedGroup 6 0x1c789829b00ba020c8a980590a3a4bf201cc2f3000e3c4c92494168063000c7988031007600e202ccf131ece0bec95e4039800e3c4c02e80031e6200c401c8ec3053600cc6a98f5500063cc402c92c90b5a3daa02cc80d10a24bb2018c0071e260a6c0018f310066133426a84eb09ce3cf47aa8f490dbe463c76b90231ed64b2440687cd1ede023433d81250b19001e0318f0500b201ac0188e2d00063cc40038ec3025a0a8c74d92b51e7a13543ed813c80c701640188e2d1b3604cc0968e7b1d36012c956405980c600c471680031e62001c761803d00d23a6c02c80b310a61f3c165808f054613542758f051e7a1b4c7aa40b380d600c40598e2c80d301ac03180311c5a000c79880071d8600f495a8f3d09aa017c034406b9e9200c4095806b1e4a38b40038ec300063cc4273810725563c12095cf49027238b2035c0311c5a46cc76b805b00063cc42738063000e3b0c01e8069811e1f248458d330279018e0188e2d000e3b0c0ef81d31e4a46cc76b403180063cc40038ec3007a366c9448f050062018c6d58e9b1cf63d2409580031e6202d435982d1285205244689093054221347928d41230e138c7aa40638dc222d47b387331e9214848f2872d1ec500c60018f311b364a2478286b300e2438c37093c108c60e340038ec30082018c01888b505fe04ec4f792651d76029c79e84cd0a46069c7aa8ed700d201aa031c521281d00c674d804100e23d24031803123e63cf2018ced700c2000c7988d9b25123c1435986e127820e3403880071d8612ac267806b1eaa148cacb8031015901ae2de889a8063366c9448f05000e3b0c3708f25040e00c429190231ed5018e02080031e62366c9448f050dc24f0403880071d8646cc79283931e7a133c15092828063000c79884cf05421f6a003c6e1049e000c6cd80070b7600c40318e2d123201c49e08043059e3d5487184630b7a05440f7894305ae0ed401487ad202e0b0c31b86390852031c1be814480c700c47a480031e62366c041803309ce018c76b805b00d63c149678a4125b63c9403b8f6b03b2454c3579441011d01ae151800700623d240318ed700b6000c79884e7006616ec0358e9b116a3d9c09c885b21363cf2035c0031e62139c019812f012201ac3e44063800e16ec370807b00c6427c79e40639b3601ec5208f0523663c9415680031e6200c47a484e70066020c127805f026a454c413403b8fba1f22018c0070dc2000c798803b1c5a00c428e85091eaa3cf42de805f23663c9415689c121c23daa018c063007638b40018f31000e16ec4508f3d09aa1b848f28f63049e366c2de91b300f63c945208031055a07947828e9b0f9609da01dc0070b76246429082cf1eaa47c42de4007800e4b3c782803b026238b429085e88263000c798803f23663b5c02d80b310a61f3c95b8f5509d6076c15180928167000c79892b723723d5469a8f6a80d7422c6fd403b9e92000c7988007259e3c1401f91b31dae00ec71685e9099a144479e806900d63a6c2ad84b510ae422c2fa813c80d722d43998f6680773d240018f31000e4b3c78286b3007e46cc76b805b09ce0a8c09c8d64800f001c38140319e4a0ab403586e123ca3d8c0018f3109aa00cc44587c90f8e433c3d483bb23fa3c1497e8f66800f00c47168f25049e000c7988d9b099a00ec79e850d0a1201fc8448f551e9229041c682ad03ca3c14059885d027239ec91a92370f8e3b5c3f3805b000e068a059c0031e621acc71681e51d360164448403b806238b402f84cd00063cc46cd80b300ee22d45208f671e0a1b4401d84b881673c940188e2d055a133474d80b3006238b42668f250a3a3d5402f80031e6204b4156923513821f247b5908b25b602ee9768f0481673a6c716805f00063cc40198f4922a6156c42a80908063093c038804321c60bcc01891f102a2250c26685210a2200a4092810d1e923cf40598e9b00ca156c3ef84b4806301c487186e12782118c6cd92891e0a010c792824f00063cc476b929507860d240148031099a14842888f491e7a01a405d8e9b017a39ec150885c8177000c798855b096a00ee3ee88568063010c12780710dc24f041a4802921c6366c9448f0512323d540018f311d7604344d7806b095613442f98c5919aa095c6474003806238b401d8f5f000647a478940038176000c01d8f5f0b563d540188e2d0a3647c42de85f31dae002478292cf1e4a0a5413740bb806238b43ea81308063000c01d8f5f0b5600c478292cf1eaa3c942d780578ef23daa018c03b1ebe02ec151800300763d7c2d58f5509be017c255803100123c4c1538ed70b7a076c04987c90f8e433c3d48f79096a1b447b382d31d36156c02b8f4885a70c1c92488251ec50a9e0048f13000600ec7af85ab1eaa46cc79282a705a50bc60048f12854f1ac40188d5106aa0a9c97742d38b5e3daa13bd2371cf509ce36389b084b342e47894235855e08d20f0cf550ef612043ba8f6a8007000c098cf5f007700ec2a38276824f1cd47af406ba1723cf201dc7351ec500be93b86e700d5000e761803b1d36000c79e87d51c5a00bc09692cb1e26002414b8f0500a6432403e8ed703a6053c6a387c90fc6487ca52400380063d2428a86b90a8e3d8c88f872d1ecd000e01d8e9b00ca1ae476181310ab6000c36d87010956366c266851b0a32)) (q (ReplayFast.packedGroup 6 0x4c5a3e4c9cf27891f1e08580b327791ac625c86b112b6400c19889d08d631eb43e38841085e12e430f893107de1ac48948981067627b499588fc8f8f12e43e389810cba04841078611146219241aa865314591f1e25c87ad0d62187c49847ad8cb60486090867c8f57404c3f888ff123640b2354c483090a1bcc2b984f68073196401c454d8e7e195c2298483090a121c37985730a9a13dc35480f710be42442b183310e3a4e1c47347a9817600a425485b28d4b084424484870d4a195c9c1477b8caa1dd60d08d7921e6171a3b6c9350d5e261a39fc5750da51c2697f85f28e0325f43698a0e8d67074435946a992061aa447646b38c1a1aca369c4530da1096e300860d127103b62f786e90715036e224900101b63fdc076825a8d6704942418485010e389c79686b31e6d1b4607d854c8d9b258c35789108d970d5497046c59e5a3d348e88f368d67011c03980a88d6317e425c86af0c2228c2357c655077643ccaa746ad8de613da354c1050a991a961088489090a121c32b85730fa221ac39685628973161425c4685889240041508ff68d0712949f945f583821d8ca6d45e98fe244c22d6c34307ea35322c5c49f05f21d2482995490e224724880455d86aa21e42e345598b1619748b7454d890a121c32b90bd046114ce1088489090e18d4401822e8a330fbca9e45158422122424386550c0a1f4443c83ba8a17029410244ff886208442448487107220fc46094070ef24d3a25cc61d22c912de3d19326896b195c07d930f107512ae2188453269e1db423843bb891212140c885c6876b19849ad41ed810a0f940f643a1887e45221c9c61d0cfd0e3e16c8dbc870704e4120429b9f7239bc14d8fa486fb03ec11690a9268d0d5624384890fa10bee21e8d1c85f348c4816815b11964fec92a42f187ae0f741e88b3685af10c4821408d83b64654063403f807e0232169d53919ad0b3e014818501b60892165c46b20e50a9e51b88c8800b00144d04251800a094207ac00501e90a86002923684ef001487740a3800a028a13ac00521b909be00293ee84b700144624259800a4e8a127c00522ad08d6002958e83fb00149fb41e5800a500a0f0c005128d076e00288e883b300144824015800a00520dec005214d068e00290a482bf00148364151800a06f20a2c0051f3104f60028db4827300147c94135800a36a2098c0051a4904ae00289ea824f001478140bb800a3aa2059c0051c85024e0028e1e81230014446408f800a1a92014c0050051023697686b32501019e03391ba800b50dc002406b8546391a034c2971c75019612d829705463a7a031c6450c0e193c2b895ce8027161c0a6400580c6269400282c90025018e198801280bf15dcac1405990e23ff202bc64512b900f62c195868077111471940398b2a18442f84031a5e6013c2dc402f84be3fea004d1a3110d001e0a780610f4d000e0038f5f00063cc400484ed1c5a13947a484d303fa3cf2004c02f1e26001c7af87311ece1b9c0188f630e12002418387288013001c7af80031e620024716803300723a6c445803b0f9100de0648142805f002471680071ebe1ce47a487351ec600bc0998056805f001c7af80091c5a000c79880331095002601780071ebe00f478980091e0a00dc7a4851f03c100f601780071ebe366c39887350e723d9c7b18f491ede147c7aa87751ed622fc39f90188073001c37a8f5e805f001c7af80031e6200bc71680390077422caca403990ae1f240018f31005e38b401980071ebe0ac4398888b1ece3a6c97f8f3d0742017c36687391eaa12e496e8f490b760744312867b1edd00be0018f31000e3d7c353848300723c4c038803b1e7a1b34031805913524834761803d005e215c39c87311e923d9ca0786e7116a3dbc73d91b1050e3a6c33d8065016a12e42dd8625278a08040fb849916f64a54429815f187900be0018f3100b200e47898071241a3b0c0038f5f0d4e422c8678d331ed600bc7928481232e3c12017c071000e3d7c6cd910b1e0a0114362802e80b33d5402c8063000e3d7c01d89d925161dea031c0071ebe018c1528f0480c700e47898071000e3d7c0018045055e08d479284810bd216e202cc0071ebe000c7988041008a39ec6a78f048077096401cc0031e62001c7af80311ec600dc7a480391d3600ec02bc54b1cf500ee3538d311026422c966403980123c1401b8f49008a2c3201bc007102900c60938007800e3c4c01b80311c5a00e49008f54807300ec76192cf007100ee0188e2d007636ac7a4403ba58a1b6c7b380311c5a498c79e9205000e3c4c0018f310ab24534865885680733c9496d80568063000c798803109d6139c01c8f54806f00247824031800e3c4c018803b1e0a1aec4ab80368077001c178403180063cc4409908b006202ea01cd2b71e9100c640c87cd1026422c0038f1300623c940018f31259e3b0c6998f6b252e25ac73d4031800e3c4c02e80031e6200cc14d80310072204c40c908b0f9a354c0498f5503be0162018c0311e0a000c79884cd09aa3cf436f90ec8073001c789829b00ba000c79880330072212442987a90f9e354c04980911eaa07440ec812500763b5c8c78f3d229616ec44e4039800e3c4c14d805d00063cc401980630d061aac13a80391ec5018e00184991e61016676185ad237a3daa01dc0311e0a) (q (ReplayFast.packedGroup 6 0x39c32f84610fba26441088489090e35ec502907911821f3e3e788388fbb110c0fe47cf8cae28fa3e3c98b0d5e24222b1c485090e193c2b145c78fba039c4b385c7127e1b3632886cc8eeb19443e745c792be171c073857712cd171e07389670ce2224c8488ee301ee103c4af4411886255fa207c485090e193c2b243bb8aee19a20dec0e7091212140de87c712ce19341dd893f0cc6469c815818712a6171c3ba8881081e104441a8759073a0f6c4a243bb8f8e0eec4ac846104221f7c07389670c9a06f424484870eea061c0d0895307ee1b2c41c875711824afc83c89508eeb1f1c3ef80e712ce193412d43bb8f8e039c4b3864d0fce1dd44a987df08ce114c24484851ee219b41dd818711260f2c43b95050eae1f8a3f3c7c7127e039c3e389670c9a12242428487234e3b8c4af818701ee171c43e87bf0aee15923f1d2bf07c625423efc7c70fbb039c32289668fab069c0d881da847349cc3e5814504711f1e0de8d1b0f8d1f2e087810b00511f1e0de87cb0c9a1f1c3e7c2110f9d1f1e856836d0faa1f1c4bf832f12e11f5646d87c7a9a61f1c9e24775891212143ba47cf890e12243228f008f97039c48680e706da42b4514832f13bd1f1e06e856d828a469a0dec1bd01ce24ec32280e712761214244856d0eae541484188970c9a19a42bb89348adb16ec3e7892b0f8e061c0e4846d0ad91f1e073893b0c9a122424287cb0b8e06843e347cf81ce24ec32684670ada12d436689168f97122424388790fa208443e3d1a7122d15b6073893b0c9a122424284870b8e096c43e82110f7e245c3318dbb202e1c7407b856d126902363b684650472405c0db863903b60234369476d821e4f72366c489090e084478041bd8d9a06440de84b5127d0eee21881ec837b1b340c883bb0c9a06f43b684830912121c32284311e0207b46c28d8d03aa16ac6b0476d830e469c4bf47418c8a56c483c41ed8912121c012840f1e0106f62218ff7272a056c0c3819108de06f445188db1af625e40f687410ce107b644b87ed03da25b20dec1bd00f2120c2428f290b563cda3a0c97f272a160c46d47018cc61712366c3bb090a122432685c72106225c6eb46af8d9a3b8a1ddc0e712ce1c044c886af0caa06441dd8a291102200c9ca890d045a03ec51f470181ce198c23681fd0892277c2e2833114511b4e05982208d9b043c3e345c58886117c0fe44b984fe243225bc15b277912d60c391a6873f09c41cf40e781ce12e42e28a1b096e2894366892f0c0612d44ac8d7b13f21bcc4e4900313951b3607385c5096a256432d84b7144a12e450d90ad2062187c4e589f90cfa15bc300854d0866404c43044b581ce171451180e70b8a12dc51284b91436122424284870ca612d447c85732b6e24bc30186cd12fe469c771818701ee1d022bac61f26e112d610780e70b8a12e450d85750da625fc32484b48da7039c25c85c5143615d425b8a250ca612242428487234e3b8c0c380f70aca21b484186010b8d1b3625b80e70b8a289432a84b91436180c1dd887d10ca1aa451145c58d8a12dc2448485090e196c87b934b0f461c743ab86810cfe15bc2fc861f0d9a084438086d30cae17142b1896310d619243e84701842224e448886550c921b2a369c7a30cb61a0433f85f90d9a12dc51d895f0c921452366d0f70e3a12dc25c86cd1462262c69780f70fba28ea366c56f26961d5c87b871d0d9a17162448485090e194c2b193e10b891b369a58757130e12e424484852afa061c2e5887d10ca28b42b7854c8d97122424286ca8d8b1e8c9bb939f0cea3a1c84082130a7e168a2aec58922b112de30884b68a9b120c24286ac896b12242428487096912de07384b70a9a15744bf454d81ce12e425b854c8abb12dc07384b91436196433e856f0de61574306892f12ca282c22b858914461b4447c46b38a6a023a358c8ff0c923e22352c6f30906121427b86a90b02240a2aec483090a1b122a6ca1b0cb21bcc23683711f521f8c306892e84b71224242855c81cf196c358854d0bf2180433e856f0b12039c12d86b31206242446b8fa90c921a9446d46b38cb615342fc867d0b12039c35986b10c021b342b7825b086225943698701108255fa369c7ab12be1b4c49f46b38cb61ac437984b90906121423683711e521f7c79c425b8d6218342fc84b904b6244449a88d50da61eac359884127da1cfe24e892a81cf196c2a685f90cfa1624358860d01ce0cec46a40e78cb615342fc867d0b121ac430094d30e7e11b40d180e68e7f1f24366c98b14761cfc484454d8cb610c43e586cd0faa1532366c7cb0eda196c36687cf07de0f8c6bd861f124d1b363ea86cc8f971ac4379865b097211b41b887ca8fc7120c2428fd71f821f7e35c90210df51f7624284870ae61aa42b3909110bd0dc677192ff06e11f6e2c491848f97120c2428f371e523ce481087ba8edb10c435886f30cb61f2c3ea893f0a9a083c32486110eda262a3e5d0030f951db64c38489090e1aa4329883910bd1b3630886b10d9a1924352876d1475153635886f30972120c242867d0ade162427b8867108a1acca03854d07de24d2359c8db0d66245a3eac6b10de6121430f867d1e6e439c7a647cfa0061ac43e7874f066235ec4e147cf8de6120c2428785116222dc80988651e161cdc27b47cb92e235ec4bc843307c6) (ReplayFast.packedGroup 6 0x83c31a87f9043e03242fc954b06aa2254337856f0aa50ad6073860b0bfa24e212dd09f21e201e47c341bf8182083c24484870d6106f621781a10caa4aba0b7c59b21d5039e06080e7090a19240b78a29037e0854331846d037a290c3ba93df127652ec502825b105e1e94198879d0f3e43fc4ef87570ebe2854891844f05ae0cfc8e1904d0e920e740648711030e514c6d68f8725fe3eca12dc0c1087a192407387ef107e2304aa284710f1a032422882d50e22096c4f841bd81ce28fc0de81bf81ce264451f8657037d096e94889de837f030432484870912083c41c88c1107e039c0b78a29087a13fca0384ab0eea1b2c521416f81821924073816f148606fc49d8515132228fc0dec653096a06f20dfc0e702de290c12d81bf1429096e073816f148647b44c884870912030410786490caa1f443fe88390fde0fdc073825b121a4f2c6d089df247627c212dc3f70182192410780e70912121c41c88c1037a061c12d87570d9617e4300820b014a28d212dc0c10c92039c2459079140906f60608649090e12241078839118210f40de825b0ed61e2a0dfc759037e264432a81a1037906fe07391a7147e061c32981bd818219241078489090a121c2e7416f81ce05bc49d8965142a34a44c884570c2a0304324820f0912121c51f8657107214cc3f788c1030e23fc83c815b140a0fe4103416f81ce0304324820f0912121c0b7874f140a09fc48681bf1182424441c8a3f0cbe03040738485090e195c4c881ff1dc606f44f841bf81ce05bc3a4874f140a03040df88ff02b6571450a83dd134e032413f890d087a19243c68711147e103c40e905113be55cc83e945304aa27c44da8a3525ca022c13882b4881f030432484870912083c31a8873087a1e34388865f08c2039c2428657132250740ff8ee3234e27c407b810b0372414439185670052277c2b78d66837f039c0b787490fea2194a298a35147e1834354416f818248ac073865f018210f43248485090e350c502827f121a1e2c460909102de26440ff8ee313e228fc0dec0f70e46159c2b78573146a05fe309858a82df039c0608649087a1e2c46084870912083c3e740c181ce05bc4b381bd0182290c302893b06da346c6ec890c8183039c0b78967042606f42fc85950cbe190c06091811a961b0c0bf875522ce1a549e885ed03664304073816f12ce03040bb9210818305bc073865f12ce084c2ca8643037a17e40608991037e1d8c9e88a3f030e195c2078a2908a61dd421892ae881f039c0b781bd0bf216540df87630cbe259c109864327a2070c2078537016506fe073816f0182264410881bd1276183451a865f12ce084c2ca86430bf2285422b818f07ba06fc2218461081e056c0c08a0506821d3c21b835f105220bc41b949d056e1d5c21493d10bda12f4859440f82de039c7438966837f05bc073893b037a183451a921101ce05bc49d80c1132228541ee818f037a183451a865f12ce084c2ca86430bf2120c242818107fa06fc05984bd1e3106fe32f80170a7242c48cc8ee9094609ba060c16f01ce06f449d860d146a197c4b382130b2a190c20781bf001e0314060440f8cbe441a0bfc0e702de259c0de85f902fe12e2204c45f0cc21024847432b8b0e527a0b7c64502de257c2bb816f01de3ff438e8723112622544a69091202611ac20780f706550ed6216957e865705bcad390a1129103be2bb856281bb03740778028837f06fc09380b30d0505be0de83b50c1605bc30385fd1262484449c416f9af619142fc8489090e249c30385fd20f224c449c88c102de245c108832a8ac73ff4434856281eb11b407a43b5876a06f22e3c651079b193c4c343b5a15a0db49e283b51396273c68d8a2511f2193401e43b5844610ac0bb86450bf2122424383b50422194422985331072061c41f9511040d0ed63e48223082a4f14a6980dd0bfa262c3318145047908e611193c5082e105407080d5047108ee1e682d682ff05d494793a703b606cc04c820482df19842ca816f02fe03046ab8127005212f41da40c18cc21654109823b23aa030409341ed8e9257120dec5c7037a07b23bac0e707960f5c1f183ef142a281471e893a8acb197c2ca846d024e36ec12094db0bee184c97f4409854208f20f6c0e703da290c2048a250eea1c044c5440981ce290c3ba833b0f8d07b62b287750aca10240f691a71dc61f7c05e80ef024d1f7e110865f08da507477185951aae02ca0f6c64511b61f7c4bf84311a36261c48b864f07de07b23efd39511b510262b2833b0812160c3ee8d7b12f11f7632290790da3542446544098c8a102483c88cb10e209b2204c46d0cbe1f74322865f0426122424389f90b2a06046dc8a230c9e257478088950812404c90985428d4b514c516456581ce159451486a513221abc19d890c8d4b039c2b286a5147e189c514843108a61b444868d1b12760fbc957818f049a2852368c45301ce03ec13f8231140a40341f192468d4b039c2b28a2908621a944c884530da2243413f8a0507c64112368c0e70aca28a407393130662277a352c0e70aca165432f86a5121a469c0df81b91dc6076c6ab86d28d4b039c514827f140a49e43ab922e8acb118432f80e7090a121c3ee89910fbe189c9ca890d147e15ec07d86d1111e159422b818710da285443187630d4a46643098a348fbf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d340688c890b0619bc4498895201a1fc487e8ce319ea03ec6e79139080a1c448018bbb27f2087c66780c9060a190483540d1969a19440688bbb0646191444a901320f235ec6674271867630420f6c27101ce0cec0f6432380ae33d2138c0e718220c8c5fb41ed947a32ca09bc955025204dca8c40d181a24f6c9eb89550bf218242b7858b19e1079607381e516b609fc66e843703da11741f4874f04e252ec22082bd1792084c2198429118e0cfc416835f02b63a1a138cc97065a31820f6c0e7064e33020f2c0e703da123429990030ca2039c13880e70c8a14cc109865108ba242c25a803d03ca3202299c6510a66110432285830cde2254809906520f22ea45789007096a2eca299c65104e21914328803d171e160c3378893112a40343f890fd1a8632048038c7889ff41e45d4448d81ce07b45828583091a14cc5b6448d8b0635a45f4844120ca123225cd065112907b6073853903da400c27f41ed897219443228a3d173a160c21e866f1126225480687f1202643f410e8d43205a32ac0ad81ed194114e619c8bd88a672c143229571112a404c6bd9079180514561938bf688671d3c21b84330f12325c38880f320f907963288583007a110c1f981e5057a1f0407b91390e22365227fc651147a00f463644b9947a2cc225ac18f0917160c4874361848e160cae442bb8c1655ba138c03d1645079663c81bf8c8a4cfc71c4173a7620a0c03d88a281cf06fc54181e515a205cc52c846d01ce18c43138215086209c4537836105762a92138c1bf150612d40f2c1bf150609c40f2848a84e3039c56f864f15b5039e0df8a8301ce2b7c1388a6f03ca12d656891a71dc61a141988aa48957404c2194271837e2a0c10a820f0c9210f41388ad106622a94236817314b20aee1928ab307de52ec55f830520822b2419f849d089e20fc420904d238620dc3f88713016e0aec47f87d9006a034a138c1bf1506039c56f865d095611043d1935d04e22aca255c0e715be2a9438a92b10f4643dc7b2912f05a23c1a243c155095510ae1f7802481cf039c55984b9154a400c21540e7896a2b44322842b037e2a0c243866d01ce3b92243c895202641e424344b9896a0c5c56844b5837e2a0c33185c5085512ae03d81ca88571914537842b154a2b6c7fe8577112a0bec3f88711134e032454a84ab066e2b42255d07d06422aca208cffd063b417444a42b58aee561a0dfc2b508220c7456f84ab037e4d0c56844ab89162b4419b8a94891710443d1848b26ba2aca245ca6f0f461044220865b04e10c76208831d200629ba18ec4110c8a0b24483831d15a2114c4cc8ff304622b6c03086451ffa04041aa8894863b122c55986450822110483288950cde0c7433643558fe20d52245cadb091311642bb81052b0909c6230879d152a0bcc23d92211e2a09c456483f707e62964a5d8abe890f35ec55f4485907e224c46084711bae1de4aa0442b8e2a10ec68e857715b510461b08aa4879b047c74e4361865a2a5218ec56f0afa0c721aac0c1087a192447f821f029e00d4953431d8bf2162c56b42b58cae2b6a0dfc1bf1ae62afa0dfc43107c6501c41f8841201a20ac8098449086e1d3c88e871101e635c40ad8adb06c243ec12a8ab3057a0bba0b9c0e7064a2aca073c1a302e6198c8158ac91dc6039c8d341738c92534c53740e7889e0f5c0d2807501ce05cc5598115046a10444209013086241e455f80bb1af629bc8e180c907ae0b5c3c687490e2205fe254946882e7039c18e8a9481cf044c0738cbd063a3172077c6e323fd039e03a81a50f96042c08980ef01ce104442083d7202605cc22791c3209a05fc660831d18c105fe38880c90c3e3bfa0b9c3d705ae41e43a4817317922ea430f906282e7076c9e240ef913e211424e957f085603bc0ed817281df0c945ce40e78c9e19b433785f90ade02ec0ec84a924a9030624384850182039c0df817f0bf217f430380ef056a28c451d83cd01ee0d5485589090ade043c0528483893e4faa1e6cee3037d03be0bf85f9037e17d4073860b08da03bc0608647090a121c1e6864f090642ac33780f7113e4414422873f125d120e0738577079b039c0bf860b037e11b49ef893486ab039c0608485090e0d5212dc6e904b50e76137856486ab15e485541bf873a039c0df83550bfa262a1aac1bf073a03bc4bf80e701820d54305849d122e25944be4355873a03040738647108621c47fe8986837f03041ce80e70c8e083c2448487079a3c02077c3550182039c323820f0912121c0778f010c9a193c0df8d29147506fe07380c10c8e1224243820f01de171c78040ef86aa0e7407385f901de34a42ca86071302261c32781bf02b65172077c48b08c20e7406080e70c8e262c33184830f421c740778a3a8907122c073839d1316181c51884610cc608f4241848521e2127c794448b8bfa039a1aac0c101ce191c107848b0c9e0d54ace448b82fe039c305893482ff039c06086470912121c1078f0102fe19c444a88992026219481687490a9a039c327864d0d4a28ea0bfc0e70c9e1934060856f0afa28b40bf8a3a881f1d8c245439d8182039c32386cd0182083c243848901ce191c32888211196103c1ce87492059103e073865102b606fa1cec0c1087a030410784870912039c32386511042232c9af80c101ce191c32884870912) (ReplayFast.packedGroup 6 0xbc432884530cde227c42294b50c8a19442298abb14ca181c217802507da2a2a178d00311421914456842f11d20bc44428a7f0cde0f8c2488607113e00945238845089e259443e42f185e2165446242f18cca163417848e9a00622844568abb14f2181c338889f108a12749f68ab6915b19145328a5d14d629b421683e30c0e193c012844f2ac5228680188ad114215e42bf8cef182a04dc5df48e797462ee49da908700ad04de323813691b703e465848d7a2aa2356078884891a317c42f681b32279231630a88bf81da3b8a45bc58d1e8103b60d7866101da460a456c6650b1a160c7d482f1a7da0bc2452c5831143199444ec58d126d226e2018f26911f181c566480d912a227c422880c911b1294295488b911622342698f7a911b3ce42768e2291173ca479784e11c41222610b941e9093212406f8028910f10c424248858ca2193c5404881955a43ec5674095857a025243ecac3156e29ec43cc453296921d61eb82d690e7393414b8f9690d71e947ab468b8d121a34345834d22212186328951685e30bc41fe8f1a85e321ac178886090db50943cf486b85e20fbc1f18b3490cf22d442d4861967e0fa4661485f87ba311242ec34d0d2a46c21e9c3d314a1216e1a183c890af1c6438b808e9093212401442b385660a6a42ad3c712ee57447df438388d20e0a426cfaf1ca213547d9484ba7fe23922d8c4a70b61212670591d8907742e497f9072906b227c42294b4903706cc40d4829836617bc0398204904f107ca0e8e0a904b19842349017047a06e409c4821a6f24edc4a0481da87e52a240dc1a90051204e30d881290230f9c40848159c1610a2409c02901464efa3efc4bd0bdd1a169ad931d233101ae0358f7c89ff04f4a3744878b0a127c30e85268647121c18442ef81ce0c8c177934301ce0cec34242ef81ce0bbc191c339066630a2177c0e705de0ce463042ef902a0c8c17780e7102613fc9d284410fbd13fe9d2845d08823ddc23b8215057a198c8d392fb085253d40d290e9069a1a3437e864509fe1a84832959d18b9204e073832710252056177836d0645204e19c8c36901b10c4a4d940689ff19145e284ff210e25720b4c1691fed0c8e073833b01ce0c8c193833b1965202e21a821e90131a3492048078e224b7a311c623215d201630f867c900721c44ae47f58942155a3f3c44929d11f8ea6981a28fbf160c32287df20ca225402b866f0ca230623efc64516da427427f47d98a2a171a3e3d33f12b90c8e67c82ef01ce1e943e38cf901ce160c3228323182219443378895202641e48018ccf177640b40be874918a637143e8c6f529c10c8e8018bbb0fa2333c81488cb10e20c8a3e8c2bd088a11a410a8df3220646bc71994608f9f2574854944a8f8f322401e864f19e91f0e310858a8f6f1fc480547b5918e0d049d447a78ff643ea3c4c6f507ce1e12159c2b328c9091e32887c3048d1a6e34a869b2b850a3e058828e8e7f124c27e472b82b200a2060c135235d001e06080068d870304452400b8182002a352c0c10f6d1a1e06087a68b8f0304343451581821ed2246c4a50b710bbe17780c301ce12345a685150d8a2bc42e38d691645171e3628af108820af42e38b0520ca1ff487b87a326961c9c492872b16ae16142bd944b1bee0e9c5a245c7857a110422e82151a5e55f408b899b2475145624685c71661123635286c30186123428a873f0eeb16149cf473f8f46039c6b490f726961c9c395833918511cae22e8441124a0af439f83a70e061caa39fcdf10ece1bec3a184290e57000439a8e008d9b1bcc3c146cb8de65382358c45d08820af48ee923a8b474034a7145158186168c3d180e70a2a1ac41e645a3842a197422f8d2f2afa48246f480c51bc21e8c33f90f726961d8432185a30b42471c2cf9468891b123407346c38186039c32d917f19e2021c2c0860d0d961b0c9a046cb81623892361c67b0162389a352c0c30d8a1a92358c0f901f632f2354c5250dd23752352c0e70d0b0ce462945659e660d6e33d8f2c81a319246a140c381a2030c6ec80e681a3030c073868501a20bbe19d80e681a3159406180d101ce085467a864f0af21aa423486a51912112415e8057112a20ac214833f1ae6333c21b8d1d0e2203cc6b882ef02b6314c12a83e506b51aa6073832719651a96327803c8acb030c07385650d0b0cec5a64635826a36ea0f2c64f1789030e06880e701862d6c33181e50b8a2f220f2c27f29763372061c0d101ce030c331863503ca171457841e583ca1a0e3278b568c6b198c2e2856581ce1594246c33916fd0b3e24f862483cb160c3228d690cde559c59140c381a2123459881e515e23b8c331845f283a469c221821501ce37a49048333001e007c0618de12b1a2c8c71982ce83cb039c2c1864516ae193c7fe80fd0e460bec44988950e2242443f88569134e14c40f2448d8cc6171424646318926021c37984fc8b9f14c42b4448d81ce159424645c7864e039a2b2c0e70b0655c42b1c8950fe2404c2a6c9a711fe40b498185398192056c3a487110a6751a483584b5893e1894aa5448d864e2e72219c77d0e561f5a1afc60b07d222ca138cdf321a10796064906a81a3039c0f280d116b633e460e827f19ba114c074883f201a373c68040d181ce0cec06841ed87aa37aa068c0e703ca07b413886510c8a)) (q (ReplayFast.packedGroup 6 0xa43c8872706ee09840b78d04852b0bc400b845d03e2551c1f9844105e907c614a82f1002e1174220865f0ec6207451990d303e21ac430993d0852b0bc41d1801683871174aa383f3057a370414a87191ed2250203bd0130f6d005e17887df1a52047c03b865f0c2a1f040e180168f8319949d9858d0f82181c7a04813aab23be23efc8130fbd0a261448f4290274354178865f10424cec3b186e724064fd23efc65f102616543ef8613114a2424a1580a6914b0bc4230865f116d20567a182991e19204e17884610cbe01dc5448a93091229cc10a908f1bd2031486947df8e0602c435047b7a6be1eda3eed4e710291f065578ad5091229fa23ec47d0e511d1615882971f491a2e6b880f3114917c670582e688fb0b048a34311888211f4174407780ee45741784267a84a0c420ddc2bd0f220d3413d863f085101de17881bb04ce06cc69482bd088217c43fb807722aa227424889408be306ec178826703660c1c9d28d2908ba0af4220865f0f2251ec48380df103609ec31f874507ee0f1213dc5f70be2186c41d41b3a096457c22e844103660fdc13d8d4d06960d2446a88a6836711748af904b0dce0af434588570b36511484481b30f811a2e8af904b274a117415e844120fa0ba407880df10365114844826b00321f0431f868a8f83197c3c885f6849f412c13d824e89ff182c322956e897b004442e426785e206ec22e84410cbe099c803881d14660bc40dd82670cbe4cec393900708ba110415e90df03e2215ca3b945284cf197c17881bb08ba0af4220923b05ea12f410c863f042e099ca3780f10f2200a48b58d07025a351426580750bed12f6220845d24760bd415e83a31b8236f46f9871909fe0b9a1d1c3ff24750bd615e8215104a03c46fa83fe852b11743c8875f1d59091e220891a83e348ec15e8441074e1ac43e083a927ea4bfc3fb41bb85e206ec694811f121a110432f846108ee070e30d8595242205ec0b681f10fbe212200bd21102f605b44098017109103f607e8bd683770bc422081bb023e48cca1782150cc2117c904891b104e37d423b41bb85e2110417a845b08ee401c84782950ade243432f933b0ec64bd412381bb21aa0e8c1d786e70bee24c439441bb924e12f40e181bb01e2381429094f30f2d091e32289250fba091a284d08727690bd6178908f052a15bc48684410cbe1184410847707fe0bd44938935126e23944a0826f0eb61d7c13087970a12372249bc79125ea12f249ac65f231a22de35090210dfa1adca2942f58c8a249445b86711126403419382f4926318fc94d49278a3e147435042f5979a562c617429585e20a5408f866108be34a49129592852b0bc417a858308824424a96804112623c3414a8f1b08e6249a498c0711ba63ddc05349279b160a3414c8ef91e861aec1c7826a85eb160c178908f0c8a243422085bb1d264424a9689311eee374c78682f5124d24c6266892528223d0403880730a463c3479a8f43201e34c2497cdcb21aa14b2495c42302b2382a493cc3501f62f32492c60b116d244632f933a921b19942c682f11222047c22f8661121a564a48dc45f1a524fb448cc3ff08ed2446332858d1221245e1fc94a692230bc448b80b11a521c0c2c18f430672244248bc6650b1a54b2123cc2d048e2f3a488c6f31866315c2448bd4921b502469480b081531654a1580a9121301bc039935a91cf269c5724873a0f22e4a145c65f05164264a7e447d883e11f2159c873055a239a14dc29b0566394414f8f9a920f0af4220936520f9241697f955e920725cc47ec72d0e6a3f9247cc217218923b607c80fd160523a670482991c0d239e14a8e3e91b738fc14c8e66916f2c2c1238af4914b0b9c4d8889d85da1b04173478fa1be215a3a2c745085117ce83a878e86ff13d42748e5485e3230c178900306fe29a445085f2870719840d783828037006c7fe48899112236c607488981f603f45f841bb838606ec42445f38cca4ecca6443d382fa4842178c3d30cca0dfc178817d24224ecc44e43d386fe230c87f83d2897b4f442f985f1111212f425d884910ae03c425092de87a71004793950b07a6446243ec17128b912463c884908b631d4c2d848438b2a17b403e919886ff1654178834f059219943d288a528a6127c799825d0c2651741bf8f068beb049c8d3449191ca09ba178d003092219141788ab914d2104456742f1892223b421682f10bea210c44a889f0fe221149fc83b510fa0f8ca038965148d210e3228ffd116d17d617888ed116e12448018a5d08a652d4421887111cd0bc647488ed116e0bc430984912006239c44f8845076a17d453348ed8922400c53288e991420bc245bc2f12006124455e8a6d085a49744748a81280e21043f888b71fe923a6248900314da2af417886130b2a1914a5d874f14ae08ec8c18763158d239e3228ffc918b421c7fe449185e2400c19d88c5092223b4473864712ba22543f888e891db303c5dc86510c8e23a43f888952a3d23a645b955a8923231424888e920060cec47344918b060cec4629003177212447d48b4a91d3191c18e895c918b0cec178900311422e8a45bc15b24212286a2995b324210bc68018665114219141788acd157229a456785710c9e19bc44a87f127f2294c30a888f116d0bc645093b305e122b655d857115790bc680188a10c8a) (q (ReplayFast.packedGroup 6 0x11bc332864508562e74aae8049112a2e548098aaf0da62e6c388876d1446161c3d28b990c4a13142568fd8885710c43228867172a113c215864f17352afe30585fd16611c2e55f842f08de19943d286b3a20646bc37186630c8e085456392f5284a471c564870b27fe22543f8821f01921acc2aa8daf0b3e3fac39a8fec95ab42445054ad1856a2c5a564c6470cda344c3278cbc958f2b1c2c38ad115922cc2568c5ff0c1232e2563c5f9158e2cc42c58ac98bf62cb2563c5f90bfe18242c58cb8957f11bc33287a51567440c331846d042a099e869853504cd2ac62c3858a8feb161c08787cb03b21fd2341c64d0d052abe0db8edc90cf11b41cc89110ec6070443349ad864a26b419d8aa8935b0c9419d846d0cc62abc00b82ef0bfa2ac4526922714c6344c44a889f135a211424e8aaa9563191402489af155622546bd89ad14c52abe19d8325154b2a6415a8ab0940f281c3694a9591722a6a541c5fd05dd269610a89a492db25b43a4935294f7199469e86251ead26962368663134a469a537cc63056a327a4b8c33118ed0f562bc91328093193422784310c8a0f544b84043a2e201240218142858f085469f82c708510e9622f8215074a0ecc23a84290e1a36ea533c74f0f0222bc45888772026518a52cc45926cd290e397830a91d323a414b82b11d011cae04f81fb0e55283e8ba8a0e9483471c3449076853f0a7c74f4a3f834e52f251dc7112489092e37a824a946f040403083548d67155c2a984a70d6528ce1bf8a3289c7105c751437f89c60dfc4e544e389c613bc2788e58833701d486d819a946b399ca9384dd1cbd28ce72b8e649427284c5f5400f801e5012518c0a1013600a2517c0e31b8d28b64f98cb506423152515c769000528a64dd9170830b00340c249918e522642513d4470405289608693f082db0d240b6936e944707645044a21a2ea49a40a14a1d98860d04626469d87e60d0c7cf86fd236e1b7434e4a1b8c024cc250cc5870aad28562c3862120a507b622781ec9427095c5ed4a0f9a564e6c2aa4a0b8ae651c2241c5870c42120a366c6010d9928262ab8553095214dc0144a0587c6369a180c42906020f221a3c423068e3d62501c0bb040928064b189fa931f0af44c749ff8c2a08124b1c2bd12c51dce15e877305ce52bc0a14963876e11a44b149fb8f4a27da4fcc099005127de331846d296105e619b8b8082d705ac0bc802893e70cdc1928c3893e340ec40741bd87ae06f2125c7850b821dfa124c249049620da4f6c43f13d70ffc23f48ed91da2cbc07d8af893d32b840d08ae893cf10dc21e8ae693cb097c01449df864a0c6c58e49d98f3e1e7497a86e3284a1d9c2e993fe836719840d949d7a99a54f24e8c43d20b1270e4e184c2939f457ca37947b120d1dbe09a87a08737000c1cd8f530ede3d724e5cfc71fc213ac73341e38806078c20049c3a316270a4e4cf731e76394a4e1c6e521720c324e0c52f0dbe149a46cc8d907ce45ca459c8b3165524a60e48928936b053c361498b8426112404a48b386762932163c98b058d222609886292add22063ac88b28da71914a68437d8af20df21ddc8cb10e20eea0edc34307e6348a098c4570eb2343a070c443266902ce4448880811b1db4046810b02621b4c059841701c2076c0a8936e935f1934a1d47b78c9a11443db49ad92f241fa4d5d4250e521b9c34e49a98cc611b48ed49a59bd200ee15f803b1bc1268619c8b74933711044bc83f31d4122264448d48932b02149c4498b8e1a262a4c8d0cd1b75262e3498dba930f0c8461d4981860a36744a387a492ff2ab41908a8e92fb404c3f8902492f311146be82bf08ce0d0c10a929b04c2097c09a81511b76219c7c349738586078a4b8c5ff004925b680984310f1a009438883cb2a9a2dda1ecc19507b125ae13e87f692cf06543ac85c892c7044ca26943c92bf1164a2a495b8afa19c24acc5951d81077632887b6823310bc323865108a60774336802502323dc20e1c57703850f6604283d903d5255e18c8e38928b113c1ea8da291fb251409e41e388c645220eec42f03c623f4a0387ef03ba4c120f1cff5085e23f40f1940692a70cdc5e5495186622e124a6c40125423c9a4a4c041015917d60c784570be9128e25185b8928f0fccaa34945812622724a1d31520f1192e2c1864a927f160c368c6d12b4d214642885c692770ce460f49398c162b8a49bc33916e124d6303860b160124c67a887311e99249e3a9818328b10bde7a282f71e192496305860716592436a918f568233075408c468b88921a2a25ec00d097906f622b81bc91fb191c4ca48e58e6e23f246ac58327650ad632782b48743116c1d048b9802e0bba45bd23b057a117421384411be9229e22992ae914b0f74a9a41e1888a07823efc4530c8a1f0621880248f6f10c4322842b8c1610aa3bbc647085e00922fac1632381166e2bb8bb885eb193c5fa42f1866e2f32174d08d00150a56130900484f7193c3288c0e83e30c845e941c38c160fbc45c41bb81c6035c2fa41b3824e08f20b7cfd51fca134c7e440df887a087a00bc2f1002e4d74178801702de1ddc178801702de4e94694845d057a110432f81b328f6449c48380df28de206c3c881bb0b3609ea0b7c1f105e2005caa3845d057a110491f82950386086400084270e2203c4a378d7f05d2) (ReplayFast.packedGroup 6 0x61c07b85fd193e193c2bb86450cd2224c44a889710ee18cc80987bd143610cc64e874902f6188424641eb907a232a0b4ce31085503d601d804901ca03d464d8aa91a5232840b48b930c8e06ec44b87bd0bfa30b48f68c990eb230ea0b4c0490076039407a8227009200ec07280f5193634a46508aa918c605a45c9864727d21fc444a81bb8bfa0f5464f4169809200ec07280f51936110c22f816918c634a4650821523da469c0778c9908521d641dc834d0e2a20247b140f59c622ab419c8c3081cb00ec02480e501ea2c9c64d93951726327c2bb864f0c1655c444a87f12026569c17d956b134e23fc63187110e9203240ad907f290a51a207ac26708be10fcae382150cc6469c0c380f50376401c23b87811dbe0f2c0f58ae5165e2c2c598868316522afc32382c683d7199455f83671592224c44b88770fda1ef40f580830d4226746178631186d0d9e5cd8b73173a2e54322864f058f15dc37a87590cd24e343c140f581ea2c2c1968b1681eb469c0c38ee30216117c331941d087e571c1dd864701ea31ac60f860b0c9e15dc7fe83f12ad622540f3874902b62abcae28367058d03d627c95c7077610e4323843f043a056c07a83679dc6042c331843f08be08548698c4b1d4a12a41b3909489f31fe446695a687772e0c5cd860b2b4e191432783ba84cf571c5cb86650f4a10f410a846d0cc6440c13386b281cb00ec0728aa90cca19142c18b270c1655c449f889518c61fc48098017200621cc981902d087a087429c89a681cb039401d84f9149a160c3328be915ca35a458b801711722afc326934705f655ac44a87110e921fc4473853311fd13e621f866509f2030c32685ff17d2158c32289af1126225444b88770fe2404c3f687bd0a9a198c21f845f042a18c45ca834313364a6c3a989ab0c6918c64b38691114a163c0ad8749096a190a2b1c6650186158c54c8645063255722b1c665018617fc322839f0ac626ba27cc0170812182c55285830ce2225444c87f1202621941cf93e9134e23fc981902d0192056c3888749114251a43188c68873f24fc5c140e5807601245568c9b1656182c07282ef0c9a35ec5cb93db134a319a072cb2b155a182c00b893f18cd00ee07284f9234e3b8c0858145013e06940c380f723da198c236941d1f52055c01d81d90ad205342b7839f0e46193c32287690bfa19a4190889315aa30f23b4c32118810e7e6638cd919a630fc2fe86f3073d15a6331846d1dc6161c3fa84a1287e14a2072c03b0fce13e477180f7234e4e5433188eb0c8e042c10a80e502a212a43b48ffd0ad2225429887f12026201c3214769864230fa072c03b0fce13e49ca80e5048e19944c840e58fce13e49ca8ee3021603dc8d3803b0cca1da443489871322054407284a90c8e28a432785770ad20bec29889b6945331dc66c95a7210e26ba4c8d1a70cc611b451488df115a14d44c88ab38d2a522a434c03b09f21f9c3318ee301ee4e543b48647042a434c2988ab30ad3193c39185771ffa21a42b44ab3863631da4c3c31b163122b6331846d096a237a3f3c03b0092261a27cc03b09f222b400b832701ce2a2c8f691a7156e061c2fe8bb2844f198c23682150fce11240b4902b283a50d441387dd044e10a46dd92f5260d1da618d8b848e1b0ccc63944f9807622b48018327149e191453288b90bfe19344d78893112a226443b87f12026219447f89a7205a4c0c0ad80c90e921c44a348493093e2af455d870d095a13dc27c81d30ed21732475c32116e922b601d83270faf2a6c15a8abc8a67056c06485328e1b22b42bf857919a500ee236803b203a10aa0abc25b1f0636ea077cee30cc611b46e8870d1ff236ea01dc46d007603bc22281bb1566401c0ab84768f03198c23691cd180636ea0abd1a708da198ca0e81cb02ae43641e589bb28ae085433280eb0c8612d496c957311d614f492a85f90e221d241728dbb0eae1e0445890130fad2ece37a839e956703bc0dd84450cca1e945d941bb888a3b8c085866308da085455981bb0366097c51782e70e32108c2488dbb21a6060c29e8c5385ca0e22628c31b15c503be62880ef087e03d68038ee3021611b4331941d234e26ec16380f51ff6506a077cc51234e3b8c33287a5220603bc52081b70fea29ea628cee3021611b433182150366314421f90d30b2a060c2548ea50b6e0d9e1b3847698a3219c33287a501df198c2368215220646bc13380ee8aa71fc480988ff134e40b4981815b01921d243888553096b18f425a4c4b824e3e1c76e87ca873f1d641ed839f11761e0a61dc3db26fd17a6322858305f619bc38888950bd24b7a403c9a7260603244034c29927e2e1a01dcc29007512d625a85b69853198c23682151dc6469c4d48de9074203148698de098330c6c5304c03a04247ba5f4c43f0cc611b410a8ee30812469ca0e89a924660e840e54bd78afa561a01dc66308da08548d38de900760c525d9c46d042a440c8d794250dc60b04138403b802e00ea59acacf007a321a56fca8f007a309256dc5fd2a6d20f6438883d201219a256bd5a714c11026743840904492abe80987f1087a269c47f878d0192056c388919e8c132c8430489ad91423232024c049064a1c2e19b8c2c8dcb12a4253839c898b1ca437285ec809326b4192804908de10ae33289fa8093571c3858ae50c16)))) (q (q (ReplayFast.packedGroup 6 0x22645f287f1202621943798087043a40b427e815b0e92124c84a437d887a1944a0c8f710cda21bc05943678c8a116432894190cda3dc408288951772287c3f8843d016501b60a6814900da02b218fc149269a053217ad5a716bd099e570905115ed07c60248d7b03e2099c1928bbb0c8e006c67a40ff8c8e11643288f71283219b403080ff112a404c18f4267809207c41338d7b064a012417a83550c8e006c30388a119dd0d562448bb885eb012422c8651024a0bc417a86471ee25064336806101fe22548098a1f063f41441aa42f597720bc687d857727a507c601d804903b70c940f841bb8aee15f460a4197864a0c6c5f14049807601dc5f689e3009206ec09282f50592065c2208f771932076c5c982f1194217f40ce41db85ea42b4024419780ee00ec5f686510092326c2298645086212148068ff30462065c0ed8ca0832f018421889e303a2259464c957f07ae065c42082d70fe21d2436191811725076e2fe81da85eb01dc53742f18c8e00ec03b8bed0ca2012445086150b2a3274163c9d10c0e44aa0edc02507da30b20ddc07700762fb4328804915520b1c63188b90bfa076c64d82f11726191c0dd889511321fc480988650b0655ac4d388ff26061d24064815b0e2251a46e28493193a1bcc09984fc85e30db402441db80ee2aa41638c63117217f401d8bed08a6076a163c07700762fb43288049065e326c1b68b9327b64f5c2fc86070ade162c64e4013814a004a104c56f0291067622b86510c8a19b47b89419112a06743f88355016a269a0bac343088e05d49d387d5144d05a63a48aae80ef01248c8807681870c6433640b380c226d410e40778076012481881690166194432280770bf217f430382c7088a030c2298999045e08c40c380f702fa3b7417883f51dee082412f809910910bc61788b9d156232e2178c59502fa0f4c2da8ca70e9221d2061c0c3172e228465742c7858e0cc463683d318d10b1e06183d3195d01de09286510c8a19b444a889f2026211403b8445058e114c2189541066e55fc4b642c78cca1e945cb9303205a1c443a48a150fa230c203bc6510c8a19b444a90132b4e1fc403b8b83137210c49e78697043e0184136c0b506a905a6059816904da1944322866d1126403444a8315088a22e416383f526a649ec3a495b5172d0b1e45c8d79002e2e54a978137194905a6059816904db17f4133c8b9062905a632886450cda225480995a72006194403b833b153102ce5f8903116c202cc2fe860717ee22845f940b3a0622d840b48bdd088a02cc5f783430b5a0fd45fb8d232aad02ce1eb844f016509760b5820c818717f465940bf8bfe02fa024c049164e182c061803b17da278c12e8ca10322191471c8957279a225444b87f10fda099c09293951726327c47f89a70206089e080822684cf0124593803b17da06443058aa9132a30b212ec049164e030c01d8bed0b7638e44ab889518c61fc480988b9272a2e4c47f907f205a056c3a494852129076e6aa8c9e818701243858c9a817f030ca5c40b385ea1dda03bc645225a569c63340498076012403b8d7b15ca02cc49288a1157d02ce572864700762be43288049087e19b444a80b303b62ca2059c64700762be4328866d112a1fc448f84571ee250640cb819d0d8501de05f80770c164e543228e392ade225444c88650166401c07590130fe2182c9ca8b9511fe40b4981815b0e921c44a348c2f0926127c65486f5194e15dcab6422782ba05840eec6872549060637885c68167182c32886450cda2254ab7843f03ba0d0c1f98d2304b901de305846100ee02cc33840778c164e545b0816917ba03ac213843f112a226403b907f10ca377c1bb8375179a51a437a80b30926127cab68bf282d30ad45fa40c3a1520f5205fc0bf087e030c00b88b9157e19340b48181149a2b942c18d132ad6224c44a8749201a1fc46bc88ff1652056cadd418182d202fc0618017157e22e421f819103020d0c1f98e39112a225c3f68d2314c626545b94181844e06443268aab06fa32a20b4c0bf018622e43268017157e2be453b8b610b0609b4ab58895112e1d243f887ed11fe2f340ad83d92b8a2fba061c43f02d21944061860b0c8a38e4ab7889503ba0d0c1f98d23073e298a05fcd7302d2194405f80c3949a00f458b40bf82d219943058181017e030c11381dd2b8a1d2432286510cda515444a840526d5089e0c8860b111102fe0c0860b02d202fc90881dd11aa4f4cac540bf84260e8448880bf210107764ab8c6482d32be453b864b17b903d64cb95ac809300ec02486650f4a049407a82c901d607746b98e7d02d22be448f8ae50ca2114c32289991fe608c403080b506aa210444a849d1bae2ca487f8ac682d305a417841dd81ea03ac22286650f4a2fc4595860b0c8a38e4ab78895194a404c1a18d73172e40b4691897d26061d241ba8711186251a437a849f29c103d6ae3822701ea077408c825d92ae2e0a113cbf11656255c63341dd86622c5a0b4c45303b903d61988bdc816715dc5fa40498cca00ec18a88b90092111400b82c90f4a29ec6ce88b3093e3ccc12e8f07063e064476c81c9068602cc2b780e508521134322945481cb0b6c16c8556816719c4449900d2a9e02ca024c5bb157d00ee07280f5234e3b8c0858145009200ec0b48c9b1a5232848f68c990eb2) (ReplayFast.packedGroup 6 0xc0a016c3290a26133493583af23c638bc78a8003052e1b5c02e802d15be14744aa887a80b70d3c0cb86e50a2613340ef8f27055e3a74893942d24be45540e38e2f1cfa3b64156805b026621ea133c2ef0392099c76c42898cca1e9416285f9069e065c23586652a8e17f417785950cbe16c4a94940d06f254942c688d505110b1633287a50d3e0bbc6bd81df200e07241628ed304cf1a8c133819107b10dce6f8871a858b077c34f900703920d3c0cb954705de35ec351826707b2064416283751d920a94151828d1daa384c4b08eca858b077c6bd869f05de401c13386650c4a127c1a781972a8e11ac16294270a3e49442a885570ea6535a133c3a111262254806901304ce35e41b942c585de1a8c3328625093e07241628407250e0f640c88e1305463b221ecc64d0c8a0f6433644078d424224294856f0ce20f640c88e1305623b521ecc8970fda225480984072b4e0f6453a42c585de1a8c3328625093e0034a3d9445058a18248e689b312d2176c2a7921910b212d2304c6650d4242248e591b10dce14a434492190ade1c6c31c86710aaa225406483390c111a7e33287a5069e065c6bd81df2a8e401c34f8379a8a60de4908469f8e0602c4332858d11aa19c47a18e2511262254158900d20261a642b186512aea0ccc34f46f1a24e517a015c34f00561e640c184971db23b14427814f03221eca372c45d2b711b5630985128d8704f44a046b3866e0cb454f46a38c9a1914886866d1126225480690130d3e1a646bc86a303222c3a351c651121e312407d822c855f1a8c15682af1c5e148c7b046a3a21a44647a5812d25a90e7e1cf8af68d3f292454690fd14e51a66ad38bca8cd71a8c33546978306098ca904691a90e2252333cf7313923cec4bd8e708c9735d42db46358952060ca2494688c63136c7eb46298e5e3ab2289c6650b1a23547a544398e8a50ca1b9cb4314a22ba49ec8b1a86070ac444842ff8b062b3211bc469042a18a488141df846e10e42dd834f032e11a410a8631220646bc39287271dc6044c08a830304e2469c22281df026a05441d98926807f0d3c1b981e306ee0bfc7838f15051a00fa0efc40127c626ec7938e2f002a0ab476281df0a2518c611b834f032e11a4adc4629a35e0c0c39382708c13404c3f889a715ad153609e85970a99152e4dd91a6846f19943d291a7069e065c7718113046d14e60a5854b028508de1a781971dc6045c6bd8237022a10fc21c85bb08d208543328477200e0f2c86c8d3f13764f8c8df8539115a02547f387490ea60ddca2d91690606503473c92190d4254345b88757274115363c88747027914765be82b516e10c8e211832288730d3c0cb89db05de22e421c843f069e065c204854d0a3a045408b853311aa045408b853310ce171c1b880b10e0614e442a881515222dec6b48c268b8f165410a8ec10a6a1b922b1cb7b20a2309a2a6c34f032e199428e8115022e1634299c613242213142994539860e4bdc6fe453382e200a228ed08f0871144e5248333161113f615e905a888f01f40ab443988720d3c4ed8196887310e41a7819705de1994412802b08d256243d28f4b088e17e426244478cc208f44868f570006177c79f86d5088d10e61a7819705de19943d28438898b1654a3544478b1a147428984cd0a3e3d847998e2f243a468c85a44398cc211a48d7860b1219104e2fe80fe877723b42094197810e19140cb90a92ab9065e0248087032e00ec6bd83bb08b243ec5778933087104c66bc81a1201a224c9a3955d0c52199c09844398bfa19141be43a1ab124d1a0cbc087032e012401d83a0880f569c5f043a184de19144d78407068610fc44a83f31a46404c21c8d73068610fc44a83f31a460e8221cc2f506861914ae391610e9255541938a74880f19144d788970f7a22548098893105e17fc1908bd108aa0f743ac869f0f06101c39a878c832f021c024803b032e10e41928aff09122d2a21cc7b70bfe400c322895f135e2d9c44a8899087a1fc48098865043a087c3c6878b02b60324388874928d22f4c249849f181a15f404586f709f910ce57f8d79167d065e04380490076277c322895f032d09be322895e810f012401d81f1010e111c8c8826f0c8a006c45c8125087210cc51c80fe887310e45e2444780760124043826f0c8a006c18d8c9288734e54177443385de17e45588d3c881f0c6c5c7426f86422f62043c1f1232207c4043843300924e54092865f087203ac2138447020a09bc32284591ee2061c20784c52ade2bbc49980fe898b283407f8bb0888f191432f8459283209be2fc85951096165432f85b104de13144a0443988b2165421c8447020a2e344ea860901fd111e3228651046250643fe85f913a224e221cc5950ca210e408284470c16314427ccbd711422d42223c6450187194406144398c8a1164328823128321ff42fc89d10c163142219c049002e191434c848914ae255c551408783e246440434405813e27e21eac821275d06ee49f8a5c810f07c4024803b0376021a1ddc32115e906ee18d83bb0c8a197c2ca88a1126a06ec33888950fe2404c4e888ff205a056c3a49095094e06ec33888950fe2269c064846106422f2c21389c5281a523c5ea43bba72a0e861908b5c873f0ad45814087802e35ec322831b15ee2d7c53a860b087a160cab888a1112a)) (q (ReplayFast.packedGroup 6 0xbbc6df828884cf077c01880090c8a2f8c5af83f9054a22544ae8be6807b194401e40d98012099c06c41bb9af606ec0ef80d9006209f4154834f001205f421f83f9288e0d0c32286510cda225480981d12b4e19145308a9d11c6115c1be42a98c8a1944336889520260d3c00481d114d223d4816837d0e92115c55783f5158509f6004864514ba29f41fc82a5112a221433641bb9af6077c06c803104fa06ec328800902fa10fc1fc9447068619143368893112a403480982a927b655543a491890c2a0bbc6bc8c2885531944322866d112a224c806800902fa10fc1fc9447068605a422b8d791ee20bbc0c3927e82d3404c5c38169205906ee01880d9001205f40ef827d07f20aa4156864d05de18548c487491ade06ea156d3db03750aa6018864501b200240ef827d07f22d7c1ab82a5a02605a4131427d801205f4041864504fa194433688951132404c43282a508764f6caaa878d16f21d243888dc525662edca3486f90afe1cfa152c6510cda2254809834f001207444e38b8906fa40b422b874905520fd4557427d97c62d9c13d93da84cf0fe421f8343025a511a131d02d2aaa2d7a0efcd7b01b200240ef85f9150605f42ca84c507a602ac32f8828846f1d248c441df84c6191411b865103be19b444a87f120260fb452f8a07150d098e11b8137066a0cbc5b8423788de00c419440d99af6098c2fc8237001203641fa83f90796099c328817d040a061c13e82a507a6223a152c00902fa08140c386450512122c14acbad27b23382144cc7d0f9e321a13ec431114d099e004803101b20fe41944263846e002406c83f90cca1854435425b9af21ffc8418d1e846f002406c83f907ea0f2c0188a8305de19346bd8329046e19143368893201a35e415442378c9a1f7a0fbc57901f621820efc65108a61f020b5c9d1112904b61a190c3039e05aa06cc009204e0024818812d0bf200c4004817d0c2a188410182ef0e06036432686450cda224c44a900d20261a646bc8c2320a22dda096c00908c617e4018901d0cca1e947178f2706520ab4328864515be4f3c0968331150d073e10c897281b345dc6e5807b039e46c400892928063276c77180090062071c6ee811502d603640ef80472b51036606c80311bba002408a816b0cca48bc331846929ea07dc6f88395070e247439e826283ef47b400441c783ee469a018cee3001209f433280d9245e08dc1338469022a045c6ff816b258e04e401881c70cc637c412d8289204241c4866848c85130bbc14a888d051212a4333403186ee00c214ac5fd1f190a265488c4f065e309a13ec009046e3b8c08a811704b9099e1a181ad07ea430c7c3820d022a05aa11bc00923da199406c922f00123b8c08b811502d6198c23492f1046e0e1c48e873d0c2a098e97d8766846f199406c922f04c637c4134869300123b8c331846925e21e9438d823706f618d2131c0090cca036491781df0eb6098c09e8d1883bf4a3c1c141c7a58e18542628382820f3094611849d16e10366234901d001300241a78197007e016e004834f032e016c06c83051186367206cc033001222e40ef805b002e072480180d91db20e844f4912111264034219813712990366461805b801222e40198445069e065c15e81df08ba551c4a3935d0d1622dca3783a10f22224c44a8003201a016c6bc906515d1016e3ac8afc806700241a781970cca2604019403f88d648fc22280eb007e109c04a4033869e065c33280330f4a0024235923f088a077c6ce8095007e22e400b81c91db206444a6403f888a0af407580c709fa0bb444e8289005100ce004834f032e11ac91f82bd26ba22dc07889ef0f221c9ca95854d10ae0a52015c27d10b5008e5d683bf19c1002602d803f14f600242fc84c50b2a16c401187032a4a02b403881c6804700fc004805b1c5e1c0c01195248013016c01f80091e961c0c08340098012016c01f802b2b8e15bc338889520261c0c7b0803305320a9478a88ab1e0d00ce379856280130d3c0cb802b00b600fc53d8f5703be1b9400480f71c5e29ec87f80d8801338bc6ce85390296050c7b2853f0a92434c2ea85d71e66176476c8f3f00661aac00184d50012126201fc02b069e065c0638111007e17e42cc887c807f016c01585871e963d5c01f8523020f1ce47b0403f869e065c01585870296016c71780c70222004437284cd1b3a049424f859902e23ccc76285b70ea600fc1348f27020e3c1a06cc401129a3c9c1568645279e0364a0c410d938214bc37e86b70d6a414a06cc4571889016e3328267069e065c01580c703be199402d81c91dba044469e86250e060b147a687531be228ac7a940c78586043429b80d9018d0b1623581c91dba153451281110c4a1c0c49841118b0e28c40a5814d02220762157c58722010a26088834680b71654015834f032e19943d2954700b60de43a984a70e0642540c1817106ea1b2438880011d8214dc2a2853d005204440a4405b805a016ca9586c284cf401c3d241c78f2e0e54350405d856a2daa02dc46b0f221d6c314402d8e4e1d7c4a0402b869e065c2358289005617e42fe82ef2352165439285b104a100ae1448513093e3ccc7ab86d5069e065c235834f032e1b94177864d1eae144c2668d7b03be0bcc194802b04ce016c0168ed90322067cac48f4b256e147c7b08e2f0d4e) (q (ReplayFast.packedGroup 6 0x1c01285f9066217f40a28607156202d20a2c647004631dc63c8ffd0b2a05aa05ac647191a20347fe4061906a3ff2003c335000e191c012c3370289001e328866d112a1fc42298f71279e07441988061004a0cdc7fa954502ca02d4a1487d31326001a030c061004625444df8ff52a8a00d40a78167016a0ba2195c62106550cd619880ed12a50b0e22c81050ae22182159c7031e9906ee19280488347119c1e4402588a61944216802507be05161988b7081db03b48d381a50cc611b4a0e8ee323da34a419a81bb042a008c3328447028a06bc31e82b3034645a48358a411b763fe41b942b38b2e18f40bd84a90b72520c74592df070e153a0a2d1a708da198c19a82150cca18840f98145228a482432185a10b3e1634928414581da469c0f9866308da4bc431081c71a52111c19a82ef1dc647b401186650346163425481451ff237c48b3871b0c950516332858d11aa008c6dd830705661c0c42a8c47052a30f2076c3350cc611b40dd80230cca05140768ee283774f143f19208828b0cd4011814506f215bc33288d5093e18843548d1911ee53e482941ada5be16ca0d5c1bb153d05160a283790046112c19a91a708da08541dc930a828b0de4011844b08da0e848d38215035a06ac1dc8df10852459c16180bb20be05121d0c023066a0bbc1bc86450c9a17e47718669022a045c44980bb10ee469c3ab8187035a05142e48df10952163c8b385b6870f0104a774383835a52221bcc8c3235d06be32185370f5103b61bc86150b2a19840d785ef01da01e408e94530a6e02f4745906a86f318542ca8661035e17bc234910501da01e408a837886fb191432689d314c90bd62c182f482a752cc0a985b286f70f443ac86cc86f302eca2e43478b3216d219ac34713b647b419a837919560c6c640437993b600ec1a391a71dc6042c0a2809f08da198ca0e80bb066a069411c81d90952015412a83d106f2103c21a874f0f6a4ed21bcc347234e3b8c0858145013e0cd422381a513b631b465e864f0ad22f5c65c43678c9a274a1abc78111190d1e32691a71dc6042c0a2809f08da198ca0e89db007606940ec8645029a15bc4e94335a7ca043c08580bb035e18542858595117d0ca63a082ee862f3e9c4204303866e2a2a17fc3e726a10a562fe829485eb15dc55e429587a222020f2c64d03c90a264ed803a84c71d649bf4111818e0442011c2c5069e008c043803b052a1914aae889520260bd41a78023010e0a241a7802300760a54322808716be557444a901304c61d2414a834f004600ec043955d112a404c9818711087a1fc410f80c9113221942fe800902fa3714a348be5092615f437984f7095a2f9a14ac34f0046021c2fe8294858b40c400442958c8a0024818834f0046021c326866d112a1fc403b84591ee2224ca0c8105052a00240e882c508b20d3c00481d1171a10f405942c5862e0d9a14ac34f0046021c2fe8294854b1fec6d042958c8a0d3c00483f9087e008c03b845902fa3dc40c38a27083a11da018c5fd2a25008e01183310529008e14a80230062254a14ac023001200c49d281df83be2f8a144c647119e557213ecb5f06da2f8a12dc8c1119640347ff82a4820f1fc405940238012008c1fa829520620cc40838237866e2dc2083c6450862114c328834f001205f40e881070cda17e48c487490f1608dc13e88c0820f19142188893112a40343f882c51fe5008e14a8331052a0d3c00490310862114c01193a50ca207443228289020e096c7f985f9046e0b14aae8b8e858b114c32880b309090ab62be93aa84b71944083866d0c8e2e1c12d8b8e852b008c0049031274a194432282950cde19b42fc8adb055255745dd42a98ade162a14ac009274a0a541fa8463063219943d2800902fa309437a879b1ec10a56011800920624e94328829501b2191c18c866f0cda15bc2fc858b15b503665d681311775008e0049031274a05f430a85ad00460cc406c427d81664c1211bc00902fa1fc43fc8841119a54f4aa083cb046d03662ca80d91082404c82a9540820f227c42280d9866e041a011c00901b240c49d2812502fa09f421d95a71182232c7ff8871069e00249d286450ca219bc80681d10b36008c152c0b3045d008e22b8022816740341088231049202ca13ecc7d1712271c0ce860704f90a5663e813119110a26806888684fb4844642426d953e1914a8f42678e6a3d820bac3f502e907de229843d0ca2084433693cf1ee2225403087f10f6209b410f41df856a303a0ddc2b5159d05a6328866d112a084421e87b106f903666bd800902fa077c0dd80d903ee0bbc13e83f90bf246243a4803102d2099c32886452aaa232c438866f0bf2181c004817d0512484453542898ade162c46a427da422223a133c0090c0e0f4c53f41f78bfa06ea0b4c00901b206ec2fe860705de0f4c55040d99af600240be81bb0bf2077c06c81690ca207dc1fc91890e9217f417780090c8a55546b788cb10e22574337857f07a62efa0fbc00902fa17e45418dbf0c8a19442fc829508ae07dc5dc93d70c0e15bc2c582fe82d30364004817d037617e40ef803102d20fe48c487490c8a55546b788cb10062daa0b4cb6727b2303a06cc00902fa06ec0ef826704fa0fe406c86450bfa181c1778169135a2e320b4c1f712ba115c0b4889484fb17e400486450bfa) (ReplayFast.packedGroup 6 0x6ee1e98c330e9e18542ca828b0dea1a847ae84810f2d02d605a80490376285c66580ff0bfa07c20b4c0490c8e05a42fe82ac82d311643238168816b56f405a42ad810e006c6694107820e210205ac0b519dd03b603b8007055a1104121846108ee03b45f9832117a903b60a28647000e03b477191a71f52043c0d281f507a6024c0a6856f06ce0c8462c42ad80ee001c15680ed00920c9460642ad80ee19944fd8c0d07922fca0edc79111a101de03b846b000e076c12193a50e0603ac22082bd20fa0b9c15694af290a20ec44541db8cca1e94365407780ee051432381d10c0e076c1b983d900910dce0a2807706e6076e0038461203a076c0768049063b0c845e741db800e110423084770796181c0a286f3263101de0a2864703a2181c18e834f00ee076c1ecc45902d1076e003834f01da076a18ec607028a0494215831d07b2101c02489f501fd101e0a283738c8e181c3288372863b181c4ad889520260c748148bfc863b0c740dd43d98c8e1944336889f108a10bca0383e303750f4e65c8295194d0f262288317862e52d21dcc62114050d661fa81e0855b4f540a1414587724e541ac80070772090c156814506b2001c1dc84410682115421b874f276a0a5446088c7105a4e5c12a8321079203ac108948105cd0f265ae8d2916fd05161ac8145000e0ee41218b950e9e4ed41e880eb118e004c3de953f22862e621acc14500920ee4230901d11d505161ac80070772090c4c78145055b2ec4075806300262eba0a2c359028a001c1dc84570882263c9d280eb00261dcc15680f72b09051600383b90882090c91d83cb131e258c9d2864516ca2d745b584370e9e4ed414a806326fa231c5b68b6902b620b4016865f014a186c10294cb028a43a43c94359800e0ee44c78243274a2e8491d896316c60f2c22e844126ba0af4075907d084e004c3b982e7120e10a45d28703120a03dca57948500220cfca5983590cce4deca7387f703f22ea43ca85f68773001c85683b907a619141e48bb887a70ee41e98b671746001c01f835500910f4e003866514010ee61dc95bd07720f4c33289fb064a2d821e9c645000e258c5b583c9a67e3ff21dcc3b9077f0cdc5ba43b9837600fc0034025804a1ea2096c3f502590ede23192388743194c5054387887e1a721bfc65725190dee2fc837e86b3097c25e41759a4205d2163c7530d2d0aa6221840884db0edc375424388823dda0cbc04919450176164805c80670744019416b869e065a043c34f010d01de1a78076828b11ac40e40ed92c600ea003c14502d60bbc13680ed0486001c323805d12ca228464687cf18fd05ae0768651000e191c0b582c6835b188424f955b1016056c06482a91b8a1af40d642c78486017401183b884db03b43288243028a001c323805d154205ae3e1849f0c4215bc33788950fe2404c1bd40ed84860514003864701da017453a8be51142127c3e1862105de15bc326866f0bd205aa121c145000e191c076805d04860bbc2ca861504da19441634243800e0514076805d004606ac121889910ca225480987f10bf6133401186650afa163421e9583134e1c440648557229e124c1ac838683571d045ef4145821a001c323805d074205146468c8f1ffa165430a816a828b0e840d58651000e191c2be866f112a404c83c800700ba008c0a2861518f10e86011810d00ba0e841dcc74118e90e86003843d03561944323805d004615f42fd824305f655ac1bc889511321c443a4815b0fe221944d380c928d2124c4e9838798ee0b0e25686ac835701740768023021a06ac5f2400780ba001c1b6846f01da008c13e8b850ca219149da88cb10e219b43038b8b021a298402b8b8c855318846e2945d0b2e1d5202ec2c300ba0e1c31086510552561a1c3c38700ba00f4003836d065a297a1c3c2c3021b02943108587093e04321bdc80713a10b0e3818023070e0dec16182b5222e315a161c02305850e1e02e865117ad0dee15a8cd280bb0dec1c3805d0742193445082ee8743561c2b787c280bb001c1b680ed00b90e1e00380ed06f618841b6832d15622d721bdc0ed070e181c1bd4387865a2f521bdc57d0da10b0e695939b22ea4c4416143798ca21a443364373863a19b219ac78713a50c662bb8c0084f71af43aa426d804606ae5ef806317cd001e00381ab066a03b45f18651004631cc284826c835703b4003833503560c64322895d04f62cd219ac33b0662001c076802314ea56f454d42e9856a3002030c8852b0d001e68d806101da09ec003864700460cd4174831d0cdd0ba62b787c305d10cd663982b519990cae310820a80ab12a402a939b05874c6ca3441a78aee31da0b6c1a702d904de0528482800f01840038a6906662e22030c00700460b0c323833508a604dc1988aa300c22a6a161c3310676298205ac0b5195e43ec3fd93b4816b191c32882c30ae202d44c141af8a1219ba061c34107a24dea05ac607195d001e06181af0c8e001c01180b518e610d46438ffd112a1fc410f821d0192056c1958607190902d606185f9035e02d4328800715620ba4ac340c3835e191c05a86510cda225480980070046030c8148c72818706bc32380c301690ba62be857719dd077e081819f279906be0038b89016a19442cd9586829f40bc45d837a816b001c07681de804b08640d74007866a))))) (q (q (q (ReplayFast.packedGroup 6 0xaf422082ed0e2204c4213846108520cfc1738255086a017c1e884350c8a04e63a785f280bf2d0c02f8afc826311840dc872712d5043e0118c79056a3362030c02300b6018402c89db00ba091c087831912ae069a087c05b00ba0164030824700464e5432289db024a55c444a90132b4e2e14087843d0046016402d89db024a182cab888950fe2404c4d3821d20a21e343c580c902b626fc5ef8c790e221d24a34819d005a35fc2538c71011e0d2c13b410f887a008c32685ff135e561c4498895035631dc4df900d0fe20de40ef8d49044e269a030c05b00b24e544ed805d021e01842bb94bb037d01863a080610afa15dc5a888a115dd043e087805b00b2276c0d7406196460ad45ab405b80b21184030801700b6198c0988947274a48fca00854b027104c6030805b0cc6110423081fd00b2051c030801705de193417a84410c8a04c4337825b112904c600b82ef0c9a1914337820b1129016e02c8131274a016a098c14705ea018400b82ef026217fc33888951126403402c824f20060a2a127c01705de110453c826f1a92419407b824f14c904c6098900300c104c602c814700c20bd4098801705de1934322866f112a0a2e220825ba0ca2682098c01705de110453c8a4f02624d1c55b889512ea082e832837c80c301840038023028e0164332820b04b61c0417a864505162e1463b9571087a182c32788951a3a55ac3f887110e92269c10e8d7f0192056ca34906b0952129c29b839d09690a2e15a8d69174d096e003824780462c6415a8b3a8417008c0a387d683cb0ba45ef4061828e018401181e5067230820f2c03d05d1018601182f500c22a6a0b4c00700462c64527803d15f5051e0a3816903c9051e15681e5028e001c3a082ef05521914105800720521d3c4658d6f10e207ae7fe8b2083cb051c0f2874105de0aa4a5d9561021d079615681e4828f051c15681e50b0606be0d78651052906be32281ae83cb001c52582b514ad06ee1fb94ed147e235c0dcc2bd088241f4213878e81ff0af44e7405980b207440b581bb272a06e401d804901fe2d8c2448ba681ff1914092860b03ca30044fe80fe83cb006c18e41b98516191412d805903764e540e8816b055e469c77180f703ca091c0dc860b07d20d7c9da874f0eae231c4658dbb0f7a21c4520878524861fd43798bbe83cb2e745e281e50c164ed42bb872303d50abe145805903764e5415781bf837e2daa157c577021d0a2ea5d805884b706ec02c93950c8a267c2ff864d0cca0b8419a41bb80b206ec01d81690376016401d874111720bbc15494bb1832298a0ddc1bb009201640e8816b064e29e412d8957152908c639185ce837701640a3c14702d3160c08741478c8a182c9da88cb10e238e49218a80821f123c9da40598376016401d834f021e051c0b480eb1dc603dc1238b310d062d5c9da85770e46018c4608b532122173c157414780b200ec15681ba821f016401d834f03761104230805d23da469c0d28663283a3b8c10a89a9285e10a43ee869b070501660dd828b00b24e5400b8147021e01220a3c1bb00b24e5400b82ef0c9a0a2c0b58645028e28f42c189d315f5051e9ca8a470912295a02cc28b0c8a051c02493b5119601645974147851605ac0dd8147024a22e451e874115f5051e145816b0376191415c88b901d6051c57d84891675051e9da874f1182232c80688711ffa2c0c7fe865108b208bc337866d0462061c2b7857d0bf203dc0a383290cbe4d6c5778b510a0a0be2194caf10b162d4a15cc74115ce2bec491841285170db40dd828b05720122170d3b50e9e2042145c1bb064e01741458a5d091229b2145c05d002e0bbc145832114e50ae602e82ad802e0ca2145c05d0912240420941bb8516198c2e282ad000e008c4f3828b00760b840b481bb041e0ae45918b211142018c58f42b982d2569c15c82b511824cb45ab93ed16850b861708007064e292a170c2b5000e06ec6b48a568517001c14a82ad08b21914170828b03764e54ac483bb10c10b86003802306e50a2e14a82ad000e0d9c328828b05c213e21b9c01b16750d9e003848916410b862d190fa855b001c5688b2e852b001c1cf428b800e043c3a0831b16450a261dd83cc84df29e427f8ab684b709bc53c420b8c8a29143e38aee84130c9c199893a83ef14c41bf41f1a2ea4c4411041bb98a22b920b4c28900ba05a40dd8295168506ee2dd91a7088e3b8c08586450c9a01740db815113a615f45a88a310ad105a6322864d0aee274a0a2d5bd15c1043e3a08b3081db043c451806f029502ce103820b013202ea03bc8950fe2224c8068ff308a610bc328864700ee02ca05ac0eb0fe2404c832907f13a20b84489880680ef10d444a94c3113d01760868077000e02d40a2864700ba11049d280ed19a64194ace40ed800e01749d2844101da19440a286472052419446588951ffe19bc405856f0192053404f890680bb03b400381450c8e05a402e8cef19963ff422284b880bb19440a2864700ba0744092842f08a607dc443825b201a40b47f9877913e202ca0b4c0ed028a191cade841119dd03b60038963028a191c60a8ffd112a404c8149065088a2ffa05ac0ed028a01dc0e88125016a1c0c0b4800708c2110423b82430ca2051432381bb08b240a446088cb201a3ffc4388231101619bc07b80c90411) (ReplayFast.packedGroup 6 0x2ef4065801319160c6c65a4013800e32d4609800719f2334467b81050e4640a4460909101d60e840098cf2820f1924218880f238623c4826883f10821c4c3f888ff02ca0d4441b80b701a61f4c192881e81bb28dc11740c38662001c06183e301ba56dc5e490290196233460e8845101d040e2de868f0005037e052870281bb030cadb80cb0e9e0f8c06c9029118e1ef402b800707c640a44668845101e043460b40d9800e05e2067c61f0241032e4ed89fa8187001c0618cdd0cb6001c2ba8cdc8187001cadb8c7b1756030c5008c048187074432a805f01690306810917c817f196c40240b588a61924217880f114e041c41f408780661f24177407b836a24443b1870880ef001c7878c5a80e328cc1bd80711396139c7e5407189e63f1202fc007140a33441f38c5480bb001c67983e319ad00f60038dee806735ec02f86c500ba400c19d803d0065017601e805d1571012607d80c2807b00f4362805e807b012402f865b0c3e42b401e8077067601c41f18655010e0cc454e407780be00f432d8049215a187c10d807704fa0ccc53e40778caa01dc03d83d1010f1d640d08a670c02048203dc33318f901de5618a9f00ee40ba01ec7e3007901de25588308093017c9d6805f007a187c1118419278a05b423194d300921e444f74071866229d2031c331066e2a1a02fc36d0076001c3d28def0662400c553403b8f4a00ea02ed0030e19016e003827e80b3001c6ec40578c02450a01ec03d215a540a024d3c5044605dc0b680dd0362081403884e2807b00f436290ad062900f6003803d1bde0db43d2403d800e0db4569403b800e37bc5694031800e33da011c0eb20f9005e90894b728a500263a488ac800f001c018802308d648fc004803d00b2017400b82bd088a1994024803b000e00c4011846b247e002401e805d1172568c19d8893201a015c6bc805e80af0cdc546403b800e00c4011846b247e002401e805900ba005c15e84450cca00ec024c2151be61e949179461220500ee02c80310012017401188b9000e11ac91f803d0076191433287a50a26557444b87bd0092301c9508bd30bfa098a024c0230012017400b80d9112a404c90d902c807b11141fa81cf025a0d0c77b90c313c900ee16280318062016c02c86450092017402b9179048e00ec4b88ffd056a227c4a28c708077001c018805b00761914024805700ba091c01e81131f0e031c3b68399036e054408781d9135e22543f890130da65504ad387110e922e147fa815b02fd00f60f283310079015e02480070062015c23581131f0e0af4184807b288a044c1d7833706a5015e024800701d6017402d803b0c8a00c402c86650862015c0318b6318020c643278ffd1a3a225444f87110fe2404c42280b51fea55049ba815b0e922feca34824d059d018e08c83be80af2bec5738b3b00ee3ff2024c0310676016c181403b800e016c01d93130092276c0f2404980b6016401d805d262645e4123803108a6070c4b8403ba00600ec018403d963204645c2403b8676016c019c331153500c6003805b00b200c45fe866303fe016c02c803117fa199455c8583199a193c02b82b51126225463990910fe2404c45c803317460bec4d3902d11fe1c44064874902b63b8c835946901ee14c424f85eb199500ce02d8059199a0ad48018c728063016c02c80070cca1944322803100ba2cdc6668577056a3ff46398893112a03ac80687f12026562c661931317460bec81688ff20ca1c443a4815b082e02d4a3484a7093e09dc312403180b60164322865113ea2ae42c1803d0cde31cc4498895117240343f88ccd01f602fc116819f0332400c5d189a711fe033c06586870fc2059a00dc18d020608b2003c05b00920c9402d804900760164003805d02d62ff459b860b05e23332003c05b009200ec02c800700662ff41b08ab8800f016c024803b00b2001c1938a7c800f001c031864700b6012401880630c8e016400d400780b6016404388b9000e2cda031c05b009200ec02c806306aa2d9a031c05b0076400c0b4401b955a006c567406188d61d8c180891080bf0cdc539405b80b6182c9da88cb10e219c43a783e9118e1ef439c878480b7016c801806100c6017c3a0805b01d610dc32280590cca1d3c9da9047062e0f8c11d88c7089a102c416835d04aa0bac3d287190e2e094458280c11689017e02c805f15d5018e02e8061855a016e030864500b6018c25b936080c7001c02c8b1d056a2d2a030c645000e016433287410e9e0bbc030823b049a2c6c1978a5080c34ed44658871000e016452980571695016e00380590cca19140308aeb0e82016c578874f07c648bc3b182d715d10186003864500b210dc02f80070e9e4ed41f1903f118e232c205882d1ffe21c41ae80df05a207aa02fcb4b0e82018c5a688a11691016e0a28aea80b3016402d805d13b64e54030844101d60af401f82ed0e2204c402f86450272051c8328b6305762e820a3c7fd112a3ff4600958b198d04e657d8b3b0ca2279cac0405f80be018402c805b01d60af422082ed0e224e544ed81390c8a10dc3c688c5037d04e6030805900b603ac15e844105da1c44323843520924fe202fc05900b601840758131084e110423082bd08520cfc173825505da1c449ca805d0c8a017c57483d1086e04e202fc05b00ba016403089db01d6)) (q (ReplayFast.packedGroup 6 0xf2c18e8701033e3b8c08591a7068251e40b1833527be01442b680a503f2111c1ab44fd865a08ea155c9db053f0cb418d823a85270a4c7088eaf05223a9a149c29f1c1e0a4c706429f85560a7a27cc4d709b239a227bcef92a3a537471f44d789b6138c27784d71cc5138e27984f10c61136e51a952709ea137c7e944cd8e06126225ec58911b912e61f7885e87130e241a18400896f119c3b74499893221544bb88ee8933215424c84e7099e398a24cce5909b63f0a00ec5dd247a0072242c39f29c111ee10583250475097655990c0846f041485d8a5883b31c0c0ec41f3a35a4dc20ecc7a5073e3d820e3c65b083e0af4160886d260106ce3d190fe834b104c19b832d04b503be09f8ee281973b8c085846d078e06ca02acfdf0e6a3f72028c051046e198c2368ee3234e071ca0e92f1021606940f9856d01de032c23b844103b20152077c9db046e38c44fd4051846e0304331846d1dc6469ca0e810b034a1014065805107f20972028c371234e0694771810b080a15b44ed91ed1f5203bc10680510f02199a077c371019611ec8d381a51dc6042c202856d1f5247b44ed846d0cc6085423a87810cce014c026814d0a76151cab9864301de121223dc9db13ed1026190831b045d0306204838508f603041908c4e88f7102419280c0881310244ed816482df1c8c0b78f8f13463f3a1e7d5b913d50e1699587a3070a27dc9f689ed1d5505be391857302dd0f1e2208a2f12350e163d18384818303043d180c1264e0e1699595cb21ee47ec9a540c18fb64cac8d38447078e03046588cb30ab232bc3798573095a15742ac865d234e3b8c23682150b120e121e3c7db234e111c771846d046e4cac32e821516622cbc2c4855d22fe2cb43798573095a0e167e990210f76408c37d86b50aae35d415085428183157499580c10ab21f6c65c8cb70ca651cc30283ef0cba469c0c38ee3021611b4a0e867b078e36ec3ab8a67193a35ec5cc93a10662079c3a48c6902b611140759251095205447fd83cf07090f1e30283ef234e061c3c886af173252ec19881e700063274634815b0eb211140758ca7036e0d0c4bc8c53141103063ed83ef0cba469c2238ee308da4cac10a80c10f3e46bc6e686810cfe4bd4371876727fe04fc1d9859f109903063ed91a7088e030437985590e06197433e8559234e111c7a18f39099e136c7978e2909520f1a060c6f30c1a1974771846d0cf604fc49e80c11e9908de32e857483ff07fc24c8b5f0cba08dc3d1839309322d7c0ff82370f4611b425b83cb08f610fc5c2849916be07fc1f483d115c64d245c344b783fe08dc3d1849916be12dc6938ae2896f2e2c11b860d097212dc53044b9971612645af81ff046e34bc07b934b0eae43dc38e87a308da1bcc2c08783115e22c484890132b722e1483c90351719126624c81ff0f4608de11b8b888933126457193ad03fd126624c8b89096e24dc53044b783fe12ae3d1865b21e912669608b8f03fe196c1f784532a7a20fc308900d0cfa07fc2c48a611b9e2e32247c8d3118d123679194a11e3d122e3a191a080af0aec32483e70e9e40a402b88cb028e3ffc0d64489839e1c041134485a96610a2241c71504f9116637a83db0eb21dfc45890132059112e344944e83a7358c68381d31ad90a666d88d170532342a221c27d065a070a21dc17705ae04140cb4433866a04141b340078866001c219805b07da070a219c05f0857016c197441384160cc4117440786124e5c0b3402f888a10a47f3802f01c6101a101c4050405053e47289030e661ce47f74077873e01dc77e814e88233dd414b8e36829f093c1138247029e088a207c66700ed102e0b28409864206fa203c41728150f8e0fa872a87b31c5412d432989d2211c441832887a73d342df8f388057118c3b2802a879b16245114007800e28121e4c00714390efe00389f2875f001c51643a1800e284a169c00705a50e7e00392e4873b001c6764399800e53921c1c0070fe50dfe0038db286fb001c851437b800e39fa1bcc00723550dce0038a1086cf001c5834361800e27721afc00716490d760038aca86ab001c55a4351800e31ba1a5c00717f10cd60038b32865f001c5694329800e183a18ec00719590c660038bb4862f001c6644309800e33a2181c00719c90c060038c9685f7001c67f42f9800e33e217ac00713190bc60038c1685d3001c5b742e1800e302a16bc00718090b460038c12859f001c54242c5800e2d3a161c00719e50aee0038c7a8573001c56042b5800e2cf2157c00719b90ab60038cd08553001c5ad4295800e2d1a145c00715e509fe0038b5484fb001c5534277800e320a137c00717d5098e0038c9484b7001c6454251800e2c52127c00718c1091e0038c428477001c61c422f800e30aa113c00717b5088e0038c4c8417001c62a41ff800e2e420fec007177907ae0038bc283cb001c5d541df800e29c20e7c0071701070e0038a96837f001c62d41b9800e2f1a0d8c00719d506be0038c5e8357001c56e41a7800e296a0cfc007173d06760038cc08333001c65f417f800e2d620bcc007183505de0038cda82d7001c67e4169800e2b620b3c00719ad05960038cba828f001c6484145822a054209ccfd1249a3baa098c75f261104b630b8659215d04662b982c2821f11ac980410d882a49ba009c0070186) (q (ReplayFast.packedGroup 6 0x1bd424641db84060d5422e838d022a0b3c0ef81c303ce099415c8833065a039c13e865f005a18542ca82bd1d5a22840ed4265a74a0d520f3c1c303be045416781a729760ae421f81e7065a09f20f3c35520ca06ac3fe91d283834cd41aa41158226070c19b832e8227077c0e081e7034e198c22f91a71dc606d410881150226070c1ae954707e2099446f80e721b212d43ac86050e924e82132c1b50a66171c1b881690b1a02c4266421186aa080e19081c28383077c0f381a70572058c1f4864920521d3c463937d0f7a469c1ae81c101ce18143c481c283cf198c815835d1a52039c0f38e310571079e3ac90290e9e231c3de82ff038506de0e88e8f1d2a3a4474b81fb06523a120dad1a700ea3b8a0cec19d055a10bc0f2419d885a10d40fe4173844e4b9c0d7416f84de1c040ff415788ae084441b82b704550516235813d1485045e806883f10f1044e089811727da47b41778145007a1b3c8d781df034e0ae43ab83e90c0a53c20a2c66308d205148d381e9074a11dc20b84192731051610a86b1234d045e02c811702264fb40ab81ab03be47b48d38145234e061c0d38649065e0bbc1c682f3000e48bc3ab83bd076618147848f191e3a079cab484b30db212b4312874d04f2129424d8f1682db11946be823d036e209a0afd3d5013e04ec483415181320f8a05dc4db09ae138c27c8e6081671e8c041d3ad00d311741e7804389560016059847f016600149ae845d212e401c1d894cf0176020c021926900d219aa059c005200e1e4405983b107ee1fdc0a893950177020c19681fe816711740028791144a02ec3ab9007121611dc91d841708324e4418583bd01661c0c0b7816d010502ce00287630f22117423b8419061e1d8490b830b077a48ec4858a2501761d5c80380b302bd05be05283b8816705b40e782470e9e02cc9d0416d865a07fc15d90290e9e123a059c5f90165057e91d845d1216020c0af95a129d5057ea42931124d209944708e4b0022044413f40bb82be11741e58477083203bc23f80050f22289418583bd02da02ec101415fa00e038607083e907ce0942070c24707e20ad2002d34b000901ae37986f5187901a638185231561010e21c930d00d60a34034400581c2010c1fb900708c6057c23a800502a3086c0a8415f81c2086c02183f7200e4d740a8c083024e52ec0af40e1a696054407081cf065a4d740ff41518086118c23a9395039e0cb40ff8005857a03bc002809521be0ea41a488fd0615046619682468087118c485847f2476010c0ff87a301030cb40e7404388fe48ec02187a304c60cb40d7404388fe1e8c803923b0102010c11786f50e9e0f9c2464043a00e010c91d915108c6105c1e183b7121611bc179812520a2231c431832d010606d451f82750f42093c84d81110c7206fc381839f141e180425681191f160cf4741410b844e0cb4137408188fe1e8c021915108324ccc07b8463082e020491d900705ae05dc32b82bb0786061c82888c1201a08b2063d4bb06cd010e23f84631216401c8a8841708820f041e183071442031c3d1810b0086020c093815102bf0cb415d415187ca3bcc75e825702c607fa093c32d06bd042e13a8a3f080a050a077c46326d9020e1178251039e51f412340518e9e059a017c9db00120eba00ac2b507be0942004c45f0cc6469c77181e9005e276c89f8083033a06bc3918701039e3b8c08587b90012005402880c106e20e7c128860d0ae6032c3888715045e0f1c12786251229032e1539302802b117c331941d234e161c05084a1019614bc2ef815680133b8c8d3801502a2049c2b68223049e09443ac860507ba00249d040cb8022032a017c08308be00bc81e8408819702842b4402f833a36ec3ab8701039e020c8d3818707960ecc1558223045e11540fc802f26061c440b9402f9b76469c1d989db1dc6042c3318187033a1c040e787570796020c111845503f20aac117821508be5074017815f084643c40d780cb01de053c93a82c70ae61ce4060849f02dd0b1e07782f6819706746dd91a70766088c38081cf0cc60aac1178ee30216085422f941d030e1d5c1e5808308aa07e401788c1035e1c8c46488a913b6057c06582c70e220b740a6856f0e76161c1cf42c7aba6053a065c3f904a2198c771810b042a117ca0e802f1b761d5c0d780f7234e061c1c782db029a032c2b7824f0c0a18ca0fcc223048e0f24830902883d342dc45a87a0833b0c840414173a34e117c21f84770cc6507406590d9203a55cc1bb88ac8107276c331845f01061bbca0682ab0d6a0d440658441033a1e041f984768107276c11d89db0dea0aac041835102e6401c0ce408393b60aac1a88083033b117c22084770796276c380819f032e246c814874f03f2067446382430f7a508419a408381d6117c2208477010603bc350408388be40741f989db0332198ca0e814d01060b1c060931f0ae6204a041c9db1dc6042c155835103f2065c22f8663283a1c040cf843d088211dc1e5901d066a19248d38187010604ec1ab81e90fd6404c981878b0e221d240658db711590d5e302860d033a14cc0b242c793b63b8c08582ab06a207e40cb845f042a198ca0e802f04761c040cf901d02be0c7476f91a702b61a840508127033a002422c415f8cc6117ca068781058e057a0fcc9db05560d4422f844108ee) (ReplayFast.packedGroup 6 0x176198833b016e017403d8a7f26262f9203dc05d08a64eec98990ad14aa10c403d940701d24dd41e58abb03c2050a03dc98b067e4c4c8568a55108220ac6b880f302b60fbc6dc8abb0e9e536202ec0bf108206ec05b81ab019e10bca0393bb007e40cc01f83cb00ba11bc0618619198a0fb403d8352817f033c05b81bb041e11ac9dd803f057a036c05f845301b902fe05b846b277600fc15e80db085e01742c480bf0f56077c59c40dda936041a06dc82b0fe201745ff8589035a02fc58040d38cae114c06e8d9e816f0bcc02e821526560cec55080db019e10c410781ed15760c144c28143067e113c24e883f108220dc3f89013134e23fc9818035016e1c4ca4c80d283db017482e8841076a050c9a494bb14a907ae3a78b3880bb11bc0f58331028e07b402e816512c6263c17880cf08a640fc0b3844506b20de44eb405d83da05ac218845100ba348422281f9019e050c32483d723864b0c82680c905e21c4433182ed258e28bc413405d88a211bc0f6843102ce017481f92c3019e08e417841f983da05ac1fa8d21088a09b41a180cf1a460bc43fe90fa83db09fc21880c105e207e40f689e121fd07b613f81430862030417881ed0407195c0b541f9a3260bea0f5c05902d107a622f82590b5641f48a2855483bf464c66a41c181822b320d3c1a707d60f9415641a784160f8412340cf834e2edc0f580cf174a06d621f9338819f069c5db81eb019e2da4abe81870cba06d45e087a326961d5c0e08aed0cfe17e41f48bbf0ca6299a0e0c1a7176e07ac3d180cf1a4e2da2067c1eb0cb6033c0d38bb703d608a40da8bc10382050c3d18928838306d45e081a7176e07ac9a5875703822e940ef8aed03cf1e8c9d641df8caa064430283e914cd07060d38bb703d61e8c36741b583d618440f58659024105b632d844508da06d48d3816d1bc2072c91f8de8834f413c0e0814303d6077c9a481e7034e4eea0f3c1c1028625940efc1eb0382050c32d81df0ec62444308892d108644f20efcaed17824b040608b68838303045b481eb0b12070441f900d1af246145e041c1876a0c949dd8ba5007e2e620d3c143034e11bc85681c101860d640e1c325066e30ca0e0c33b03770cdc54841a7834e06aa0d6c43107c203445b482131ae21124079815b08520b9c19f94d483570cdc5ea41a7834e06ac0d68519107e4034aa78bc126260cc464741ad95da4c4c1988b1e83570bbc6cb8431139a253c1e5833b2072406c0f08aba834f10c40d382ef1b2e27341f5833b1521069e1988649034e2c7c0758427064a2cb418290471671069e0d387fd2a9e0cdc62c41a788a64bac19884310fe2269c06483ef139a323c66a8427060a0c9465c4143834e06ac66f8431035a30240a18b410376339c4e683eb188d06ee1848659034e18449b841ad8182069a0d5c3090956069e3e28cdf0612069c3628bae834f1f1466f8ac5061235a49a18c7e82bf117c32e82150f4651b44ec4143ab6e0c22099cd7905e104a623593928123024429a90e4822b0ebc06bc11501ae0cd208ac1152976067c27e931306a104561aa83390475035e00184fd06a1031e16b80c705d1003e00780e301ae03fe19c81ce81c70ce412340d7a976015e19c8250801f049400181ff057640a446389650f7a0bbc02b822e8007000c856800f0672001a001c1150006457423080d7001e42b407180ff0e4e1e440dd4115a15a073c001822702be42b4007800701ae050c17781150caa19243a790291182231c465900d10c61ef47ff880b035a059437986010efa04cc094822c826716042e1813309f5050e4b2814282bf035c1234143a15a000c06b800f01c50456152902881eb43ec0d840e3800e073c1238227044640a4460900d289606ba001d15d08c2035c00782291a5247b43318ee3234e12241778247044607a40c3875907a2000c0fc879108aa1fdc11d40d7a15a003c03bc05b000d00861a1845b01e9003e8c8800f0023118481e400f84860f2c0048011001e07ec10081f5014a01dc0109485090216e203bc0770cbe1a12010c00f014a1c0c12180111ba61e5a007c0110012090c220800f01d6008203bc223047606bc1e48227273a093a010c2e7029a050c17582bf2762048c03c85870a8e1c0c03b8615081d003e0088009048642b422080210286003c135889d001e0e6415b80d7039e088c1e48247044e10f4814845706d5035ea5282850d4100860088243290a4574239844101c6035c94b891705b209ac3468689227e008431b863b08520da42db40218f421d9c40d8115069a008208ac8f913fd00468ae84730486110408a815f0046110438882e326c600040a68011001a025442e94b320321fda0afc2bd1241045615e824302bd001e1088007022a10fc0ed82f3038104560ef81db000e045415c874f08c2197c3ce81c30eae40a499082fe822b039c0038115059e077c0d382b903560d746bc87fd0fe2404c9818711134e0324241820320fa0d520d3c0e7000e076c08a82cf03be20cc1ae94bb299e069a0d5c00703b61b3a003c1db022a0b3c0ef832f000e06ac073842f08a63c9c4e681bd034e0d741fa903f057106ae0ed90ff06ba077c197842f022a0b3c2298007207e06ac32b81ed0169076e3d281df03b60d7413281e7057109960ed900706b9079e1a794bb0e9e069c1fb81c307ce)))) (q (q (ReplayFast.packedGroup 6 0x7c400380a503b107c60fc812503e2080c0fc83fa8407049421541f9800602fa0f9c003057640a41b681fe83e311bc003805b07f507b60f683fb206207d40f683fb0796082c8d38227069e07440e780b50cae06ba0f6c3f9048e07b40f881cf000e000ca46822e83e307ec74341ed83da0db40e741ed8c920fe4123874f014a000c117822303ea0804aaa88c1105e469c113902f049e197c9ad8595263a0e02002c4eb000907ae276800483d313a40024089811200120f3c573000907862c0800483bf139c00241db89ca00120e6c4f10009071e30180048387180400241c189c200120dfc4df000906ee26e8004836b136400241b389aa00120d6c4d3000906ae26880048353133c00241a7895e00120ccc4f5000906162798004830713bc00241818df20012080c615020100861f9802082db16240f9416b8cae08da0b4c70100b1057e20e815e818711bc0614167870a00ba098c65f0261059632489d082bf25bc1914157886e17ca0a3c61d250a5172048c019030900e632c80390b2a405437480910b65050e2b5862f0acd04ce19b824680f70e641bd8471107e0924099807b052a4bac18c407b868201ea099c36725d60ba203dc83f02ae05fc03d828a80630b44156803106060b140fe86570be9048619b8412822b04540cb4103a3a60662080c59510864664012c1a9004903f611380fd1af60ba207ec21b00ee00fc190834a81f3040c88740f38b0e161400340e9857a110422e842881c7038c07e8bcc81c703e407d8c3480ff1bb403f8659213d037600287030ccd036e767800481a71bcc0024093812617c200fc01f0032048a038c0710a5e0012067c0050e0601c2060c4ad000902fe1998339045d02ee02d80e2816f244c17540af815e0fc41f683db167d02be25c829c8117022c0024015834e005416240858a5a02ec0024083ab4a380c035c52909320012034c05b000d01762e6862d0b95001e0039003088500d630680048037192421e87f12026274410f93030c7a28ea002c00500ba006c67882c30c221eb200dc01b00ba0014161861f00ba00143d682c28037006c3fe87ff0f7a01740028b49000a017404280cf087a1fc4324821f019208740ad901326061c44816874928d2129c30280d119960b0c32d8c4f07e21bd43c187570eb2050c23381cd0f4215341908cae803701740028b490586006c0c381950322050c60684672ba9006e02e8005169233bc2dd82c3010a033c00d812529723034a5d8d69199632140b684a9030603c412f80ae8037001402e8acd0c0a33bc32982c30cb6285c04280cf03823034a5d94ff1a1a352400d8ccb195e10342268101007e32148288715118223249589067115200d40ae85150d4a214c24b80690eae1e743d0854d189e1c0c25386f51e5d01a643b86530b9a17242b084b10ab6157c2c8873b0e0e0602028d4150a850016002808308be01443d195b880a301a405b805116722aec3818c3d00d602fa034c085019e01a447f80050106197409085f900a2058c3a79029118e1ef43c48b12816f0304041c0d300d2021406780d10106001405b84ab157502de00287a30106001406d85f90c22335466980d3016e064404194b90ffe1fb44ca8c3c81b7020c04280cf00d2049447f815b00a2034c05b800519a603ec9a580db0b2a0eb480a40db99aa06443028eb70de23bb2069c051000a020c59c8085019e4d2c3ab81eb2052231c3de82ff1625020e04186cf0f460012041c00501061e8c0a180b700a24c9c49482ee81071e8c0419336816f00140288b0100d2021406780d1036a2ffa034c0050f46001499380dd00d21fe446680b717fe10fc002934b21ee1b8c2308085019e41445f281c71b3a09c2034c0050cb61a043fc88cd010a033c81680e90e9a1d2c981800526961d5c87b80d30fde21dc806805101b6195c87e81430eba03cc034813d05de129c3028191297215942e688fb092a12c4389885081e7034c3f7900d0cae43f40a190fb016e1b3c64e40db816e1fbc8068cd301b633ea074d3270009037605b87ef000a43dc38e934b0eae1e8c69780f72afa061c32e812109564e7c2fc85e10ade0bbc3198cd3087e1b3c0af40d3816e1fe4466800500a202140678b39087e034c32e8121018241448169303163e1d2438881e92b8a057a069c0050f46014458080510fde40340698a55016e2ce400280db16a606cc0a1944b16a1036e6bc86cf0285034e002805101062d4487d8b2c816f1fe446680852052033a002c05104fe02dc0b480c105e200140a180d30ffa080c87e40d3810a033c3f89013134e414498180c9028e1c4483e840a800b02dc04280cf02d20304178800502ca014413f94bb02ce10fc1f983431a461ff487d816a816f014413f8085019e0494a5d82d280a3079c24280510f46021406980c10666076a028c0b702860214067843d0f460bc406984570e2a414495888c1118e4034416813305f601441fc93a502ca0f540df405182860214067820f02ce014420383410599034e0018146816f1e8c04280cf0006051c6b4816900860c6c0b24085816e1b1404280b7272a05a48568333028d021605b939502d206fc13f80850162016c169900303e2386c12b8146816f017405b805d159a0ccc8018c84817f02c40428e28816f4c4c9e18c8480bb01740e1407b866220fc420900d01a5) (q (ReplayFast.packedGroup 6 0x172017c0cd0102001c01780770632000c14583dd0882020400382e908c203d40cf82bd007e07941a0874f01e208ac4c4408180b6020407f800300ee0e8a089c441123103fe19981fe81030c9c0cf407781ea067c021800700ee020400740f58642073a078c71101d60bb2066c08103fd032e00480ff000d0146199826e809f001c02d80c6801700bc005817905c2064c0c582f5009e19240e8839d018e0f7402888a1006a079c078826f0e2a419c95887af01960584066874d0e961c7c39087d881e300bc07e4051805e1bd4113400b831e00bc027805102c60c5c0b081d703aa056c1b9818d031219241cc81d1073a16ec32f80f1063a00fc13b871520a2000495888c1118e484486980cd0f7a034c0d8853100161e1432b88390e96164a078c18f0642088a028c18f005e013c02894bb062d0146833871504ee1c4407588ff0fde403494880f50639013e18c818f05d101060bf81b9297605da01ec007007a198c236941d1dc6047402080f1009a482409891a7054202f40b482150b2a014490883712046054201ecfa9000e469c331846d283a00f410a90d30a6e45142e3804f2792163473a91f5015242544de82e51b75013e331821501c6434c29a8069104a12849f68229042a514c908861302a6013c074945b1cf222840b7410f9e6a3cac0d68f42812b00bc0034027804e0254199832d149102562558048804f01242558049021e1e8cabe802714960ce458440498092049c128404985920aa40bf815f000e01a402481130271012614a8759000e110415a874f06820f440248367042a1c0414593a128f2080c2fc81c302b6537c04a415f88c211040bf82a9272a00bc145836702be0a541ce8167056a40a4916902e82cf00bc1b3845701d600fc19a84330e4629643fe88012026208c981871105da0adc17e825082bf11040af90070569057e0218335005e0d9c9ca828b0e9e40a446088c7201a1ef452c84770796092c1284139a0060a2a089c21b001d043e08782a9027205fa087c10f09560bba087c4ab0226295c0af821506662c840b3810f2475059e3d181fb23ed057e08984ab14ae1b1457787a3004e35a4590411382261e8c09cc13902ce057c10882150cc6066c0748155047e1ac40e542118272059c101c007064e0cd20afc0070af6061c1b3815f066a2964391816b0ffa18ac809907900d20ad20afc0070de207240af819b0592262c4a3800e8337001c199835e82cf00bc2c381c90086066c19a831b2b360d7a089c139030e044c0e4845b02ce0d9c01e800701e6425c021828b03360cd42198a591d6a1ff439b957882cf1dd409c411382ce044c32e839282271c040894139838603040c38203042204e43d186248273059c0f381388423080c060924d03920844021819b0f4610cc3128eb28423080c060924d03ce1bc43d183670b1a3ac4003413982721e8c2c642038182493479f4113807a044a0fdc65b042a11b4a399103235e1b8ca4a8643238e167c9048554821f0af4220934b012a0e9c24540278cb61a042c282890cb619fc08785dd004e1a0479f8d9d03f60bbc0e480c104063b620fdc5d31d8214ec0fd40278cb61a0433f80270a92109c4e240278cb6009c87f923d03f702c40fd420f8a76169a101cb4303422c0a100d4bf28e902de05b85568037006c3fe41b783d238820d9c1b305d6244c0db41fb8e0605420fcc1c305dd07d601c938a83e307e402c403380660bba0decf4303d63caa0a8c1511c4238a40d68e22836f049419d8116832f03040a140d781ae065a0d9c33906660cec61241ab81a6030479c415182a23cbc0d98f3882a307040f58f28823b02f48aa8825023904fe927918b0295038e02c800681ab00fc003409fa5e6153c04ecd5f0aa10266315862725c5021e2958140807300e404c820123ed00e604c81f5040207ec09f803924ae027404f927c807304fc0db8087013207d410081fb01a636447a6803903862f6419b8c108147086410b80a2810f04fc38180990402021c33e865b0131021e04c80d50cb604fc100809901c606ac33f81f5249e0bbc07c81ed0a7615240238ebb161a151c04384a7037a2c440a841bd894e1e44177863f03e20fd40a892f306de0d8c04a87052a0e06045b981bd185d0546175815083e352141fd81510e1e12da0d5c1ab036f04fc38141ab81c604fc100924f0281038e04c865904024ee407180d502e7242428b41519cf21e5c612833b150d038e06a813f04021c0c0a084c7217201cc89e85bb04520f2c83491e7036e04c4071414182823ce47a681ab1e5d038e382879701c62a220a0c141037607a479441419e6e06b4796413f8132080432d90ae81ab026410093728073196401c935a810f026404381fb1fee105c1108201028203549428150822f25fc19c83271861027e0fd820103ea026404e865d047a11a4a179256813b197411e841d24ae027c09f87cb250a056204cc09907ea0fdc0ec80a5040207d408b809d03f6259417781730ec21d7484f81f10a36520c2dc41f18dea07b61e98ed482e703e4931909f15660e6a08bc007048e082c8d38227022e05ca0ecc09907ee076204cc1f1000e080c1fc8003014a07b410780990e06084204cc1fb04020264141944308ba28941a38404842349a43cb420f83da080c00183f924d207c40038ab32782029483787968407) (ReplayFast.packedGroup 6 0x79c05a81430172069c0ee401188de0482001c0030022002498980068023069400480370007005c001801f00260ad4004800707960f44008829506be010c18d80d6802f007c0018013002e035c1908250802f000c00f80490cbe1184004802f00260ad481488c70f7a20b43a78649087a001c02182950682165400b80d302a61dfc2fc875720ad007e01e800306ce00bc00a82c506fa1e9422982672099004e0018009000e0944009803f024d004e12883210669000e0099191005e00f41cc80130012001c001801f00861174012826f0c9209dc15d843d03e61d3c22b834107a223049be8837201a20bc0ad82b7205e0c0485f8615009e061c119944c804b0464009801f0012001c0218025065a088a012c01306820f4401786490e9e1c540ab9051118220bca3c815b000600f41d0902f00b2197c30a8595009e20a4012401f8026035c0018408802706940098031003e00f41bd802f00ae40fc0bb4057805e00f41bd83830592015c0b482d680af00f41cc802f0012041c046401f80620e0c0ce87a5007a0e6401782d106060ab400f864908ae1d3c8148341271e2304463883702b620bc41687bd056e40bc9cb82f904aa197c30a82eb05ce10543ce879f0eae1d7c3ad91c70efe04f413d84a301a5007e00480eb000d00560048007003e1b843818015264646c400c8110802b002400a800700860e1c08a8409003e1b8400a8009000e010c955844108fa00541c38009000e007c9ca80570dc21bf40218287012255dc974805b0d72438448885b91366052a02dc01f0dc20e4495580150622007c3708057002a4aac38190e10722016c204805f070e10fc99a932280bf002400383ff0086045202dc00908f203847dd80f30e6e3eda00ac05700b6017c00a935880bf016c00f86e10dfa094c0d2405b875e016c00f86e125560e446b581a480b7100c02bc009000e01dc381807b0086015c1fa81a5131e05ba02bc0770e0601ec0048007008605d4004800700ee007c381807b00861e94955805700be016c7c082a31ca101ee02b8077003e1b841d783f724060caa03bc009000e007c4b094970e0600b62c3814a803f01dc016803d0012001c00f88f3008a1aec222807b0006401c230903d238a1c0c3dc86fd281a0d8c96789410136477c31b81c9125610a203dc02d003e23cc03b80318012001c01f83ae803f01dc8018031002600b4004800700ee00c438180a10882026c0498043200e045401e801f0e0a1b6c23e403180ee00c40018441005a00f4004800708c240f4381920107fe1444050809b012601ec32f859d287e17bc2f690b123d64cf203dc03d03923b72018c077200600b402b802f007a0024003837f087a0ebc235803f006201ec0994077834a00b438185230a361484a2884610bb6503435b905280b3093c196830080af002406f8006805b02540168009006f4e54003402d812a015c01680a5000600bc01e8009000e10f432482270e060944a5d8247200e088c02c88c1119640347ff8167134e03dc01b40598012001c3c6871100b201da052c40904750256016805708f500b602b80950012001c05282cb045e1c5405d87a50086088c05f86dd005a3d8c3ac824e817f1c0c37e86b900121c5400393951432472401740a580ae002404a80070db6029405d870310b21e443d28f630086088c3ac9453049d02ee04a8f64814b002400380770d76016437f40958d6a02548fc82ca812b112c404814480ef002400387152ae608ba02dc7a5048e017ca508fbc80b3161c0a680eb1c05015e381800900ae38741468e1b0d761ee4715873301e6389202bc70300120a8c14b8ef10d761ee4788873301e63c32028c03d02060d2a027c009000e081c0528204809b011c026403d80120252007c0c105dd002600481f100ad002602c8125018a01dc01e805b0176003c1998327005e074402780d7042a00240b580fb01d2152c11a8155234d003e02880c500b60ccc007405183a20494114803d05de064402d81c902d60ffc766403d807a02fc0e88125009e400c028403d824a00f207dc2770c924e3a05fc0bf0cbe049402d822903a200bc03b804101f615ec0c288a10b1906166c58ebf1d26434c048908482ff07bc100416b87d20f7418b40c58d8a02fe80180be817b031405e87e4809b01340a6416788ae3602065c03529ed02d60c7816a811b195c05a4009811a002438080cb27da47b40138007297602ea046c013011a059a0bcc0c11fad05d60ba801282df004c1fd40a5814a07620b4c37b207d059e0b48006822f0cdc08b407780ee00ba0b1c0350775057e2f1934482a71d3c4a14139807619ec0a0413781a63d32098c3890805048e098812303be076c72741319f5639340f58fb4824739240c28fac823b077c797410fa49a081207fcd8f1b0e001406140f59dc238641488ee681e31c0c01d40efa49a0372071d23d268a1e8206cc1bd1c49033671381bb1c45030e71481b71c4d00ae01581228077043c01d8f2f03523ce201dc1db036a3ca2009c0e3002601a401d824d018600fc090403b877e004e01d80d9055a1d3c034802f049a40a417c8013118e1ef4066825b057a03bc1058789026e070a06cc3af007e096c066c32d0415020606981c30f0501a61be80690f4a226a034c3af00d200fc0d2407782c602ea017c02f01b207f202ec0c1038e))) (q (ReplayFast.packedGroup 6 0x43c7ab8f6103763cfa046c08302fa012402640838e0605f402495a90106493c2d9863701f600c2041c04902fa56a4077820480eb012403d406d806e03ca035c01701710146005810a80271c0c009401d9f1a00740cc80f4809f073409081830b823862026c0bd041a011c929403f8222001201dc0e10065009e22f81c8803b385c70a81e91c31004e0058071006e03fc04395a90026165402b86430a7e007403c8091108642040058071006e021c85c803d011a400c112841508321e441898314803b002c04d825d010d004e04d87510b2a002c0b8817d0b62131402b803d006e02a43818087002203fc32140118a6a14dc04784c100510006009800b0002009c0248011016205440698e290076009400e403b823a0362013c01101a6009c0088703004a00ec0f08f42807700ec013800100221c0c01280491e86079c549808b14ad00ee00080110e0601240588e290022034a013c0cb0022013c4e2870301a63642000c051007a0044013814900020714092803d01e1000601e80270292012407580cb08361904000809f0e22153caa985a9016600fc0984027824a00f4024800b0076106c10b864100020914388814d0a9e554c06b80eb010616a405980750262074c013403b807a004409280490e0601ac036804d007501ae028803d027607140354125807a0044005813e81db00f40a5814900e62522059c05101660492036c03d00d902ce2548051007a167c02480111a6e02cc8eb8105063e053407680ac80a300f40284125824a004402484a9007a167c8eb806c824b0124008842508360004aa8803d0e06100c46c87350e6e3ed2033c0d3024e42e4094812d1f420a5c092800b024a17747b190b91f425644777806710321f346c981151fc6462c2d58eb91d8e04bc6a34125a1723e846c980bd1fd207347f1853b024a3d8c099924d05de170477741339b2616ec02b86430bca3bbc1cb8067102e1fa48f0876b1d8e16bc7f8412d8252364c05595648253034c3818fcc824f034c72d91d11cd5049629d815e822b14ec08a405180a2032a090c183039a39b208cc40310b6100202ac05503763d6a08ac04f226d030e6c781bb1b110016061800503d6066479641139c523d340df8f38800b00140614111898e050205dc0c3000a06640f580ba800b3d340028f2e819b03340cc81c11e6d042e02b80a8818b015c40d85e7020902ae03b808d0b2a14ec062405580aa1cc43968fda8043042c02b8043004201dc2ca8909285616cc0bf80aa8217015c021802102e601da083c04700e6141405540cf8a4e033a082c21906c9040e01f80b5802e02d207ec1c3018206047eb40bd802e0082001c0bd000503ee09c800281ef47dc001407f80fe000a079c147000503a6096800281c34ee400140b38166000a00ec01d0005037e0b6800281af0f3400140d59f0a000a068d3570005032e90380028193157400140c7897a000a062c771000502fe311800281770d6c00140b9a15e000a05ad329000502969a58002814324b4001409b9296000a04cd01500050256abe800281274e7c001408da64e000a03dd165000501de8c2800280d345fc001405fa2da000a02dd159000501663f2800280af196400140518cee000a027c6750005012630f80028087186400140418c2e000a01fc7a3000500f62c48002806f161400140318cfe000a017c67d0005009633d8002804719e40014021a6e2000a00fc2070072081200bc65b00050056094800280271c0c008c61d0005002e3088002801301cc7c14007890e000e009800b0006074401e8009000e004401780690086035c00a80c7002e0abca7f87fd10021efc2a9856f01e605dc21d8723032d005ea5d8002802b005c0ad801100060744034802f002a419a00bc01100260024003800303a201a4021800b01ae00bc01e8017018e010487d81050ffa20043f887bf1a86026490881e6802f00440098009000e000c0e880690086002c06b802f007a0b5c0bb80150f4e4c0a008c009000e4c4c00840138016000c0e8816b00260ff49ac40158016000c0e8803d0012031c0178011000e1c4407580231142109c06b804112b21c8c0f381f68027118400181d10022044c005c013075e401c01e80130016061c0048007272a00bc008800303a2072407e865f002a0c8418e80510ffe22843f6808b019500560048007002203ac213823b035e041487d86571002228486987bf03ce08c2005c011002e0b0420f80130012001c00580212b5a0fcc95f82810eba04d442b82612ae5002e0048007272a000c0058015073e03cc39c8ed0802b005476a40178012001c00880eb084e111417384611b7a40f2009c01100120352008c0130012001c0d28043002e00bc00893031182403400f832d035e06940098009000e010c00b802f00224c0c460900d003e0cb400180250cae43f41114025807a042a00fc003007a09bc85f90fd04ed005e0048007272a0692008c0110012001c00b939507b1005e38a8003007a09bc85f802f00260024003801104b6010c13b90fd0ffa404c81687490016115c8e0815b0e221fc44d380c928d2127c3ff87ed0196022c1174013853e0d4413183610022096c01e826f0012000c00390fb020a1c8c3fe8801272a1fc480987bf005e03444d39303205a23fc15d80c90e221d240ad815d02c25714a348277093e) (q (ReplayFast.packedGroup 6 0x44265400581ba439c00240038022001c0318002800f003c381800b000e00041cd400780220004007800b001a039c00b800d005e002492780070a764394095806f01f1002600b802f002a05040048012802b005c01780e3000a1084009c5a525ad003600b8011014204044218051227a004c3d084210155002e00b800b0ebe003c381800100621244253803e8017005c007870300024d14018802f0f220004003854700aa3d3a001c011001600540018acf001a079c008896514a600d438180d321fe3d340128f42801b03a4001c001002200545478003159e023434a86f501ce003401b84c8801b070c261817880170054008800b01ce2b0c3ac800d14a60f740ca8acf002e01a402e887f0101002e074800b001a0044529803501a60aca006c0170022006453e846d001a3ea480b803701ce462c38181ab159d00660088ac3003200dc00d8017006e034c010804900861c0c00f8d91041e001200dc011159e039c01980c114d2012422b81a11aee1ff40b2858f03861dea00cc0111586115c024803b14d201dc07381a1003635da007c01700d10036024805a8013003400481bb03823452006cdf91a2e06fc6f240099bc60664688400780020502001c0070e0606040018089001200340008085010e14ec05e8d171cd225640fc40038012000c0068001010a021c29d80bd0302006452b800f003a25646f281bf1bf1007605e80fd05dd003e68b8e6312b2003a00cc001017a0604004800d010a021c29d808b1a0e39a44ac81c705dd005600080f6800f00340048006801b000c006800100f5003601e80370161000e00480490166003400a803700b6006429280cf0d76028c0019289003a1ee4186401d8166040c08b4019893e0056006801500da521200ac009001a02cc0248703010e011401c802324a5000e0019010801b01d400680370e0500360248009001a00540428549010d005600680b30092008c03581f4801b020c004800d004600e4024804d028100360248085010e151c02480870166040c17581b30d65002600c8009001a00dc0138015001a00dc00c8009003a009e28780b900fe1e5a00ec0b900fe02a200cc00d0dbe1bf42868503006e1ad42ed80b8802b010484d80a880130024006850100d500260068019001200dc00e8689097612fc4d880270e22357c08480590c7a14dc00a8071007201140538395146252bc064834502b2377c1d581c8802b1a2425d84bf004e26c43748037002a012477d8d5f00b214dc31e871102120294201840104be377c1d5925b0051009e4d8803700be176c2a78d75009600bc04b853704d609a4024802906c60e3c0ac83ab004e100200ec00d006e005400c8009011e1b0402f85db0a9e0b7c320802f0092143c020909f242e007484d802b01ca412c0f1402b8d82017c01b82df29f60dd4016802a803b003401b8019002a0074047402b9fee3dfa00ec0370d820054394814e803300dc36f85030d76023c00ac535013a19ca004c00d006e0074004801901d60054497850501bd006606a809e802b0024059801d001a00dc07580b710ae1bb46e580d50029002600e8019001a00dc01580730a0a53cc010805b2136002408b830d0006046a015c01d001a00dc0388d2d1b950076006850f0082426c6e54019801a00dc0494015806e027c0398505018e53ca006c00d00ca03da006c01100321c0c00690b923ce005400e80490bba56441e280af0246009414d401d801a1c0c00c91e7000900560159345247a000400a801c805700648f38703001a00ac0248004805700648f38703001a00acac8800480570064201836f06c610048f38703001a00ac07f8061003900ae2018363080242e42ee81a280331c0c00690b90032013c02485dd2b22019c0158053051e100408c804708ca047c14983bb0302022c3c98e3680571744ac8804900ae42e445e840108064fb408280ed071601e40154067809e01962ee80a4809f00343818019017a013c029c0210161013e0068703003201c402b80bb0061011e4b284630231007605e8116803342e49279345249a000405e82ef003a3e3404d85c103d2066472e400da3a20034008c0010179003602390b9001a1c442a385410d7e0424008805304d2215c00089590dd23904056924d05de013c05a4011a172011c054400d801a053c00880472172372c2a4801900a609a496c82731226000408685b5013218dc8c5924d05de141c1208f4f038e08141dd40198a9214ec023849300ce42e468482eb11d20b5400c89591385006610483211531004685c80470d121b1c860838b1a12019403e830d029e045408b8e35020602540b1400d894e44f40068019247a015c85c804700220a6486940b59f3a0a5c46d40ad9c82060c15888da808f01cc02340a989ee1e4c39c8410808f041c2828047016602b2011c1ef0045010e021817b00ae02a204dcf8d01ea17047368fa305223e42011c0230107005c05f4023804600849274023816a0124059809b0046008417780c503da03ec061820f010503166d5809b80920384381809a8167012405e409ba49e036a046c68d28cd010e02180572b5212a405440838072081a036c17d00da020c024817d011a00e4026408d82fa0124102808d0e06020c254807b0046026c054c0c50201026e9268091819a044a046c703009205f4068808d0072) (ReplayFast.packedGroup 1 0x780010e0604dc03d81c30012002c00280910a9214ec4ac80070006341a005c02100220142004c01105dd000e97c8002800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36500 : (runProg 6 (evenMask 217) (s36500,get4 s36500 0) p36500).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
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
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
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
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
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
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h24 h56 h60 h62 h64 h80 h84 h102 h103 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u102 Z2360 102) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have good : Claims4 f s36500 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3464,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z611,Z4446,Z611,Z611⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5239 u103 103),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u60 Z2250 60),(R Z6670 u64 64),(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨Z139,Z3724,Z139,Z139⟩,⟨Z982,(R Z4776 u103 103),Z982,Z982⟩,⟨(R (R Z1658 u80 80) u88 88),Z5448,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R (R Z2485 u80 80) u110 110),Z6965,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩⟩,⟨⟨Z315,(R Z4017 u103 103),Z315,Z315⟩,⟨Z1187,Z4927,Z1187,Z1187⟩,⟨Z1846,(R Z5823 u103 103),Z1846,Z1846⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R Z7407 u16 16) u80 80),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u106 Z504 106),Z4215,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1354,(R Z5083 u84 84),Z1354,Z1354⟩,⟨(R u56 Z2049 56),(R (R Z6298 u16 16) u80 80),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7521 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3524,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z719 u80 80) u110 110),(R Z4522 u103 103),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u93 Z1491 93),(R Z5314 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u106 Z2283 106),(R (R Z6783 u16 16) u80 80),(R u106 Z2283 106),(R u106 Z2283 106)⟩⟩,⟨⟨Z180,Z3773,Z180,Z180⟩,⟨(R u24 Z1000 24),Z4803,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u102 Z1751 102),Z5515,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2518 113),Z7084,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z351 u103 103),Z4066,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u56 (R u24 Z1208 24) 56),(R Z4958 u103 103),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z1863,Z6034,Z1863,Z1863⟩,⟨(R u56 Z2793 56),(R (R Z7440 u16 16) u80 80),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z531,(R Z4263 u84 84),Z531,Z531⟩,⟨Z1385,Z5115,Z1385,Z1385⟩,⟨(R u106 Z2165 106),Z6358,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7618,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3615,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z776,(R Z4632 u103 103),Z776,Z776⟩,⟨(R u93 Z1528 93),(R Z5346 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2326 109),Z6811,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3873,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1077 93),Z4833,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1811,Z5572,Z1811,Z1811⟩,⟨(R u113 Z2555 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z392,Z4124,Z392,Z392⟩,⟨(R u29 Z1255 29),Z4992,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u102 Z1956 102),Z6102,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2928 113),(R (R Z7461 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z557,Z4318,Z557,Z557⟩,⟨Z1408,Z5151,Z1408,Z1408⟩,⟨Z2199,Z6434,Z2199,Z2199⟩,⟨Z3337,Z7734,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3653,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z927,Z4753,Z927,Z927⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5403 u84 84),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u109 Z2421 109),Z6849,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z284,(R Z3988 u84 84),Z284,Z284⟩,⟨Z1139,Z4904,Z1139,Z1139⟩,⟨Z1828,(R Z5655 u103 103),Z1828,Z1828⟩,⟨(R u113 Z2605 113),Z7314,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z470,(R Z4160 u103 103),Z470,Z470⟩,⟨Z1333,Z5059,Z1333,Z1333⟩,⟨Z1996,(R (R Z6173 u16 16) u80 80),Z1996,Z1996⟩,⟨(R u127 Z3043 127),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z580,Z4352,Z580,Z580⟩,⟨Z1425,Z5210,Z1425,Z1425⟩,⟨Z2225,Z6570,Z2225,Z2225⟩,⟨Z3412,Z7797,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3491,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z615,Z4470,Z615,Z615⟩,⟨(R u29 Z1471 29),Z5248,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2260,Z6725,Z2260,Z2260⟩⟩,⟨⟨Z160,Z3737,Z160,Z160⟩,⟨(R Z986 u84 84),(R Z4785 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5458,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2506 113),Z7054,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z323,Z4027,Z323,Z323⟩,⟨(R Z1195 u88 88),(R Z4937 u84 84),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1850,Z5974,Z1850,Z1850⟩,⟨(R u113 Z2708 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z513,(R Z4224 u103 103),Z513,Z513⟩,⟨Z1358,Z5091,Z1358,Z1358⟩,⟨(R u102 Z2071 102),(R (R Z6314 u16 16) u80 80),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z7532,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3563,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z724,Z4535,Z724,Z724⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5321 u84 84),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2298 45),(R (R Z6787 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z189,Z3829,Z189,Z189⟩,⟨Z1004,Z4813,Z1004,Z1004⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5524 u103 103),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u49 Z2526 49),Z7090,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u24 Z356 24),Z4074,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 Z1212 24),Z4967,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1867,Z6050,Z1867,Z1867⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7444 u16 16) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z542,(R Z4273 u84 84),Z542,Z542⟩,⟨Z1391,Z5121,Z1391,Z1391⟩,⟨(R u106 Z2176 106),Z6378,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3318,Z7688,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3632,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4735 u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1534 93),(R (R Z5355 u84 84) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6829,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z247,Z3877,Z247,Z247⟩,⟨Z1095,Z4843,Z1095,Z1095⟩,⟨Z1815,Z5593,Z1815,Z1815⟩,⟨Z2574,(R (R Z7293 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4131,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u93 Z1292 93),Z5002,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u102 Z1963 102),Z6118,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2946,(R (R Z7466 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z561,Z4326,Z561,Z561⟩,⟨Z1412,Z5178,Z1412,Z1412⟩,⟨Z2212,Z6494,Z2212,Z2212⟩,⟨Z3352,Z7744,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3680,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z932 u84 84),Z4757,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1593 93),Z5421,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2456 u64 64),Z6863,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u102 Z288 102),Z3992,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1143 u88 88),Z4909,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1832,Z5667,Z1832,Z1832⟩,⟨(R u113 Z2615 113),Z7343,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z486,Z4172,Z486,Z486⟩,⟨Z1341,Z5063,Z1341,Z1341⟩,⟨Z2001,Z6202,Z2001,Z2001⟩,⟨(R u60 Z3054 60),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z589,Z4378,Z589,Z589⟩,⟨(R u60 Z1429 60),Z5216,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2232,Z6586,Z2232,Z2232⟩,⟨Z3427,Z7818,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3498,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4493,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1478 29),Z5262,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u106 Z2269 106),Z6742,(R u106 Z2269 106),(R u106 Z2269 106)⟩⟩,⟨⟨Z164,Z3756,Z164,Z164⟩,⟨Z992,(R Z4789 u84 84),Z992,Z992⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5468,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2510 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z332,Z4051,Z332,Z332⟩,⟨(R Z1199 u88 88),(R Z4941 u84 84),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1854,Z5994,Z1854,Z1854⟩,⟨Z2734,(R (R Z7419 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z519,Z4235,Z519,Z519⟩,⟨Z1369,Z5097,Z1369,Z1369⟩,⟨(R u45 Z2095 45),(R (R Z6326 u16 16) u80 80),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u127 Z3242 127),Z7555,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3574,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z748 u16 16),Z4567,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5329 u84 84),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2305 45),Z6793,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨(R Z193 u84 84),Z3859,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u24 Z1008 24),(R Z4818 u103 103),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1782,(R Z5534 u103 103),Z1782,Z1782⟩,⟨(R u49 Z2531 49),Z7137,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u24 Z363 24),Z4083,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z4973,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z1871,Z6070,Z1871,Z1871⟩,⟨(R u56 (R u24 Z2847 24) 56),(R (R Z7451 u16 16) u80 80),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨Z546,(R Z4292 u84 84),Z546,Z546⟩,⟨Z1395,(R Z5130 u103 103),Z1395,Z1395⟩,⟨(R (R u106 Z2183 106) u110 110),Z6394,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨Z3323,Z7699,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3639,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4739,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1555 29),(R (R Z5365 u84 84) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2386 45),(R Z6838 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z261,Z3923,Z261,Z261⟩,⟨(R u24 Z1107 24),Z4853,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1820,Z5603,Z1820,Z1820⟩,⟨(R u49 Z2587 49),(R (R Z7299 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4139,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1317,(R Z5013 u103 103),Z1317,Z1317⟩,⟨(R (R u102 Z1972 102) u110 110),Z6138,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u106 Z2982 106),(R (R Z7470 u16 16) u80 80),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z565,Z4331,Z565,Z565⟩,⟨(R u60 Z1417 60),(R Z5196 u84 84),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2217,Z6538,Z2217,Z2217⟩,⟨Z3366,Z7769,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3686,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z941,Z4763,Z941,Z941⟩,⟨(R (R Z1629 u16 16) u64 64),Z5431,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6886 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u102 Z292 102),Z3998,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1147 u88 88),Z4915,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1836,Z5711,Z1836,Z1836⟩,⟨(R u60 (R u56 Z2639 56) 60),(R (R Z7398 u16 16) u80 80),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨(R u106 Z495 106),Z4195,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1345,(R Z5073 u84 84),Z1345,Z1345⟩,⟨Z2035,Z6242,Z2035,Z2035⟩,⟨(R u60 Z3061 60),Z7490,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z594,Z4403,Z594,Z594⟩,⟨(R u60 Z1433 60),Z5224,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2238,Z6606,Z2238,Z2238⟩,⟨Z3452,Z7834,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3505,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4514,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1486 93),(R Z5286 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2275,Z6773,Z2275,Z2275⟩⟩,⟨⟨Z172,Z3761,Z172,Z172⟩,⟨(R u24 Z996 24),Z4799,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1735 u38 38),Z5509,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2514 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z347,(R Z4058 u84 84),Z347,Z347⟩,⟨(R u24 Z1204 24),Z4953,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1858,Z6014,Z1858,Z1858⟩,⟨(R u102 Z2779 102),(R (R Z7435 u16 16) u80 80),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z525,(R Z4258 u84 84),Z525,Z525⟩,⟨Z1381,Z5105,Z1381,Z1381⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z6341 u16 16) u80 80),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7582,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3591,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z771 u80 80),(R Z4625 u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1508 29),(R Z5335 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2319 109),Z6803,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u1 Z201 1),Z3863,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u29 Z1044 29),Z4827,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1789,Z5545,Z1789,Z1789⟩,⟨(R u113 Z2551 113),Z7158,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u24 Z372 24),Z4099,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u56 (R u24 Z1220 24) 56),Z4981,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨(R u109 Z1917 109),Z6086,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 (R u24 Z2859 24) 56),(R (R Z7455 u16 16) u80 80),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨Z551,Z4313,Z551,Z551⟩,⟨Z1402,(R Z5140 u103 103),Z1402,Z1402⟩,⟨(R (R u106 Z2188 106) u110 110),Z6418,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨Z3328,(R Z7722 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3645,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z906,Z4745,Z906,Z906⟩,⟨(R u29 Z1567 29),(R Z5376 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2409 109),Z6842,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u102 Z277 102),Z3980,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1127,Z4863,Z1127,Z1127⟩,⟨Z1824,(R Z5626 u103 103),Z1824,Z1824⟩,⟨(R u49 Z2591 49),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z455,Z4147,Z455,Z455⟩,⟨Z1327,(R Z5031 u103 103),Z1327,Z1327⟩,⟨Z1983,Z6154,Z1983,Z1983⟩,⟨(R u60 Z3009 60),(R (R Z7474 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z573,Z4346,Z573,Z573⟩,⟨Z1421,(R Z5202 u84 84),Z1421,Z1421⟩,⟨Z2221,Z6554,Z2221,Z2221⟩,⟨Z3378,(R Z7781 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3718,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z962,Z4771,Z962,Z962⟩,⟨(R Z1654 u88 88),Z5437,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2469,(R (R Z6941 u16 16) u80 80),Z2469,Z2469⟩⟩,⟨⟨Z308,Z4007,Z308,Z308⟩,⟨(R u24 Z1158 24),Z4923,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1840,Z5738,Z1840,Z1840⟩,⟨(R u60 Z2648 60),(R (R Z7403 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z499,Z4203,Z499,Z499⟩,⟨Z1349,(R Z5077 u84 84),Z1349,Z1349⟩,⟨Z2039,Z6270,Z2039,Z2039⟩,⟨(R u60 Z3068 60),Z7497,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z601,Z4427,Z601,Z601⟩,⟨Z1451,Z5230,Z1451,Z1451⟩,⟨Z2242,Z6630,Z2242,Z2242⟩,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3467,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z612 u80 80),Z4450,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1465 u84 84) u124 124),Z5241,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2251,Z6694,Z2251,Z2251⟩⟩,⟨⟨Z141,Z3726,Z141,Z141⟩,⟨(R Z983 u84 84),Z4778,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5449,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2490 49),Z7003,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z318,(R Z4019 u103 103),Z318,Z318⟩,⟨Z1190,(R Z4929 u103 103),Z1190,Z1190⟩,⟨Z1847,Z5954,Z1847,Z1847⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R Z7408 u16 16) u80 80),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u106 Z505 106),Z4216,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1355,Z5088,Z1355,Z1355⟩,⟨(R u56 Z2050 56),(R (R Z6306 u16 16) u80 80),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7522,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3540,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z720 u80 80) u110 110),(R Z4523 u103 103),(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u93 Z1493 93),(R Z5315 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2286,(R (R Z6784 u16 16) u80 80),Z2286,Z2286⟩⟩,⟨⟨Z182,Z3801,Z182,Z182⟩,⟨(R u24 Z1001 24),(R Z4805 u103 103),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u106 Z1752 106),Z5516,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2519 113),Z7086,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4069,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u24 Z1209 24),Z4960,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z1864,Z6038,Z1864,Z1864⟩,⟨(R u56 Z2797 56),(R (R Z7441 u16 16) u80 80),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z536,(R Z4265 u84 84),Z536,Z536⟩,⟨Z1388,Z5116,Z1388,Z1388⟩,⟨(R u106 Z2166 106),Z6362,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u127 Z3300 127),Z7621,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3618,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z830,Z4675,Z830,Z830⟩,⟨(R u93 Z1529 93),(R Z5347 u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R (R u109 Z2328 109) u110 110) u125 125),Z6812,(R (R (R u109 Z2328 109) u110 110) u125 125),(R (R (R u109 Z2328 109) u110 110) u125 125)⟩⟩,⟨⟨(R u65 Z232 65),Z3874,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1082 93),Z4838,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1812 u103 103),Z5587,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2556 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4126 u84 84),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1281 93),(R Z4994 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u102 Z1957 102),Z6106,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2934 113),(R (R Z7462 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z558,Z4319,Z558,Z558⟩,⟨Z1409,Z5152,Z1409,Z1409⟩,⟨Z2209,Z6438,Z2209,Z2209⟩,⟨Z3339,Z7735,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3654,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z929,Z4754,Z929,Z929⟩,⟨(R u93 Z1590 93),Z5418,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6850,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z285,Z3989,Z285,Z285⟩,⟨Z1140,Z4906,Z1140,Z1140⟩,⟨Z1829,Z5657,Z1829,Z1829⟩,⟨(R u113 Z2612 113),Z7317,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z471,Z4167,Z471,Z471⟩,⟨Z1335,Z5060,Z1335,Z1335⟩,⟨Z1998,(R (R Z6174 u16 16) u80 80),Z1998,Z1998⟩,⟨(R u127 Z3044 127),(R (R Z7481 u16 16) u80 80),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z581,Z4369,Z581,Z581⟩,⟨(R u60 Z1426 60),Z5211,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2229,Z6574,Z2229,Z2229⟩,⟨Z3413,Z7803,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3493,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z616 u80 80),Z4471,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1473 29),Z5253,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 Z2261 60),(R (R Z6733 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨Z161,Z3738,Z161,Z161⟩,⟨Z988,(R Z4786 u84 84),Z988,Z988⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5459,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2507 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z328,Z4028,Z328,Z328⟩,⟨(R Z1196 u88 88),(R Z4938 u84 84),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1851,Z5978,Z1851,Z1851⟩,⟨(R u113 Z2719 113),(R (R Z7413 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z515,Z4231,Z515,Z515⟩,⟨Z1359,Z5092,Z1359,Z1359⟩,⟨Z2074,(R (R Z6318 u16 16) u80 80),Z2074,Z2074⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7533,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3564,Z35,Z35⟩,⟨(R Z745 u16 16),(R Z4558 u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1500,(R Z5322 u84 84),Z1500,Z1500⟩,⟨(R u45 Z2299 45),(R (R Z6789 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R Z190 u84 84),Z3830,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1005,Z4814,Z1005,Z1005⟩,⟨Z1765,Z5526,Z1765,Z1765⟩,⟨(R u49 Z2528 49),Z7091,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z357,Z4075,Z357,Z357⟩,⟨(R u24 Z1213 24),Z4968,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z1868,Z6058,Z1868,Z1868⟩,⟨(R u56 Z2841 56),(R (R Z7445 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z543,(R Z4274 u84 84),Z543,Z543⟩,⟨Z1392,Z5122,Z1392,Z1392⟩,⟨(R u106 Z2177 106),Z6382,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3319,Z7689,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3633,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4736,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1552 u126 126),(R Z5357 u84 84),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨Z2382,Z6830,Z2382,Z2382⟩⟩,⟨⟨Z249,Z3878,Z249,Z249⟩,⟨(R u24 Z1096 24),Z4844,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R Z1817 u103 103),Z5598,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2575,(R (R Z7294 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4132,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u93 Z1293 93),(R Z5004 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u102 Z1966 102),Z6126,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u62 (R u60 Z2947 60) 62),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z562,Z4327,Z562,Z562⟩,⟨Z1413,(R Z5193 u84 84),Z1413,Z1413⟩,⟨Z2213,Z6498,Z2213,Z2213⟩,⟨Z3353,Z7748,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3682,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z933 u84 84),Z4758,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5423 u103 103),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R Z2457 u16 16),Z6869,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u102 Z289 102),Z3994,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1144 u88 88),Z4910,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1833,(R Z5682 u103 103),Z1833,Z1833⟩,⟨(R u113 Z2616 113),Z7370,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z488,(R Z4190 u84 84),Z488,Z488⟩,⟨Z1342,(R Z5065 u103 103),Z1342,Z1342⟩,⟨Z2002,Z6210,Z2002,Z2002⟩,⟨(R u60 Z3055 60),(R (R Z7486 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z590 u16 16),Z4382,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1430,Z5217,Z1430,Z1430⟩,⟨Z2235,Z6594,Z2235,Z2235⟩,⟨Z3433,(R Z7822 u64 64),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3500,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4494,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5263,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u106 Z2270 106),(R (R Z6764 u16 16) u80 80),(R u106 Z2270 106),(R u106 Z2270 106)⟩⟩,⟨⟨Z165,Z3758,Z165,Z165⟩,⟨Z993,(R (R Z4791 u84 84) u103 103),Z993,Z993⟩,⟨Z1712,(R Z5482 u103 103),Z1712,Z1712⟩,⟨(R u113 Z2511 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z334,Z4052,Z334,Z334⟩,⟨Z1200,(R Z4942 u84 84),Z1200,Z1200⟩,⟨Z1855,Z5998,Z1855,Z1855⟩,⟨(R u62 (R u56 Z2736 56) 62),(R (R Z7421 u16 16) u80 80),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z520,(R Z4253 u84 84),Z520,Z520⟩,⟨Z1374,Z5102,Z1374,Z1374⟩,⟨(R Z2107 u42 42),(R (R Z6330 u16 16) u80 80),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3243 127),(R Z7556 u64 64),(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z750,Z4568,Z750,Z750⟩,⟨(R u29 Z1505 29),(R Z5330 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2306 45),Z6795,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z194,Z3860,Z194,Z194⟩,⟨Z1009,Z4820,Z1009,Z1009⟩,⟨Z1783,Z5536,Z1783,Z1783⟩,⟨(R u49 Z2532 49),Z7138,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4089 u103 103),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u56 (R u24 Z1217 24) 56),Z4974,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨(R u45 Z1886 45),Z6074,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u56 (R u24 Z2850 24) 56),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨Z547,(R Z4294 u84 84),Z547,Z547⟩,⟨Z1396,Z5132,Z1396,Z1396⟩,⟨(R (R u106 Z2184 106) u110 110),Z6406,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨Z3324,(R Z7704 u64 64),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3641,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4740,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1556 29),(R Z5367 u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2393 45),Z6839,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R Z270 u38 38),Z3974,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u24 Z1108 24),Z4854,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1821,(R Z5609 u103 103),Z1821,Z1821⟩,⟨(R u49 Z2588 49),(R (R Z7300 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4143,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1321,Z5015,Z1321,Z1321⟩,⟨(R (R u102 Z1974 102) u110 110),Z6142,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u106 Z2992 106),(R (R Z7471 u16 16) u80 80),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z567,Z4332,Z567,Z567⟩,⟨Z1418,(R Z5197 u84 84),Z1418,Z1418⟩,⟨Z2218,Z6542,Z2218,Z2218⟩,⟨Z3372,Z7770,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3688,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z957,(R Z4768 u84 84),Z957,Z957⟩,⟨Z1639,Z5432,Z1639,Z1639⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6932 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R u102 Z293 102),Z4002,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1148,Z4916,Z1148,Z1148⟩,⟨Z1837,Z5712,Z1837,Z1837⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R Z7400 u16 16) u80 80),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z496,Z4196,Z496,Z496⟩,⟨Z1346,(R Z5074 u84 84),Z1346,Z1346⟩,⟨(R u56 Z2036 56),Z6254,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u60 Z3062 60),Z7494,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z595,Z4422,Z595,Z595⟩,⟨Z1440,Z5225,Z1440,Z1440⟩,⟨Z2239,Z6614,Z2239,Z2239⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3506,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z671,Z4515,Z671,Z671⟩,⟨(R u93 Z1487 93),(R Z5287 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2277,(R (R Z6779 u16 16) u80 80),Z2277,Z2277⟩⟩,⟨⟨Z174,Z3762,Z174,Z174⟩,⟨Z997,Z4800,Z997,Z997⟩,⟨(R Z1736 u42 42),Z5510,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2515 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z348 u103 103),Z4062,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z4954,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z1860,Z6018,Z1860,Z1860⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7436 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z528,(R Z4260 u84 84),Z528,Z528⟩,⟨Z1382,(R Z5107 u103 103),Z1382,Z1382⟩,⟨(R u109 Z2121 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7587 u64 64),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3594,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z772 u80 80),(R Z4627 u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5341 u84 84),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2321 109),(R Z6805 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z218,Z3864,Z218,Z218⟩,⟨Z1065,Z4828,Z1065,Z1065⟩,⟨Z1799,Z5546,Z1799,Z1799⟩,⟨(R u113 Z2552 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z380,Z4103,Z380,Z380⟩,⟨(R u56 (R u24 Z1221 24) 56),(R Z4983 u103 103),(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨(R u102 Z1951 102),Z6090,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7458 u16 16) u80 80),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z554,Z4314,Z554,Z554⟩,⟨Z1404,Z5142,Z1404,Z1404⟩,⟨Z2189,Z6422,Z2189,Z2189⟩,⟨Z3331,(R Z7726 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3649,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z907,Z4746,Z907,Z907⟩,⟨(R u93 Z1580 93),(R Z5377 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6843,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z281,Z3983,Z281,Z281⟩,⟨Z1128,(R Z4877 u103 103),Z1128,Z1128⟩,⟨Z1825,(R Z5627 u103 103),Z1825,Z1825⟩,⟨(R u113 Z2602 113),Z7307,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z459,Z4151,Z459,Z459⟩,⟨Z1328,Z5042,Z1328,Z1328⟩,⟨Z1984,Z6158,Z1984,Z1984⟩,⟨(R u127 Z3037 127),(R (R Z7475 u16 16) u80 80),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z574,Z4348,Z574,Z574⟩,⟨(R u60 Z1422 60),(R Z5203 u84 84),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2222,Z6558,Z2222,Z2222⟩,⟨Z3382,Z7782,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3719,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z979,Z4772,Z979,Z979⟩,⟨(R Z1655 u80 80),Z5438,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2478,(R (R Z6944 u16 16) u80 80),Z2478,Z2478⟩⟩,⟨⟨Z309,Z4009,Z309,Z309⟩,⟨Z1167,Z4924,Z1167,Z1167⟩,⟨Z1843,(R Z5762 u103 103),Z1843,Z1843⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7404 u16 16) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u106 Z500 106),Z4206,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1351,(R Z5078 u84 84),Z1351,Z1351⟩,⟨(R u56 Z2040 56),Z6278,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u60 Z3072 60),Z7498,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z605,Z4430,Z605,Z605⟩,⟨(R (R Z1461 u84 84) u124 124),Z5235,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2247,Z6638,Z2247,Z2247⟩,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3488,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z613 u80 80),Z4451,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1468 29),Z5242,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 Z2252 60),(R (R Z6716 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨Z158,Z3733,Z158,Z158⟩,⟨(R Z984 u84 84),Z4779,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5454,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2497 49),(R (R Z7038 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z320,(R Z4020 u103 103),Z320,Z320⟩,⟨Z1192,Z4931,Z1192,Z1192⟩,⟨Z1848,Z5958,Z1848,Z1848⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R Z7409 u16 16) u80 80),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z506,(R Z4222 u103 103),Z506,Z506⟩,⟨Z1356,Z5089,Z1356,Z1356⟩,⟨(R u102 Z2067 102),(R (R Z6309 u16 16) u80 80),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7524,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3546,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z721 u80 80) u110 110),Z4531,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u93 Z1494 93),(R Z5316 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2293 u124 124),(R (R Z6785 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z185,Z3823,Z185,Z185⟩,⟨(R u24 Z1002 24),Z4807,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u106 Z1753 106),Z5521,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2521 113),Z7088,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z353,Z4070,Z353,Z353⟩,⟨(R u56 (R u24 Z1210 24) 56),Z4961,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z1865,(R (R Z6042 u16 16) u80 80),Z1865,Z1865⟩,⟨(R u127 Z2828 127),(R (R Z7442 u16 16) u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z539,(R Z4270 u84 84),Z539,Z539⟩,⟨Z1389,Z5117,Z1389,Z1389⟩,⟨(R u106 Z2170 106),Z6366,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R Z7622 u64 64),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3619,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4733,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1531 93),(R Z5352 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6815,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R u65 Z233 65),Z3875,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1083 93),Z4839,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1813 u103 103),Z5588,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2557 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4127 u84 84),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u93 Z1286 93),Z4996,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u102 Z1960 102),(R (R Z6110 u16 16) u80 80),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2939 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z559,Z4322,Z559,Z559⟩,⟨Z1410,(R Z5166 u103 103),Z1410,Z1410⟩,⟨Z2210,Z6442,Z2210,Z2210⟩,⟨Z3341,Z7741,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3656,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z930 u84 84),Z4755,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1591 93),Z5419,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2435,Z6856,Z2435,Z2435⟩⟩,⟨⟨(R u102 Z286 102),Z3990,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1141,Z4907,Z1141,Z1141⟩,⟨Z1830,Z5658,Z1830,Z1830⟩,⟨(R u113 Z2613 113),Z7318,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z476,Z4168,Z476,Z476⟩,⟨Z1336,Z5061,Z1336,Z1336⟩,⟨Z1999,Z6178,Z1999,Z1999⟩,⟨Z3045,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3045,Z3045⟩⟩,⟨⟨Z585,Z4370,Z585,Z585⟩,⟨Z1427,Z5212,Z1427,Z1427⟩,⟨Z2230,Z6578,Z2230,Z2230⟩,⟨Z3417,Z7804,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3495,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z617 u80 80),(R Z4481 u103 103),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1474 29),Z5258,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u60 Z2262 60),Z6734,(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨Z162,Z3739,Z162,Z162⟩,⟨(R u24 Z990 24),(R Z4787 u84 84),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5465 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2508 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z329,Z4031,Z329,Z329⟩,⟨(R Z1197 u88 88),(R Z4939 u84 84),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1852,Z5986,Z1852,Z1852⟩,⟨(R u113 Z2720 113),(R (R Z7415 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z517,Z4233,Z517,Z517⟩,⟨Z1360,(R Z5094 u103 103),Z1360,Z1360⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z6321 u16 16) u80 80),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7546,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3566,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z746 u16 16),(R Z4559 u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1501 29),(R Z5327 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2302 45),(R (R Z6791 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R Z191 u84 84),Z3854,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u24 Z1006 24),Z4815,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1770,Z5527,Z1770,Z1770⟩,⟨(R u49 Z2529 49),Z7092,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u24 Z359 24),Z4078,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u56 (R u24 Z1214 24) 56),Z4969,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z1869,Z6062,Z1869,Z1869⟩,⟨(R u56 (R u24 Z2844 24) 56),(R (R Z7446 u16 16) u80 80),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨Z544,(R Z4276 u84 84),Z544,Z544⟩,⟨Z1393,Z5127,Z1393,Z1393⟩,⟨(R u106 Z2178 106),Z6386,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3320,Z7691,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3635,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4737,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1553,(R Z5358 u84 84),Z1553,Z1553⟩,⟨(R u45 Z2383 45),Z6831,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z255,Z3879,Z255,Z255⟩,⟨Z1101,Z4849,Z1101,Z1101⟩,⟨Z1818,(R Z5600 u103 103),Z1818,Z1818⟩,⟨(R u49 Z2578 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4135,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1304,Z5006,Z1304,Z1304⟩,⟨(R u102 Z1969 102),Z6130,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u62 (R u60 Z2957 60) 62),(R (R Z7468 u16 16) u80 80),(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨Z563,Z4328,Z563,Z563⟩,⟨Z1414,(R Z5194 u84 84),Z1414,Z1414⟩,⟨Z2214,Z6510,Z2214,Z2214⟩,⟨Z3357,Z7754,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3683,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z934,(R Z4760 u103 103),Z934,Z934⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5425,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6872,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z290,Z3995,Z290,Z290⟩,⟨(R Z1145 u88 88),Z4911,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1834,Z5693,Z1834,Z1834⟩,⟨(R u113 Z2617 113),(R Z7382 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4191 u84 84),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1343,Z5067,Z1343,Z1343⟩,⟨Z2003,(R (R Z6234 u16 16) u80 80),Z2003,Z2003⟩,⟨(R u60 Z3056 60),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z591 u16 16),Z4383,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u60 Z1431 60),Z5222,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2236,(R Z6598 u64 64),Z2236,Z2236⟩,⟨Z3434,(R Z7826 u64 64),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3501,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4495,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1484 93),(R Z5269 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u106 Z2272 106),Z6769,(R u106 Z2272 106),(R u106 Z2272 106)⟩⟩,⟨⟨Z166,Z3759,Z166,Z166⟩,⟨(R u24 Z994 24),(R Z4793 u84 84),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z5483 u103 103),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u113 Z2512 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z340,Z4054,Z340,Z340⟩,⟨(R u24 Z1202 24),(R Z4947 u84 84),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1856,Z6002,Z1856,Z1856⟩,⟨(R u62 (R u56 Z2749 56) 62),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z522,(R Z4254 u84 84),Z522,Z522⟩,⟨Z1377,Z5103,Z1377,Z1377⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z6334 u16 16) u80 80),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u127 Z3245 127),(R Z7565 u64 64),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3579,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z767,Z4571,Z767,Z767⟩,⟨(R u29 Z1506 29),(R (R Z5332 u84 84) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6799,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨(R u1 Z195 1),Z3861,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1013,Z4821,Z1013,Z1013⟩,⟨Z1787,Z5537,Z1787,Z1787⟩,⟨(R u113 Z2549 113),(R Z7151 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z366,(R Z4091 u103 103),Z366,Z366⟩,⟨(R u24 Z1218 24),Z4979,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u109 (R u102 Z1905 102) 109),Z6078,(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R u56 (R u24 Z2853 24) 56),(R (R Z7453 u16 16) u80 80),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z548,(R Z4295 u84 84),Z548,Z548⟩,⟨Z1400,Z5133,Z1400,Z1400⟩,⟨(R (R u106 Z2185 106) u110 110),Z6410,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨Z3325,Z7706,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z87,Z3642,Z87,Z87⟩,⟨Z883,Z4741,Z883,Z883⟩,⟨(R u29 Z1564 29),(R Z5368 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2395 45),Z6840,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z275,Z3975,Z275,Z275⟩,⟨(R u24 Z1111 24),(R Z4860 u103 103),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1822,Z5611,Z1822,Z1822⟩,⟨(R u49 Z2589 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4144,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1322,Z5016,Z1322,Z1322⟩,⟨(R (R u102 Z1975 102) u110 110),Z6146,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7472 u16 16) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z568,(R Z4337 u103 103),Z568,Z568⟩,⟨Z1419,(R Z5198 u84 84),Z1419,Z1419⟩,⟨Z2219,Z6546,Z2219,Z2219⟩,⟨Z3373,Z7772,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3703,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z959,Z4769,Z959,Z959⟩,⟨Z1645,Z5433,Z1645,Z1645⟩,⟨Z2466,(R (R Z6938 u16 16) u80 80),Z2466,Z2466⟩⟩,⟨⟨Z294,Z4005,Z294,Z294⟩,⟨(R u24 Z1154 24),(R Z4921 u84 84),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1838,(R Z5726 u103 103),Z1838,Z1838⟩,⟨(R u60 (R u56 Z2646 56) 60),(R (R Z7401 u16 16) u80 80),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z497,Z4200,Z497,Z497⟩,⟨Z1347,(R Z5075 u84 84),Z1347,Z1347⟩,⟨Z2037,Z6258,Z2037,Z2037⟩,⟨(R u60 Z3066 60),Z7495,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z599,Z4425,Z599,Z599⟩,⟨Z1442,(R Z5227 u103 103),Z1442,Z1442⟩,⟨Z2240,Z6622,Z2240,Z2240⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3515,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z694 u16 16),Z4516,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1489 93),Z5298,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u106 Z2279 106),(R (R Z6780 u16 16) u80 80),(R u106 Z2279 106),(R u106 Z2279 106)⟩⟩,⟨⟨Z176,Z3763,Z176,Z176⟩,⟨Z998,Z4801,Z998,Z998⟩,⟨(R (R Z1737 u38 38) u42 42),Z5511,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2516 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z349 u103 103),Z4064,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u24 Z1206 24),Z4955,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1861,Z6022,Z1861,Z1861⟩,⟨Z2787,(R (R Z7437 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z529,(R Z4261 u84 84),Z529,Z529⟩,⟨Z1383,Z5109,Z1383,Z1383⟩,⟨(R u109 Z2122 109),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7606,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3613,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z773 u80 80),(R Z4628 u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5342 u84 84),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2322 109),Z6807,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3866,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1070 93),(R Z4830 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1800,(R Z5560 u103 103),Z1800,Z1800⟩,⟨(R u113 Z2553 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z383,Z4104,Z383,Z383⟩,⟨(R u24 Z1222 24),Z4986,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨(R u102 Z1953 102),Z6094,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u113 Z2921 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z555,Z4316,Z555,Z555⟩,⟨Z1406,Z5143,Z1406,Z1406⟩,⟨Z2197,Z6426,Z2197,Z2197⟩,⟨Z3333,(R Z7731 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3651,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z908,Z4751,Z908,Z908⟩,⟨(R u93 Z1581 93),(R (R Z5391 u84 84) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2412 109),Z6846,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u102 Z282 102),Z3984,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1131,(R Z4878 u103 103),Z1131,Z1131⟩,⟨Z1826,Z5638,Z1826,Z1826⟩,⟨(R u113 Z2603 113),Z7309,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z460,Z4152,Z460,Z460⟩,⟨Z1329,(R Z5057 u84 84),Z1329,Z1329⟩,⟨Z1987,Z6162,Z1987,Z1987⟩,⟨(R u127 Z3038 127),(R (R Z7476 u16 16) u80 80),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z575,Z4349,Z575,Z575⟩,⟨(R u60 Z1423 60),Z5208,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2223,Z6562,Z2223,Z2223⟩,⟨Z3384,Z7783,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3721,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z980,Z4773,Z980,Z980⟩,⟨(R (R Z1656 u80 80) u88 88),Z5443,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R (R Z2483 u80 80) u110 110),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩⟩,⟨⟨Z310,Z4011,Z310,Z310⟩,⟨Z1174,Z4925,Z1174,Z1174⟩,⟨Z1844,(R Z5763 u103 103),Z1844,Z1844⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R Z7405 u16 16) u80 80),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u106 Z501 106),Z4207,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1352,(R (R Z5080 u84 84) u103 103),Z1352,Z1352⟩,⟨(R u56 Z2047 56),(R Z6290 u64 64),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7500 u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z606,(R Z4437 u103 103),Z606,Z606⟩,⟨(R Z1462 u124 124),Z5236,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u60 Z2248 60),Z6658,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3489,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z614 u80 80),Z4452,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1469 29),Z5247,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u60 Z2259 60),Z6718,(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨Z159,Z3735,Z159,Z159⟩,⟨(R Z985 u84 84),(R Z4784 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5456 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2505 49),Z7039,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z321,Z4025,Z321,Z321⟩,⟨Z1193,Z4932,Z1193,Z1193⟩,⟨Z1849,(R (R Z5970 u16 16) u80 80),Z1849,Z1849⟩,⟨(R Z2705 u61 61),(R (R (R Z7410 u16 16) u64 64) u80 80),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z512,(R Z4223 u103 103),Z512,Z512⟩,⟨Z1357,Z5090,Z1357,Z1357⟩,⟨(R u102 Z2069 102),(R (R Z6310 u16 16) u80 80),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7525,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3547,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z722 u110 110),Z4534,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u93 Z1496 93),(R Z5317 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2297 45),(R (R Z6786 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R Z188 u84 84),Z3827,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1003,Z4808,Z1003,Z1003⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5522,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u49 Z2525 49),Z7089,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z354,Z4071,Z354,Z354⟩,⟨(R u56 (R u24 Z1211 24) 56),Z4966,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨Z1866,Z6046,Z1866,Z1866⟩,⟨(R u127 Z2831 127),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z541,(R Z4272 u84 84),Z541,Z541⟩,⟨Z1390,(R Z5119 u103 103),Z1390,Z1390⟩,⟨(R u106 Z2171 106),Z6374,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3317,(R Z7631 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3620,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4734,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1532 93),(R Z5353 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2333 45),(R Z6817 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z244,Z3876,Z244,Z244⟩,⟨Z1091,(R Z4841 u103 103),Z1091,Z1091⟩,⟨(R Z1814 u103 103),(R Z5590 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2558 113),Z7278,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4128 u84 84),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u93 Z1287 93),Z4997,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u102 Z1962 102),Z6114,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R Z2942 u125 125),(R (R Z7465 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z560,Z4325,Z560,Z560⟩,⟨Z1411,(R Z5167 u103 103),Z1411,Z1411⟩,⟨Z2211,(R Z6446 u64 64),Z2211,Z2211⟩,⟨Z3351,Z7742,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3660,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z931 u84 84),Z4756,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5420,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨Z2446,Z6857,Z2446,Z2446⟩⟩,⟨⟨Z287,Z3991,Z287,Z287⟩,⟨(R Z1142 u88 88),Z4908,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1831,Z5666,Z1831,Z1831⟩,⟨(R u113 Z2614 113),Z7326,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z483 u42 42),Z4171,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1337,Z5062,Z1337,Z1337⟩,⟨Z2000,Z6198,Z2000,Z2000⟩,⟨(R Z3049 u124 124),(R (R Z7484 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z588 u16 16),Z4374,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u60 Z1428 60),(R Z5214 u103 103),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2231,Z6582,Z2231,Z2231⟩,⟨Z3422,Z7808,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3496,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z4483 u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1475 29),(R Z5260 u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2264 u42 42),Z6735,(R Z2264 u42 42),(R Z2264 u42 42)⟩⟩,⟨⟨Z163,Z3741,Z163,Z163⟩,⟨Z991,(R Z4788 u84 84),Z991,Z991⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5467,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2509 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z331,Z4032,Z331,Z331⟩,⟨(R Z1198 u88 88),(R Z4940 u84 84),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1853,Z5990,Z1853,Z1853⟩,⟨(R Z2731 u125 125),(R (R Z7417 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z518,Z4234,Z518,Z518⟩,⟨Z1368,Z5096,Z1368,Z1368⟩,⟨Z2083,(R (R Z6322 u16 16) u80 80),Z2083,Z2083⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7553,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3572,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z747 u16 16),(R Z4560 u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1503 29),(R Z5328 u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2303 45),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R Z192 u84 84),Z3858,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u24 Z1007 24),Z4816,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1772,Z5532,Z1772,Z1772⟩,⟨(R u49 Z2530 49),Z7101,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z360,Z4079,Z360,Z360⟩,⟨(R u24 Z1215 24),(R Z4971 u103 103),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z1870,Z6066,Z1870,Z1870⟩,⟨(R u56 Z2846 56),(R (R Z7447 u16 16) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z545,(R (R Z4284 u84 84) u103 103),Z545,Z545⟩,⟨Z1394,Z5128,Z1394,Z1394⟩,⟨(R u106 Z2182 106),Z6390,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3322,(R Z7696 u64 64),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3637,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4738,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1554 29),(R Z5363 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2384 45),Z6833,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z258,Z3881,Z258,Z258⟩,⟨(R u24 Z1106 24),(R Z4851 u103 103),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1819,Z5602,Z1819,Z1819⟩,⟨(R u49 Z2579 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4136,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1307,Z5007,Z1307,Z1307⟩,⟨(R (R u102 Z1971 102) u110 110),Z6134,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u62 (R u60 Z2959 60) 62),(R (R Z7469 u16 16) u80 80),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z564,Z4330,Z564,Z564⟩,⟨Z1416,(R Z5195 u84 84),Z1416,Z1416⟩,⟨Z2215,Z6534,Z2215,Z2215⟩,⟨Z3359,Z7755,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3684,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z936,Z4762,Z936,Z936⟩,⟨Z1606,Z5426,Z1606,Z1606⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6873 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u102 Z291 102),Z3996,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1146,(R Z4913 u103 103),Z1146,Z1146⟩,⟨Z1835,(R Z5709 u103 103),Z1835,Z1835⟩,⟨Z2628,Z7383,Z2628,Z2628⟩⟩,⟨⟨(R u106 Z492 106),Z4194,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1344,Z5068,Z1344,Z1344⟩,⟨Z2030,Z6238,Z2030,Z2030⟩,⟨(R u60 Z3060 60),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z593,(R Z4390 u103 103),Z593,Z593⟩,⟨(R u60 Z1432 60),Z5223,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2237,Z6602,Z2237,Z2237⟩,⟨Z3451,Z7833,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3503,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4513,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1485 93),Z5272,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2273,Z6772,Z2273,Z2273⟩⟩,⟨⟨Z167,Z3760,Z167,Z167⟩,⟨(R u24 Z995 24),(R Z4794 u84 84),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5494,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u113 Z2513 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z343,Z4055,Z343,Z343⟩,⟨(R u24 Z1203 24),Z4952,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1857,Z6006,Z1857,Z1857⟩,⟨(R u102 Z2770 102),(R (R Z7434 u16 16) u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z524,(R Z4256 u84 84),Z524,Z524⟩,⟨Z1380,Z5104,Z1380,Z1380⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R Z6338 u16 16) u80 80),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u127 Z3246 127),Z7580,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3589,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z768,Z4572,Z768,Z768⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5334 u84 84),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2318 109),Z6800,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3862,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1042,Z4826,Z1042,Z1042⟩,⟨Z1788,(R Z5543 u103 103),Z1788,Z1788⟩,⟨(R u113 Z2550 113),(R Z7157 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4092 u103 103),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u56 (R u24 Z1219 24) 56),Z4980,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u109 (R u102 Z1906 102) 109),Z6082,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R u56 (R u24 Z2856 24) 56),(R (R Z7454 u16 16) u80 80),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨Z550,(R Z4296 u84 84),Z550,Z550⟩,⟨Z1401,Z5138,Z1401,Z1401⟩,⟨(R (R u106 Z2187 106) u110 110),Z6414,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3327,(R Z7711 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z88,Z3644,Z88,Z88⟩,⟨Z894,(R Z4743 u103 103),Z894,Z894⟩,⟨(R u29 Z1565 29),(R (R Z5374 u84 84) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2397 45),Z6841,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z276,Z3979,Z276,Z276⟩,⟨Z1114,Z4862,Z1114,Z1114⟩,⟨Z1823,Z5612,Z1823,Z1823⟩,⟨(R u49 Z2590 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4146,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1323,(R Z5030 u103 103),Z1323,Z1323⟩,⟨(R (R u102 Z1976 102) u110 110),Z6150,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨Z2999,(R (R (R Z7473 u16 16) u64 64) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z569,(R Z4338 u103 103),Z569,Z569⟩,⟨(R u60 Z1420 60),(R (R Z5200 u84 84) u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2220,Z6550,Z2220,Z2220⟩,⟨Z3375,Z7776,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3716,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z960,Z4770,Z960,Z960⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5435 u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2467,(R (R Z6940 u16 16) u80 80),Z2467,Z2467⟩⟩,⟨⟨Z300,Z4006,Z300,Z300⟩,⟨(R u24 Z1155 24),Z4922,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1839,(R Z5727 u103 103),Z1839,Z1839⟩,⟨(R u56 Z2647 56),(R (R Z7402 u16 16) u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u106 Z498 106),Z4202,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1348,(R Z5076 u84 84),Z1348,Z1348⟩,⟨(R u56 Z2038 56),Z6262,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u60 Z3067 60),Z7496,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z600,Z4426,Z600,Z600⟩,⟨Z1445,Z5229,Z1445,Z1445⟩,⟨Z2241,(R Z6626 u64 64),Z2241,Z2241⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3517,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z695 u16 16),(R Z4521 u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1490 93),(R Z5313 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u106 Z2281 106),(R (R Z6782 u16 16) u80 80),(R u106 Z2281 106),(R u106 Z2281 106)⟩⟩,⟨⟨Z178,Z3764,Z178,Z178⟩,⟨Z999,Z4802,Z999,Z999⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5513 u103 103),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u113 Z2517 113),Z7082,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z350 u103 103),Z4065,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u24 Z1207 24),Z4956,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z1862,Z6030,Z1862,Z1862⟩,⟨(R u56 Z2790 56),(R (R Z7438 u16 16) u80 80),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z530,(R Z4262 u84 84),Z530,Z530⟩,⟨Z1384,Z5110,Z1384,Z1384⟩,⟨(R u106 Z2164 106),Z6350,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u127 (R Z3261 u125 125) 127),Z7612,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3614,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z774 u80 80),(R Z4631 u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1527 93),(R (R Z5344 u84 84) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2324 109),Z6810,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3868,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1076 93),Z4832,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1801,(R Z5561 u103 103),Z1801,Z1801⟩,⟨(R u113 Z2554 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z386,Z4123,Z386,Z386⟩,⟨Z1254,Z4991,Z1254,Z1254⟩,⟨(R u102 Z1954 102),(R Z6098 u64 64),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u113 Z2927 113),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z556,Z4317,Z556,Z556⟩,⟨Z1407,(R Z5149 u103 103),Z1407,Z1407⟩,⟨Z2198,Z6430,Z2198,Z2198⟩,⟨Z3335,Z7733,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3652,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z926,(R Z4752 u84 84),Z926,Z926⟩,⟨(R u93 Z1582 93),(R (R Z5392 u84 84) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6848,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R u102 Z283 102),(R Z3986 u84 84),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1138,Z4889,Z1138,Z1138⟩,⟨Z1827,Z5653,Z1827,Z1827⟩,⟨(R u113 Z2604 113),Z7311,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z465,(R Z4159 u103 103),Z465,Z465⟩,⟨Z1330,Z5058,Z1330,Z1330⟩,⟨Z1990,(R Z6166 u64 64),Z1990,Z1990⟩,⟨(R u127 Z3042 127),(R (R Z7477 u16 16) u80 80),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z579,Z4351,Z579,Z579⟩,⟨Z1424,Z5209,Z1424,Z1424⟩,⟨Z2224,(R Z6566 u64 64),Z2224,Z2224⟩,⟨Z3385,Z7787,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3722,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z981,Z4774,Z981,Z981⟩,⟨(R (R Z1657 u80 80) u88 88),Z5444,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R (R Z2484 u80 80) u110 110),Z6951,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩⟩,⟨⟨Z314,Z4012,Z314,Z314⟩,⟨Z1186,Z4926,Z1186,Z1186⟩,⟨Z1845,Z5774,Z1845,Z1845⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z7406 u16 16) u80 80),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u106 Z503 106),Z4211,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1353,(R Z5082 u84 84),Z1353,Z1353⟩,⟨Z2048,(R (R Z6294 u16 16) u80 80),Z2048,Z2048⟩,⟨(R (R u60 Z3074 60) u64 64),Z7516,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z607,(R Z4438 u103 103),Z607,Z607⟩,⟨(R (R Z1463 u84 84) u124 124),Z5237,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2249,Z6666,Z2249,Z2249⟩,Z3463⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36500 ok36500)
