import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s42876 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211543) (lf 127555160834080) (lf 57349)) (node (lf 319523) (lf 1008913530592428078) (lf 319523) (lf 319523)) (node (lf 101716973658265) (lf 6715398563727063498796) (lf 101716973658265) (lf 101716973658265)) (node (lf 17114587351) (lf 138001864065092) (lf 17114587351) (lf 17114587351))) (node (node (lf 1122313) (lf 3490125) (lf 1153022670682914852) (lf 1122313)) (node (lf 97318121824393) (lf 123151745384515) (lf 97318121824393) (lf 97318121824393)) (node (lf 1441187619047669792) (lf 963865983540887598) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7047274535) (lf 140754334695542) (lf 7047274535) (lf 7047274535))) (node (node (lf 1187857) (lf 3391869) (lf 936857586492817464) (lf 1187857)) (node (lf 11142328850567594819598) (lf 7379517363785671557136) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 128107132035209) (lf 1008916274136842312) (lf 128107132035209) (lf 128107132035209)) (node (lf 139654017663150) (lf 1062963870396416008) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 100615582834835) (lf 954852741401444376) (lf 100615582834835) (lf 100615582834835)) (node (lf 134702859460773) (lf 8264961083723387158552) (lf 134702859460773) (lf 134702859460773)) (node (lf 103367511432038389123694614) (lf 138000521658388) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1908921) (lf 936856484565254164) (lf 1908921) (lf 1908921)))) (node (node (node (lf 1335435) (lf 3260711) (lf 114362363183136) (lf 1335435)) (node (lf 125906229469349) (lf 1008913530995081268) (lf 125906229469349) (lf 125906229469349)) (node (lf 352283) (lf 7822239236948668891180) (lf 352283) (lf 352283)) (node (lf 843877) (lf 1130533261190987832) (lf 843877) (lf 843877))) (node (node (lf 92918464454791) (lf 3473751) (lf 1044931881714122790) (lf 92918464454791)) (node (lf 8560118005452542083208) (lf 6198790635077291409424) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 680003) (lf 7896071253637961613364) (lf 680003) (lf 680003)) (node (lf 1908841) (lf 882780298318970888) (lf 1908841) (lf 1908841))) (node (node (lf 114910844559503) (lf 734170311808974864) (lf 936857587298123844) (lf 114910844559503)) (node (lf 8781505959783715618958) (lf 1008885487811264528) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7449665551) (lf 137998641618964) (lf 7449665551) (lf 7449665551)) (node (lf 7852679221) (lf 891789696731185164) (lf 7852679221) (lf 7852679221))) (node (node (lf 18143619768329) (lf 864783498371137576) (lf 18143619768329) (lf 18143619768329)) (node (lf 93696104730989123407855654) (lf 7896161310237346398232) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1761433) (lf 1130538756467507222) (lf 1761433) (lf 1761433)) (node (lf 141304358953199) (lf 1071939182068498454) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 9463472261) (lf 3359031) (lf 134154378182688) (lf 9463472261)) (node (lf 88859811120682653817520134) (lf 900825489529700416) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 532541) (lf 1008900880974053420) (lf 532541) (lf 532541)) (node (lf 1990891) (lf 138002669551686) (lf 1990891) (lf 1990891))) (node (node (lf 1006739467) (lf 3162467) (lf 1153051258119880742) (lf 1006739467)) (node (lf 59926403915789) (lf 756683907336044560) (lf 59926403915789) (lf 59926403915789)) (node (lf 5839069255) (lf 8265006136212335362102) (lf 5839069255) (lf 5839069255)) (node (lf 16040943787) (lf 1153011673687425032) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161207443) (lf 900827137522073616) (lf 1071971073811923014) (lf 14161207443)) (node (lf 864788446912512144) (lf 8264898033328603856920) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 14430150867) (lf 1130512367248523272) (lf 14430150867) (lf 14430150867)) (node (lf 13798732086116386390070) (lf 96766552965134) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 10268893321) (lf 783720904101576748) (lf 10268893321) (lf 10268893321)) (node (lf 9076653869361651925142) (lf 6715425583125804515368) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 680011) (lf 138004547862560) (lf 680011) (lf 680011)) (node (lf 3260675) (lf 1044949472826425366) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1543626759) (lf 3547567) (lf 140753998102560) (lf 1543626759)) (node (lf 31338833174565) (lf 1144019866924638272) (lf 31338833174565) (lf 31338833174565)) (node (lf 8523341871) (lf 819750794793762862) (lf 8523341871) (lf 8523341871)) (node (lf 6778560549) (lf 1130533264412213352) (lf 6778560549) (lf 6778560549))) (node (node (lf 11610988683) (lf 3424627) (lf 129756332163180) (lf 11610988683)) (node (lf 130304812884133) (lf 6715398548333900709904) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912455614661) (lf 9371954895824997842998) (lf 114912455614661) (lf 114912455614661)) (node (lf 1957999) (lf 7305739390291907379208) (lf 1957999) (lf 1957999))) (node (node (lf 99516071190661) (lf 756694357796782104) (lf 8781713156148537688168) (lf 99516071190661)) (node (lf 64325255864357) (lf 7822203197156533583896) (lf 64325255864357) (lf 64325255864357)) (node (lf 14832804037) (lf 138002669076492) (lf 14832804037) (lf 14832804037)) (node (lf 16577896681) (lf 891794094777696276) (lf 16577896681) (lf 16577896681))) (node (node (lf 120958896734348) (lf 1008900885470511148) (lf 120958896734348) (lf 120958896734348)) (node (lf 11511025036863824265240) (lf 8265006128515753967656) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 794717) (lf 1130534359360454692) (lf 794717) (lf 794717)) (node (lf 3326217) (lf 1098968476816801824) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 155659) (lf 3424537) (lf 135251742343200) (lf 155659)) (node (lf 1466531) (lf 819754099167117364) (lf 1466531) (lf 1466531)) (node (lf 12953526441) (lf 7895990184446622285868) (lf 12953526441) (lf 12953526441)) (node (lf 193520556818524) (lf 129754184122395) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 13745036271621) (lf 3440975) (lf 1062963872275464228) (lf 13745036271621)) (node (lf 97318121808009) (lf 963886874261880899) (lf 97318121808009) (lf 97318121808009)) (node (lf 106115557171377) (lf 8265096203806836424750) (lf 106115557171377) (lf 106115557171377)) (node (lf 6912794663) (lf 6789068426640514777096) (lf 6912794663) (lf 6912794663))) (node (node (lf 18143082815497) (lf 3506557) (lf 1153030368606601272) (lf 18143082815497)) (node (lf 105015240155303) (lf 8264961079325340647440) (lf 105015240155303) (lf 105015240155303)) (node (lf 614411) (lf 9371954905720602493000) (lf 614411) (lf 614411)) (node (lf 202317522370664) (lf 9003056017858387312648) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 14429659287) (lf 1008889885857701912) (lf 14429659287) (lf 14429659287)) (node (lf 9002857885867424759956) (lf 7822284261949826400280) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14967038103) (lf 138002669142036) (lf 14967038103) (lf 14967038103)) (node (lf 2056427) (lf 1044949472692207636) (lf 2056427) (lf 2056427)))) (node (node (node (lf 7158066364012550996100) (lf 3375405) (lf 1107993268392067104) (lf 7158066364012550996100)) (node (lf 6641602578041397330052) (lf 864791194952532022) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1548459) (lf 7379562415175108132908) (lf 1548459) (lf 1548459)) (node (lf 843843) (lf 140754334187576) (lf 843843) (lf 843843))) (node (node (lf 110512261111941) (lf 3440987) (lf 936849888703348774) (lf 110512261111941)) (node (lf 3154485291) (lf 6715299469142098378768) (lf 3154485291) (lf 3154485291)) (node (lf 1728707) (lf 9371846808334429126708) (lf 1728707) (lf 1728707)) (node (lf 15638257833) (lf 1062924286098145288) (lf 15638257833) (lf 15638257833))) (node (node (lf 114910844559497) (lf 774708755769425936) (lf 1153030369411907652) (lf 114910844559497)) (node (lf 97318524526737) (lf 9371900831738748370960) (lf 97318524526737) (lf 97318524526737)) (node (lf 1504262754990080014) (lf 1130480481410842632) (lf 1504262754990080014) (lf 1504262754990080014)) (node (lf 13724904574675183108148) (lf 1098955282677235724) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 31338296188949) (lf 900812289283219496) (lf 31338296188949) (lf 31338296188949)) (node (lf 101717107957927) (lf 9371909843336049639448) (lf 101717107957927) (lf 101717107957927)) (node (lf 1745049) (lf 11811422235) (lf 1745049) (lf 1745049)) (node (lf 9445881521099734106302) (lf 1153011674626949142) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 10000375941) (lf 3211577) (lf 1071984262045827104) (lf 10000375941)) (node (lf 127005338443943) (lf 107215269232704) (lf 127005338443943) (lf 127005338443943)) (node (lf 12953559221) (lf 8265105209906579554348) (lf 12953559221) (lf 12953559221)) (node (lf 1990819) (lf 1130537660177088582) (lf 1990819) (lf 1990819))) (node (node (lf 13624254603) (lf 3178857) (lf 1062950678941237304) (lf 13624254603)) (node (lf 11068532865973856059404) (lf 9371702673355143708688) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 127008023044231) (lf 7896107283534492270646) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315742765) (lf 8560036922513145774088) (lf 7315742765) (lf 7315742765))) (node (node (lf 46732801155093) (lf 954852740864573456) (lf 9076861042636729712710) (lf 46732801155093)) (node (lf 3557187603) (lf 6715389545532692463640) (lf 3557187603) (lf 3557187603)) (node (lf 8929188018558074372242) (lf 1130534357481406472) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17114783987) (lf 1071934784021987342) (lf 17114783987) (lf 17114783987))) (node (node (lf 12416393365) (lf 819749701120606252) (lf 12416393365) (lf 12416393365)) (node (lf 1515577) (lf 8264952085320225423400) (lf 1515577) (lf 1515577)) (node (lf 1810643) (lf 138005219033120) (lf 1810643) (lf 1810643)) (node (lf 3350935) (lf 1153049058022850582) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764917767) (lf 3293509) (lf 8560036937906308562980) (lf 4764917767)) (node (lf 57728185999399) (lf 1008916274136809539) (lf 57728185999399) (lf 57728185999399)) (node (lf 17114341567) (lf 9371765740242601426990) (lf 17114341567) (lf 17114341567)) (node (lf 15638241445) (lf 140754334580840) (lf 15638241445) (lf 15638241445))) (node (node (lf 11610988677) (lf 3309941) (lf 1099008063262589036) (lf 11610988677)) (node (lf 8707655931444491223180) (lf 7895990169053459496976) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027399367) (lf 8265042170506912530496) (lf 14027399367) (lf 14027399367)) (node (lf 909415) (lf 8781478916191355863048) (lf 909415) (lf 909415))) (node (node (lf 14295670933) (lf 783715955561054232) (lf 1153056760107286632) (lf 14295670933)) (node (lf 93091568025196665124454420) (lf 6715425574329711493144) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134704470204565) (lf 137998239006734) (lf 134704470204565) (lf 134704470204565)) (node (lf 2105591) (lf 1098959680723746836) (lf 2105591) (lf 2105591))) (node (node (lf 14899396750) (lf 1144008871808360492) (lf 14899396750) (lf 14899396750)) (node (lf 101717107974313) (lf 7896107275837910876200) (lf 101717107974313) (lf 101717107974313)) (node (lf 15101305045) (lf 138000521805862) (lf 15101305045) (lf 15101305045)) (node (lf 3326221) (lf 828753594659684384) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1204357) (lf 3178789) (lf 114361557778464) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 900827139937992756) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 516157) (lf 7379508371979579588652) (lf 516157) (lf 516157)) (node (lf 193520556818464) (lf 138005085290612) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 40134926016521) (lf 3391829) (lf 140751448342564) (lf 40134926016521)) (node (lf 128104447385737) (lf 1144030866671910996) (lf 128104447385737) (lf 128104447385737)) (node (lf 1153027620231151800) (lf 9371954891426951331886) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638257831) (lf 792716006916276232) (lf 15638257831) (lf 15638257831))) (node (node (lf 1224996691971784716) (lf 3408255) (lf 1098992670636671032) (lf 1224996691971784716)) (node (lf 131404458762415) (lf 7822284257551779889168) (lf 131404458762415) (lf 131404458762415)) (node (lf 12249124504285601153092) (lf 1008923970718318668) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7986913395) (lf 9076861008551869251592) (lf 7986913395) (lf 7986913395))) (node (node (lf 12282159239) (lf 1144021517937393688) (lf 12282159239) (lf 12282159239)) (node (lf 1499191) (lf 7822320290746845429784) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 1130537656821645332) (lf 135804116066455) (lf 135804116066455)) (node (lf 208914457788476) (lf 9076861015148939018260) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 2483101701) (lf 3522861) (lf 1062958370958917664) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 100060658950198) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 2056383) (lf 8265006130714777223212) (lf 2056383) (lf 2056383)) (node (lf 1925349) (lf 138002669535300) (lf 1925349) (lf 1925349))) (node (node (lf 110512261243017) (lf 3318163) (lf 1153022670817132582) (lf 110512261243017)) (node (lf 11611234443) (lf 7822104113566684741648) (lf 11611234443) (lf 11611234443)) (node (lf 97926681115941660810297348) (lf 1144013269854945332) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1049465172316979368) (lf 140746615422984) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 936845489248239752) (lf 878297594512916496) (lf 140751448604740) (lf 936845489248239752)) (node (lf 106114751766697) (lf 6346436649659320827928) (lf 106114751766697) (lf 106114751766697)) (node (lf 123159329702032) (lf 137997836353544) (lf 123159329702032) (lf 123159329702032)) (node (lf 134705544077493) (lf 114361021595660) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10330428900450345598996) (lf 107213658619944) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 135802102669479) (lf 774711499985092648) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008923978503880856) (lf 138001863180320) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 17249067233) (lf 1044931880640380950) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 13221666949) (lf 3522875) (lf 1071986461069115424) (lf 13221666949)) (node (lf 100617059360903) (lf 963875884313002048) (lf 100617059360903) (lf 100617059360903)) (node (lf 1548469) (lf 7084360467899201519662) (lf 1548469) (lf 1548469)) (node (lf 7852597349) (lf 129756331606043) (lf 7852597349) (lf 7852597349))) (node (node (lf 1155085) (lf 3342697) (lf 891820490170613828) (lf 1155085)) (node (lf 130304007577771) (lf 7084324422609508073488) (lf 130304007577771) (lf 130304007577771)) (node (lf 8486466154191170060422) (lf 963870381587398710) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693613) (lf 882802293115224072) (lf 7315693613) (lf 7315693613))) (node (node (lf 10268876947) (lf 963849490866397200) (lf 1071984268622545000) (lf 10268876947)) (node (lf 16308936883) (lf 7822194189957278826520) (lf 16308936883) (lf 16308936883)) (node (lf 51132995510293) (lf 1130481581190922252) (lf 51132995510293) (lf 51132995510293)) (node (lf 17114783959) (lf 1107982274886811662) (lf 17114783959) (lf 17114783959))) (node (node (lf 221195) (lf 900814494413422636) (lf 221195) (lf 221195)) (node (lf 35737953558569) (lf 819747496258879528) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827019) (lf 138000521789476) (lf 1827019) (lf 1827019)) (node (lf 3514795) (lf 747687700647411744) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208302727) (lf 3293511) (lf 114361021792292) (lf 11208302727)) (node (lf 57727112224777) (lf 116559171977292) (lf 57727112224777) (lf 57727112224777)) (node (lf 1564847) (lf 7896071250339426730030) (lf 1564847) (lf 1564847)) (node (lf 16443547845) (lf 1130538762238869612) (lf 16443547845) (lf 16443547845))) (node (node (lf 3154255887) (lf 3252619) (lf 140753864360052) (lf 3154255887)) (node (lf 1433647) (lf 7084360451406527102992) (lf 1433647) (lf 1433647)) (node (lf 13490512009) (lf 1008911876090331200) (lf 13490512009) (lf 13490512009)) (node (lf 8523735147) (lf 936856483759947784) (lf 8523735147) (lf 8523735147))) (node (node (lf 47832447000599) (lf 819738699561877528) (lf 1153056760375722092) (lf 47832447000599)) (node (lf 134702322573477) (lf 7822230218754297856024) (lf 134702322573477) (lf 134702322573477)) (node (lf 47834326425623) (lf 1130511268139532302) (lf 47834326425623) (lf 47834326425623)) (node (lf 17248985321) (lf 6789149498030877360148) (lf 17248985321) (lf 17248985321))) (node (node (lf 35736342700049) (lf 819750800632234030) (lf 35736342700049) (lf 35736342700049)) (node (lf 106115288719513) (lf 963862685006004264) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510338135) (lf 138002669289510) (lf 6510338135) (lf 6510338135)) (node (lf 3490065) (lf 1062940778772611104) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 1098979471933243424) (lf 1204359)) (node (lf 99517413531813) (lf 954870335466537012) (lf 99517413531813) (lf 99517413531813)) (node (lf 516147) (lf 9371756731943835041836) (lf 516147) (lf 516147)) (node (lf 15101305041) (lf 1130511270958104632) (lf 15101305041) (lf 15101305041))) (node (node (lf 79791760605864921497911300) (lf 3539285) (lf 1153051257985663012) (lf 79791760605864921497911300)) (node (lf 128105521160329) (lf 1144031966183538774) (lf 128105521160329) (lf 128105521160329)) (node (lf 1597507) (lf 7896026217641687826484) (lf 1597507) (lf 1597507)) (node (lf 16577781959) (lf 738665108095631368) (lf 16577781959) (lf 16577781959))) (node (node (lf 97316511015053) (lf 3539327) (lf 8781713129760258621496) (lf 97316511015053)) (node (lf 7010555477762724118670) (lf 8265042144118633463824) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827939107644646129676) (lf 9371909876321398472788) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577880243) (lf 738667307118886924) (lf 16577880243) (lf 16577880243))) (node (node (lf 1253401) (lf 783718705078321192) (lf 1253401) (lf 1253401)) (node (lf 65424767508503) (lf 954846689524023320) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761493) (lf 138000521674774) (lf 1761493) (lf 1761493)) (node (lf 1720444884563640382) (lf 828744798566613014) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 4630618117) (lf 3522863) (lf 140750776483872) (lf 4630618117)) (node (lf 56628540203047) (lf 1008913531129298998) (lf 56628540203047) (lf 56628540203047)) (node (lf 1126004373065187498) (lf 8265042159511796252716) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1925351) (lf 1130537660042870852) (lf 1925351) (lf 1925351))) (node (node (lf 7379454317793297612932) (lf 3473761) (lf 140751448358950) (lf 7379454317793297612932)) (node (lf 8633859947400709554314) (lf 6346436645261274316816) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1026930679425286276) (lf 9371954894725486215220) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13355938164705535279146) (lf 936838891573641224) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 10134659219) (lf 819734301515366416) (lf 1153051260133146692) (lf 10134659219)) (node (lf 7084346957107568115856) (lf 7084306412609045069848) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 123159329702032) (lf 1130504670667014152) (lf 123159329702032) (lf 123159329702032)) (node (lf 69826975260727) (lf 9076861010750892507148) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 84122774184073) (lf 1008898681950724136) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015642742935) (lf 7084333443002902364200) (lf 105015642742935) (lf 105015642742935)) (node (lf 761883) (lf 16846028832) (lf 761883) (lf 761883)) (node (lf 3162371) (lf 8781478923887937257494) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1006706695) (lf 3440961) (lf 1108016358136594464) (lf 1006706695)) (node (lf 8486285992611741450374) (lf 1008911880586788928) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4362592303) (lf 8264952088618760306734) (lf 4362592303) (lf 4362592303)) (node (lf 7315693637) (lf 138005085552756) (lf 7315693637) (lf 7315693637))) (node (node (lf 81000834017446539126980612) (lf 3408241) (lf 1044943977013116998) (lf 81000834017446539126980612)) (node (lf 130304007577765) (lf 7895981161854204739600) (lf 130304007577765) (lf 130304007577765)) (node (lf 40136939708425) (lf 8265096208204882935862) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307833233580) (lf 1062946278210371592) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 14295408787) (lf 1008913528579162128) (lf 1099008065410072684) (lf 14295408787)) (node (lf 1482805) (lf 6641611576436974796824) (lf 1482805) (lf 1482805)) (node (lf 12544308438262509879316) (lf 138000521592844) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140204310421687) (lf 9076861011850404134926) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 12617678988) (lf 107213927055404) (lf 12617678988) (lf 12617678988)) (node (lf 35737953542169) (lf 9371765736944066543656) (lf 35737953542169) (lf 35737953542169)) (node (lf 1126021967398977738) (lf 114360215437339) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3211529) (lf 114360215437344) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355835527) (lf 3375437) (lf 936849888569131044) (lf 13355835527)) (node (lf 101716168335525) (lf 117653516156995) (lf 101716168335525) (lf 101716168335525)) (node (lf 11806208975238779568160) (lf 7822320302841473335342) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892455) (lf 1130538762373087342) (lf 1892455) (lf 1892455))) (node (node (lf 11745239183) (lf 3449251) (lf 8560172056890246201400) (lf 11745239183)) (node (lf 11142112669538808283150) (lf 7896017190651223769104) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 15638012101) (lf 9371900858127027437632) (lf 15638012101) (lf 15638012101)) (node (lf 140203773452463) (lf 936857583271591944) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 84023517546404981246148614) (lf 900827138058944536) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101716973625493) (lf 7084369463003828371480) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856248672326) (lf 140754333843470) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2007225) (lf 140749300727828) (lf 2007225) (lf 2007225))) (node (node (lf 1297071879269580816) (lf 95662612439086) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 12416639129) (lf 8265105207707556298792) (lf 12416639129) (lf 12416639129)) (node (lf 8523604055) (lf 1130537658029604902) (lf 8523604055) (lf 8523604055)) (node (lf 3195157) (lf 101166881374240) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 155653) (lf 3277079) (lf 129754184122400) (lf 155653)) (node (lf 1351843) (lf 1144009973803499566) (lf 1351843) (lf 1351843)) (node (lf 12416622761) (lf 7084333445201925619756) (lf 12416622761) (lf 12416622761)) (node (lf 1827031) (lf 138001998282822) (lf 1827031) (lf 1827031))) (node (node (lf 13745036271623) (lf 3539277) (lf 936856485638996004) (lf 13745036271623)) (node (lf 128104984289447) (lf 123158389325900) (lf 128104984289447) (lf 128104984289447)) (node (lf 1441187618913452064) (lf 1008901980485681198) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 7449927719) (lf 5534689829625983565832) (lf 7449927719) (lf 7449927719))) (node (node (lf 9346855575561) (lf 3416479) (lf 8560181064089500958776) (lf 9346855575561)) (node (lf 97318524510375) (lf 819734302119346192) (lf 97318524510375) (lf 97318524510375)) (node (lf 15638012041) (lf 1144024264971223112) (lf 15638012041) (lf 15638012041)) (node (lf 139654017630382) (lf 1071971069651173384) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 118207768879251) (lf 954846689523949592) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702322458773) (lf 9371765728147973521432) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430134471) (lf 1130504671472320532) (lf 14430134471) (lf 14430134471)) (node (lf 1153056760913526968) (lf 8707745989688981749780) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 1597579) (lf 3309863) (lf 1044942872669356064) (lf 1597579)) (node (lf 125905424130181) (lf 1144013272338382900) (lf 125905424130181) (lf 125905424130181)) (node (lf 11584834534455200006170) (lf 7896026213243641315372) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 942181) (lf 1130534360702631992) (lf 942181) (lf 942181))) (node (node (lf 92919001325703) (lf 3490135) (lf 1062946280223637542) (lf 92919001325703)) (node (lf 8560118009301034123400) (lf 6346364587667236257808) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1614019) (lf 8265006135112823734324) (lf 1614019) (lf 1614019)) (node (lf 7047028777) (lf 891787497707929608) (lf 7047028777) (lf 7047028777))) (node (node (lf 97316510998665) (lf 684626312694005776) (lf 8560181070686570725444) (lf 97316510998665)) (node (lf 8781505959233624260750) (lf 1143993478645645328) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1504262754990112838) (lf 137999849668635) (lf 1504262754990112838) (lf 1504262754990112838)) (node (lf 7852564565) (lf 114358604791820) (lf 7852564565) (lf 7852564565))) (node (node (lf 31338296188951) (lf 878307491728326696) (lf 31338296188951) (lf 31338296188951)) (node (lf 93696104730989123407855638) (lf 8265096191712208519192) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843413) (lf 140754333909014) (lf 1843413) (lf 1843413)) (node (lf 141304358887647) (lf 1098960780235374614) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 10000343173) (lf 3424567) (lf 135253889826848) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 900827140743299136) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4094074925) (lf 1144008871808434220) (lf 4094074925) (lf 4094074925)) (node (lf 1925315) (lf 1130531063107223622) (lf 1925315) (lf 1925315))) (node (node (lf 80396297311661228071944203) (lf 3195235) (lf 1153052357631524902) (lf 80396297311661228071944203)) (node (lf 11068316684945203691532) (lf 7822176171160722800656) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 98531217821732469624815622) (lf 9371810780636921724982) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941613) (lf 792724803009429512) (lf 1941613) (lf 1941613))) (node (node (lf 945853788350218387) (lf 89619861962768) (lf 140751448621126) (lf 945853788350218387)) (node (lf 864788446778294416) (lf 9371702677753190219800) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 14295916691) (lf 138002669043720) (lf 14295916691) (lf 14295916691)) (node (lf 13798732086116386258998) (lf 891790796242812942) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 12416393367) (lf 783720897659125804) (lf 12416393367) (lf 12416393367)) (node (lf 9076626847213796245654) (lf 7084360464600666636328) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 679963) (lf 130849265942555) (lf 679963) (lf 679963)) (node (lf 3285391) (lf 1062963871335940118) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617368583) (lf 3178821) (lf 792724804888477732) (lf 2617368583)) (node (lf 22542605918217) (lf 1144021520621748288) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953575607) (lf 7822239238048180518958) (lf 12953575607) (lf 12953575607)) (node (lf 15906709733) (lf 1130534363923857512) (lf 15906709733) (lf 15906709733))) (node (node (lf 9731940485) (lf 3178869) (lf 130855843790958) (lf 9731940485)) (node (lf 130303739076749) (lf 7084333429808762830864) (lf 130303739076749) (lf 130303739076749)) (node (lf 13490512069) (lf 900825483691229248) (lf 13490512069) (lf 13490512069)) (node (lf 8523735147) (lf 936849886690082824) (lf 8523735147) (lf 8523735147))) (node (node (lf 117110136316053) (lf 774708756306296856) (lf 9076861061328427384936) (lf 117110136316053)) (node (lf 64325255864341) (lf 7895990173451506008088) (lf 64325255864341) (lf 64325255864341)) (node (lf 16443416773) (lf 1130531059214909452) (lf 16443416773) (lf 16443416773)) (node (lf 2023669) (lf 114359141662740) (lf 2023669) (lf 2023669))) (node (node (lf 12819030159) (lf 1008900880973979692) (lf 12819030159) (lf 12819030159)) (node (lf 11511056563710617518104) (lf 9371810772940340330536) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 6241820749) (lf 1130537657895387172) (lf 6241820749) (lf 6241820749)) (node (lf 3391755) (lf 1107975676205760544) (lf 3391755) (lf 3391755))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522841) (lf 17181311008) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 864790095440904244) (lf 1351717) (lf 1351717)) (node (lf 12953526425) (lf 8264925065921484406828) (lf 12953526425) (lf 12953526425)) (node (lf 1585320401457348640) (lf 138004548419692) (lf 1585320401457348640) (lf 1585320401457348640))) (node (node (lf 40133315338245) (lf 3457359) (lf 1071971071530221604) (lf 40133315338245)) (node (lf 128104984289445) (lf 1008922871206674499) (lf 128104984289445) (lf 128104984289445)) (node (lf 141300197728433) (lf 9371900848231422787630) (lf 141300197728433) (lf 141300197728433)) (node (lf 16040927463) (lf 8707529810309797806088) (lf 16040927463) (lf 16040927463))) (node (node (lf 10035172900632860393480) (lf 3539325) (lf 1044949475108126776) (lf 10035172900632860393480)) (node (lf 97318524477583) (lf 9371765723749927010320) (lf 97318524477583) (lf 97318524477583)) (node (lf 128656485138570) (lf 963886874261880908) (lf 128656485138570) (lf 128656485138570)) (node (lf 24696963180) (lf 1153049057083326472) (lf 24696963180) (lf 24696963180))) (node (node (lf 118209782161559) (lf 1008913529116033048) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002839869819446395028) (lf 7896071238244798824472) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16577650887) (lf 1130531059751780372) (lf 16577650887) (lf 16577650887)) (node (lf 208914994790492) (lf 1062963871201722388) (lf 208914994790492) (lf 208914994790492)))) (node (node (node (lf 1089541) (lf 3391789) (lf 140750642249760) (lf 1089541)) (node (lf 8412526040113757855906) (lf 864791188510081078) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 2056381) (lf 864785691555921964) (lf 2056381) (lf 2056381)) (node (lf 942147) (lf 891820483057057819) (lf 942147) (lf 942147))) (node (node (lf 92919001391241) (lf 3473755) (lf 8560118003799113007142) (lf 92919001391241)) (node (lf 7181017131) (lf 7084234350616960499728) (lf 7181017131) (lf 7181017131)) (node (lf 1613893) (lf 954862082686812212) (lf 1613893) (lf 1613893)) (node (lf 15638241481) (lf 1071931485487104008) (lf 15638241481) (lf 15638241481))) (node (node (lf 792713258540826760) (lf 774698305241579536) (lf 1044949475913433156) (lf 792713258540826760)) (node (lf 106114751783081) (lf 8265105194513416765456) (lf 106114751783081) (lf 106114751783081)) (node (lf 12322920488879004368910) (lf 1130481580922486792) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 16443662517) (lf 1107962482066194444) (lf 16443662517) (lf 16443662517))) (node (node (lf 31337759285257) (lf 900827139132686376) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717107957911) (lf 9371954879332323426328) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843401) (lf 16845766688) (lf 1843401) (lf 1843401)) (node (lf 9445881521099733975230) (lf 792724803948953622) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 11074117765) (lf 3277113) (lf 1099005860212703264) (lf 11074117765)) (node (lf 100616656707719) (lf 954868685058244672) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953559213) (lf 9371909854331165917228) (lf 12953559213) (lf 12953559213)) (node (lf 8929278100447367282850) (lf 1130538759688732742) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476787339) (lf 3211625) (lf 1071957878195994680) (lf 11476787339)) (node (lf 11068532865973856010252) (lf 6420241635954756255760) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1035945575462789314) (lf 8265042165009354391606) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 893005) (lf 8707610875103090622472) (lf 893005) (lf 893005))) (node (node (lf 10182836929063844724740) (lf 954842291477438480) (lf 1153052359779008582) (lf 10182836929063844724740)) (node (lf 7717969971) (lf 7084324427007554584600) (lf 7717969971) (lf 7717969971)) (node (lf 1744981) (lf 1130537656016338952) (lf 1744981) (lf 1744981)) (node (lf 16577880279) (lf 1107963581577822222) (lf 16577880279) (lf 16577880279))) (node (node (lf 12416393353) (lf 864785697394393132) (lf 12416393353) (lf 12416393353)) (node (lf 35737953558581) (lf 9371756729744811786280) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810635) (lf 17181925408) (lf 1810635) (lf 1810635)) (node (lf 3416479) (lf 9076861016248450646038) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4765048839) (lf 3162439) (lf 8707610890496253411364) (lf 4765048839)) (node (lf 57727112241161) (lf 1008916280780783688) (lf 57727112241161) (lf 57727112241161)) (node (lf 12819292335) (lf 7379562416274619760686) (lf 12819292335) (lf 12819292335)) (node (lf 16443613413) (lf 1130534364192292972) (lf 16443613413) (lf 16443613413))) (node (node (lf 774698310208405636) (lf 3342709) (lf 1108015262517346412) (lf 774698310208405636)) (node (lf 8707709976289488486540) (lf 8264925050528321617936) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128107132035271) (lf 9371846814931498893376) (lf 128107132035271) (lf 128107132035271)) (node (lf 1040495) (lf 9002839845076273135624) (lf 1040495) (lf 1040495))) (node (node (lf 7822230218758660702340) (lf 878297595049787416) (lf 9076870070726705397868) (lf 7822230218758660702340)) (node (lf 101716973740197) (lf 7084360455804573614104) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002017000365523092) (lf 1130494775464869902) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249001657) (lf 1107966880112705556) (lf 17249001657) (lf 17249001657))) (node (node (lf 14899724438) (lf 1144021519279570988) (lf 14899724438) (lf 14899724438)) (node (lf 101717107974297) (lf 8265042157312772997160) (lf 101717107974297) (lf 101717107974297)) (node (lf 1843421) (lf 1130504672680280102) (lf 1843421) (lf 1843421)) (node (lf 3408145) (lf 891803990382395424) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1335429) (lf 3195173) (lf 1044936275599491104) (lf 1335429)) (node (lf 88255274414894044227608610) (lf 98966985867316) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 499763) (lf 810742496027377708) (lf 499763) (lf 499763)) (node (lf 193520556802080) (lf 135251742343195) (lf 193520556802080) (lf 193520556802080))) (node (node (lf 40134926082057) (lf 3424597) (lf 8707908128071660404772) (lf 40134926082057)) (node (lf 101716705222793) (lf 1008923970718318659) (lf 101716705222793) (lf 101716705222793)) (node (lf 1153027620231151792) (lf 7084369478396991160372) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16577847527) (lf 6789077433839769534472) (lf 16577847527) (lf 16577847527))) (node (node (lf 1224996691971784712) (lf 3441023) (lf 140751448506424) (lf 1224996691971784712)) (node (lf 131403519221903) (lf 7896071233846752313360) (lf 131403519221903) (lf 131403519221903)) (node (lf 12249052438445024641036) (lf 1144031961552699468) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 13651122103080490516530) (lf 1153051256106614792) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 14429642887) (lf 774711497837576227) (lf 14429642887) (lf 14429642887)) (node (lf 31339772796967) (lf 7896107267041817853976) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798001593970114710) (lf 1130538756333289492) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1711431637323710524) (lf 1153051256911921172) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 4630585349) (lf 3359023) (lf 1071965570347876384) (lf 4630585349)) (node (lf 1368103) (lf 954863182198366262) (lf 1368103) (lf 1368103)) (node (lf 1466539) (lf 9371810775139363586092) (lf 1466539) (lf 1466539)) (node (lf 1990885) (lf 1130531062973005892) (lf 1990885) (lf 1990885))) (node (node (lf 6198790635083801870468) (lf 3375457) (lf 936857585284857894) (lf 6198790635083801870468)) (node (lf 15772000427) (lf 7895891089861657165840) (lf 15772000427) (lf 15772000427)) (node (lf 125908377215173) (lf 8265096207105371308084) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925227) (lf 6125057697579801018376) (lf 1925227) (lf 1925227))) (node (node (lf 1204243) (lf 810737552788455440) (lf 1153049061109858372) (lf 1204243)) (node (lf 97318390276241) (lf 6420223625954293252120) (lf 97318390276241) (lf 97318390276241)) (node (lf 14027391120) (lf 1130493675550572552) (lf 14027391120) (lf 14027391120)) (node (lf 1103514964915290292) (lf 936849886958518284) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10330428896601853558792) (lf 954870334661230632) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 135802102669463) (lf 7822194198753371848744) (lf 135802102669463) (lf 135802102669463)) (node (lf 778333) (lf 108856349032475) (lf 778333) (lf 778333)) (node (lf 17249067201) (lf 1107982275423682582) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 13221798021) (lf 3350935) (lf 1099008059235991584) (lf 13221798021)) (node (lf 127005875364007) (lf 963875879145463872) (lf 127005875364007) (lf 127005875364007)) (node (lf 1548461) (lf 7379508373079091216430) (lf 1548461) (lf 1548461)) (node (lf 7047258181) (lf 138004548681836) (lf 7047258181) (lf 7047258181))) (node (node (lf 42332338626571) (lf 3457387) (lf 1044942877501489220) (lf 42332338626571)) (node (lf 130303739125925) (lf 7379472327789397770256) (lf 130303739125925) (lf 130303739125925)) (node (lf 1035945575395639430) (lf 1008906378532192310) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315497005) (lf 891809492369981448) (lf 7315497005) (lf 7315497005))) (node (node (lf 99516071190675) (lf 963877532305375248) (lf 1099005866386817128) (lf 99516071190675)) (node (lf 12282388627) (lf 7895981166252251250712) (lf 12282388627) (lf 12282388627)) (node (lf 64327135043605) (lf 1130484879725854732) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783927) (lf 140749300678670) (lf 17114783927) (lf 17114783927))) (node (node (lf 12684796045) (lf 900827139401121836) (lf 12684796045) (lf 12684796045)) (node (lf 35737953558553) (lf 7822239234749645635624) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056415) (lf 1130504672546062372) (lf 2056415) (lf 2056415)) (node (lf 3547567) (lf 96768029392928) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355786375) (lf 3342663) (lf 1044931881579905060) (lf 13355786375)) (node (lf 57728185999369) (lf 116553870311491) (lf 57728185999369) (lf 57728185999369)) (node (lf 17114325167) (lf 8265006131814288850990) (lf 17114325167) (lf 17114325167)) (node (lf 16443547813) (lf 140753326931995) (lf 16443547813) (lf 16443547813))) (node (node (lf 3154239495) (lf 3277175) (lf 140753998577782) (lf 3154239495)) (node (lf 25841409253391) (lf 7379508356586416799760) (lf 25841409253391) (lf 25841409253391)) (node (lf 128106595147913) (lf 1144019866924712000) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449960495) (lf 8560172030501967134728) (lf 7449960495) (lf 7449960495))) (node (node (lf 47832446984211) (lf 864780748853870616) (lf 1153055660998295662) (lf 47832446984211)) (node (lf 134702322573461) (lf 7896017195049270280216) (lf 134702322573461) (lf 134702322573461)) (node (lf 65427317907527) (lf 1130512367651176462) (lf 65427317907527) (lf 65427317907527)) (node (lf 2105589) (lf 828759098391986196) (lf 2105589) (lf 2105589))) (node (node (lf 53328528744465) (lf 864786796906020910) (lf 53328528744465) (lf 53328528744465)) (node (lf 12953526455) (lf 1008898681950797864) (lf 12953526455) (lf 12953526455)) (node (lf 794719) (lf 1130531060959739942) (lf 794719) (lf 794719)) (node (lf 3522833) (lf 1071947978161569824) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1335431) (lf 3326245) (lf 1107986671322202144) (lf 1335431)) (node (lf 95119098552453) (lf 963869282075697204) (lf 95119098552453) (lf 95119098552453)) (node (lf 516139) (lf 7084369473998944649260) (lf 516139) (lf 516139)) (node (lf 17248821469) (lf 1130512370469748792) (lf 17248821469) (lf 17248821469))) (node (node (lf 79791760605869319544422404) (lf 3359063) (lf 1153052357497307172) (lf 79791760605869319544422404)) (node (lf 6789194545579406164104) (lf 1144037461594194016) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 565315) (lf 8264961099116549947444) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 747672307484590088) (lf 16577781927) (lf 16577781927))) (node (node (lf 114908697059469) (lf 89620398759960) (lf 9076861034940148318264) (lf 114908697059469)) (node (lf 8781505959783715651750) (lf 9371846788543219826704) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12249124504285601103884) (lf 9371954912317672259668) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 9224480056519836713138) (lf 747674506507845644) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 18143619768341) (lf 878297596123529256) (lf 18143619768341) (lf 18143619768341)) (node (lf 65424633258023) (lf 963853888912982040) (lf 65424633258023) (lf 65424633258023)) (node (lf 14430150809) (lf 138002669158422) (lf 14430150809) (lf 14430150809)) (node (lf 1720444884563509310) (lf 891795194289324054) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 2483200005) (lf 3375413) (lf 127557308317728) (lf 2483200005)) (node (lf 88858040197222780681601030) (lf 1144014371850010678) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1548349) (lf 9371846803936382615596) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 1130538759554515012) (lf 1990887) (lf 1990887))) (node (node (lf 7379454317793767399558) (lf 3490145) (lf 8707908129171172032550) (lf 7379454317793767399558)) (node (lf 1417261) (lf 6641584550441164013584) (lf 1417261) (lf 1417261)) (node (lf 8412670170696942895236) (lf 7379562420672666271798) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040960235) (lf 8560027915313891016712) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013707411) (lf 864780748316999696) (lf 9076897070334237114436) (lf 12013707411)) (node (lf 864788446912544936) (lf 7379454317788934766616) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 5839167571) (lf 882780298318929928) (lf 5839167571) (lf 5839167571)) (node (lf 65428660084791) (lf 675618011578810382) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 101715094462613) (lf 1008913530189774888) (lf 101715094462613) (lf 101715094462613)) (node (lf 135801968320663) (lf 783718699239850024) (lf 135801968320663) (lf 135801968320663)) (node (lf 778323) (lf 127550328406043) (lf 778323) (lf 778323)) (node (lf 3187075) (lf 936856484699471894) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1543577607) (lf 3473729) (lf 140753461166112) (lf 1543577607)) (node (lf 8486322021408760414342) (lf 1008911876090257472) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8523358271) (lf 9371756733043346669614) (lf 8523358271) (lf 8523358271)) (node (lf 7315693605) (lf 138005219770486) (lf 7315693605) (lf 7315693605))) (node (node (lf 9887797121270128132100) (lf 3457393) (lf 1062958375522631750) (lf 9887797121270128132100)) (node (lf 103915728511117) (lf 8264916043329066860560) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729259986953) (lf 9371900852629469298742) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906717868) (lf 1071953477465128968) (lf 15906717868) (lf 15906717868))) (node (node (lf 10268876933) (lf 1144003925214478352) (lf 1108015264664830060) (lf 10268876933)) (node (lf 31339638579237) (lf 6715398552731947221016) (lf 31339638579237) (lf 31339638579237)) (node (lf 14295916741) (lf 1130504670935449612) (lf 14295916741) (lf 14295916741)) (node (lf 140204310192311) (lf 675621310113693716) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14765162636) (lf 954857684640227372) (lf 14765162636) (lf 14765162636)) (node (lf 31339638497305) (lf 7379562412976084877352) (lf 31339638497305) (lf 31339638497305)) (node (lf 1810525) (lf 138002669273124) (lf 1810525) (lf 1810525)) (node (lf 3227913) (lf 1044925280483049504) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208417415) (lf 3391821) (lf 8560118002699601379364) (lf 11208417415)) (node (lf 92919941079177) (lf 117660831105100) (lf 92919941079177) (lf 92919941079177)) (node (lf 1441187619047702584) (lf 8265042160611307880494) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7449944167) (lf 140754334629998) (lf 7449944167) (lf 7449944167))) (node (node (lf 11745222795) (lf 3187075) (lf 8707746009480191049784) (lf 11745222795)) (node (lf 11142328850567594852390) (lf 8264952072126085890064) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 13490495625) (lf 8265105220901695832128) (lf 13490495625) (lf 13490495625)) (node (lf 139654017663206) (lf 8560181037701221892104) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 10256777044238889312262) (lf 89620398833688) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 134702591025317) (lf 7379517368183718068248) (lf 134702591025317) (lf 134702591025317)) (node (lf 12617996332616565440534) (lf 81366008160276) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2105577) (lf 7231952420594004721684) (lf 2105577) (lf 2105577))) (node (node (lf 1297089471455625232) (lf 954858784151855150) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 106115288703145) (lf 9371909852132142661672) (lf 106115288703145) (lf 106115288703145)) (node (lf 1040479) (lf 1130538757541249062) (lf 1040479) (lf 1040479)) (node (lf 3277077) (lf 107763951239200) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 286727) (lf 3326231) (lf 130853695766560) (lf 286727)) (node (lf 1368227) (lf 1144009971319988270) (lf 1368227) (lf 1368227)) (node (lf 12416622745) (lf 783720898263105580) (lf 12416622745) (lf 12416622745)) (node (lf 2089183) (lf 16846028976) (lf 2089183) (lf 2089183))) (node (node (lf 22541129293831) (lf 3359055) (lf 936857585150640164) (lf 22541129293831)) (node (lf 128104447402121) (lf 139646433067075) (lf 128104447402121) (lf 128104447402121)) (node (lf 106115691389105) (lf 1144009971320061998) (lf 106115691389105) (lf 106115691389105)) (node (lf 7986798663) (lf 666607513789169672) (lf 7986798663) (lf 7986798663))) (node (node (lf 18143082831885) (lf 3441021) (lf 8707755016679445807160) (lf 18143082831885)) (node (lf 97318524510351) (lf 7822239221555506102288) (lf 97318524510351) (lf 97318524510351)) (node (lf 8560226109437932765320) (lf 9371900862525073948744) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1144045712696983726) (lf 140751448113160) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10268893319) (lf 963853888912908312) (lf 10268893319) (lf 10268893319)) (node (lf 6936804533563976614036) (lf 7379562404179991855128) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430134423) (lf 1130511268542185492) (lf 14430134423) (lf 14430134423)) (node (lf 2089211) (lf 936857584076898324) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1335443) (lf 3326247) (lf 1062957271447273504) (lf 1335443)) (node (lf 99517413499013) (lf 1144013269854871604) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564861) (lf 8264961094718503436332) (lf 1564861) (lf 1564861)) (node (lf 827459) (lf 1130537659237564472) (lf 827459) (lf 827459))) (node (node (lf 84122371432581) (lf 3359067) (lf 1107982276497424422) (lf 84122371432581)) (node (lf 8560118009301034107016) (lf 6420151563962208682000) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1630403) (lf 9371810779537410097204) (lf 1630403) (lf 1630403)) (node (lf 13282128667113555558440) (lf 114358336356360) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 114908697043081) (lf 878285499884830736) (lf 8707755023276515573828) (lf 114908697043081)) (node (lf 97318524526761) (lf 7896161305839299887120) (lf 97318524526761) (lf 97318524526761)) (node (lf 1504253957554880526) (lf 138005084799003) (lf 1504253957554880526) (lf 1504253957554880526)) (node (lf 7852564533) (lf 1044912086343483404) (lf 7852564533) (lf 7852564533))) (node (node (lf 31337759301641) (lf 900812289282998307) (lf 31337759301641) (lf 31337759301641)) (node (lf 93696104703966975552176150) (lf 9371900836136794882072) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101239449) (lf 137999715434528) (lf 15101239449) (lf 15101239449)) (node (lf 141304358887615) (lf 1107967979624333334) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 11074084997) (lf 3473719) (lf 17181573152) (lf 11074084997)) (node (lf 100617059377319) (lf 105564055633984) (lf 100617059377319) (lf 100617059377319)) (node (lf 499765) (lf 8265096202707324796972) (lf 499765) (lf 499765)) (node (lf 1925283) (lf 1130533262130511942) (lf 1925283) (lf 1925283))) (node (node (lf 9597722763) (lf 3309923) (lf 891813893100847160) (lf 9597722763)) (node (lf 11068532865973856059428) (lf 7895963147455695224848) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 118210990497927) (lf 900819986133090358) (lf 118210990497927) (lf 118210990497927)) (node (lf 893035) (lf 6789149491433807593480) (lf 893035) (lf 893035))) (node (node (lf 1220629) (lf 79169938022416) (lf 9003056051943247773766) (lf 1220629)) (node (lf 1466419) (lf 6420241640352802766872) (lf 1466419) (lf 1466419)) (node (lf 16309215443) (lf 1130531058946473992) (lf 16309215443) (lf 16309215443)) (node (lf 13798700558169410289718) (lf 114358739009550) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 101715094446217) (lf 810742501865848876) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076653869361651826838) (lf 7379508369780556333096) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765570287955020955674) (lf 138004682096672) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3293443) (lf 1071971070590697494) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764852231) (lf 3195205) (lf 6789149506826970382372) (lf 4764852231)) (node (lf 57727112241189) (lf 109964249628744) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953575599) (lf 7896026214343152943150) (lf 12953575599) (lf 12953575599)) (node (lf 16443580645) (lf 1130537662458789992) (lf 16443580645) (lf 16443580645))) (node (node (lf 95117487743109) (lf 3195253) (lf 17181573296) (lf 95117487743109)) (node (lf 6936768500368374268044) (lf 783705505100316688) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128106595147973) (lf 7822320312737077985344) (lf 128106595147973) (lf 128106595147973)) (node (lf 909419) (lf 8560117987306438590472) (lf 909419) (lf 909419))) (node (node (lf 12147925125) (lf 774702703288090648) (lf 1153051262549065832) (lf 12147925125)) (node (lf 64324987297813) (lf 8264925054926368129048) (lf 64324987297813) (lf 64324987297813)) (node (lf 14295802005) (lf 140754333827084) (lf 14295802005) (lf 14295802005)) (node (lf 16577896633) (lf 1044916484389994516) (lf 16577896633) (lf 16577896633))) (node (node (lf 14966513807) (lf 1008913530458210348) (lf 14966513807) (lf 14966513807)) (node (lf 11511056563710483300376) (lf 900812289551695912) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 761941) (lf 140754334023716) (lf 761941) (lf 761941)) (node (lf 3195149) (lf 140748494503968) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1106053) (lf 3211553) (lf 882806686598234144) (lf 1106053)) (node (lf 29140078370853) (lf 864790088998453300) (lf 29140078370853) (lf 29140078370853)) (node (lf 12416524441) (lf 9371729710346070769708) (lf 12416524441) (lf 12416524441)) (node (lf 1585320401457348640) (lf 138004682637422) (lf 1585320401457348640) (lf 1585320401457348640))) (node (node (lf 22541666230281) (lf 3539279) (lf 1098992669294493732) (lf 22541666230281)) (node (lf 101716168319113) (lf 1008922877850550356) (lf 101716168319113) (lf 101716168319113)) (node (lf 141300197695665) (lf 8265105211006091182126) (lf 141300197695665) (lf 141300197695665)) (node (lf 16577798375) (lf 675614713043927048) (lf 16577798375) (lf 16577798375))) (node (node (lf 10035172900632860393480) (lf 3359103) (lf 1062963873617641528) (lf 10035172900632860393480)) (node (lf 131403519221927) (lf 7379562399781945344016) (lf 131403519221927) (lf 131403519221927)) (node (lf 42336231399437) (lf 1008922871206674508) (lf 42336231399437) (lf 42336231399437)) (node (lf 24696963176) (lf 8781713103371979554824) (lf 24696963176) (lf 24696963176))) (node (node (lf 12282159251) (lf 1144003925751349272) (lf 12282159251) (lf 12282159251)) (node (lf 9002857884217955877012) (lf 8265006119719660945432) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430036119) (lf 1130533258775068692) (lf 14430036119) (lf 14430036119)) (node (lf 208914994790460) (lf 8707908119275567382548) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 872488965) (lf 3457325) (lf 114362497417248) (lf 872488965)) (node (lf 8412490009117514285188) (lf 878307492667850806) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1564851) (lf 7822284272944942678060) (lf 1564851) (lf 1564851)) (node (lf 106994141370981130044981282) (lf 1130512371275055172) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110511187435657) (lf 3490139) (lf 8707691956389057855526) (lf 110511187435657)) (node (lf 3154468875) (lf 7379382255796850196496) (lf 3154468875) (lf 3154468875)) (node (lf 46734412161093) (lf 963869282075770932) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241449) (lf 1098953083653980168) (lf 15638241449) (lf 15638241449))) (node (node (lf 936828446616682632) (lf 783715955024183312) (lf 1062963874422947908) (lf 936828446616682632)) (node (lf 97318524493969) (lf 9371909838938003128336) (lf 97318524493969) (lf 97318524493969)) (node (lf 123709085524113) (lf 1130484879457419272) (lf 123709085524113) (lf 123709085524113)) (node (lf 16443547829) (lf 936838891842076684) (lf 16443547829) (lf 16443547829))) (node (node (lf 31338296188937) (lf 92364077334563) (lf 31338296188937) (lf 31338296188937)) (node (lf 105015777091751) (lf 7084324435803647606824) (lf 105015777091751) (lf 105015777091751)) (node (lf 1843353) (lf 138001057775648) (lf 1843353) (lf 1843353)) (node (lf 9445881521099197104318) (lf 1153012774138593302) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 13221601413) (lf 3359035) (lf 1108013059601661984) (lf 13221601413)) (node (lf 127005875314855) (lf 954868679756505152) (lf 127005875314855) (lf 127005875314855)) (node (lf 1581245) (lf 9371954890327439704108) (lf 1581245) (lf 1581245)) (node (lf 1876069) (lf 140754334302278) (lf 1876069) (lf 1876069))) (node (node (lf 13624270987) (lf 3260777) (lf 1107986675215024184) (lf 13624270987)) (node (lf 97318390292645) (lf 6641602564839673528336) (lf 97318390292645) (lf 97318390292645)) (node (lf 963880284776317062) (lf 9371846809433940754486) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 892973) (lf 1153012773199069192) (lf 892973) (lf 892973))) (node (node (lf 83418980840614172431630340) (lf 963849490866135056) (lf 1153056757825585222) (lf 83418980840614172431630340)) (node (lf 12282405043) (lf 7379472332187444281368) (lf 12282405043) (lf 12282405043)) (node (lf 64327135158341) (lf 1130538755527983112) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880247) (lf 936838891976294414) (lf 16577880247) (lf 16577880247))) (node (node (lf 828746454143238280) (lf 864785690951942188) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 31339772813353) (lf 7084369471799921393704) (lf 31339772813353) (lf 31339772813353)) (node (lf 2056413) (lf 1130494776941264932) (lf 2056413) (lf 2056413)) (node (lf 3449251) (lf 1153051257046138902) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9597689991) (lf 3211591) (lf 1153012775078117412) (lf 9597689991)) (node (lf 31338833158153) (lf 1144024264971190339) (lf 31338833158153) (lf 31338833158153)) (node (lf 1564855) (lf 864786791067549742) (lf 1564855) (lf 1564855)) (node (lf 15906676933) (lf 1130537662727225452) (lf 15906676933) (lf 15906676933))) (node (node (lf 1171471) (lf 3162487) (lf 140753327489132) (lf 1171471)) (node (lf 8707709974640019669132) (lf 9371729694952907980816) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912455614601) (lf 954868679756578880) (lf 114912455614601) (lf 114912455614601)) (node (lf 8523735087) (lf 1153022668803866632) (lf 8523735087) (lf 8523735087))) (node (node (lf 1237015) (lf 810737553325326360) (lf 1153052362329145452) (lf 1237015)) (node (lf 101716973740181) (lf 7379508360984463310872) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761367) (lf 138000521609230) (lf 1761367) (lf 1761367)) (node (lf 2023657) (lf 936838892378947604) (lf 2023657) (lf 2023657))) (node (node (lf 14899724430) (lf 810743601377476654) (lf 14899724430) (lf 14899724430)) (node (lf 12416639157) (lf 9371846801737359360040) (lf 12416639157) (lf 12416639157)) (node (lf 1810645) (lf 1130511269750145062) (lf 1810645) (lf 1810645)) (node (lf 3440913) (lf 114360349671456) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1597573) (lf 3227941) (lf 1062950674377408544) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 98961147322420) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 499755) (lf 7822230229749414133804) (lf 499755) (lf 499755)) (node (lf 15101321425) (lf 138005219508342) (lf 15101321425) (lf 15101321425))) (node (node (lf 79790579942186610048679940) (lf 3473749) (lf 1153049058962374692) (lf 79790579942186610048679940)) (node (lf 128105521225897) (lf 1008923977362178134) (lf 128105521225897) (lf 128105521225897)) (node (lf 1153027620231119024) (lf 7379517383576880857140) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16040911047) (lf 936831194992132104) (lf 16040911047) (lf 16040911047))) (node (node (lf 1224996691971768328) (lf 3473791) (lf 8707908139066776682552) (lf 1224996691971768328)) (node (lf 131403384971407) (lf 8265006115321614434320) (lf 131403384971407) (lf 131403384971407)) (node (lf 12249124496039062568972) (lf 1144037459110920268) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16443662515) (lf 1153052355618258952) (lf 16443662515) (lf 16443662515))) (node (node (lf 14429905047) (lf 774711505823563816) (lf 14429905047) (lf 14429905047)) (node (lf 31339772698647) (lf 8265042148516679974936) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101255893) (lf 140754333892628) (lf 15101255893) (lf 15101255893)) (node (lf 2089087) (lf 747680004065984534) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1409392645) (lf 3408175) (lf 1098987168514752544) (lf 1409392645)) (node (lf 30239724216359) (lf 1008906383028650038) (lf 30239724216359) (lf 30239724216359)) (node (lf 2056371) (lf 900814488574951468) (lf 2056371) (lf 2056371)) (node (lf 1876163) (lf 1130533261996294212) (lf 1876163) (lf 1876163))) (node (node (lf 7379382255801213173892) (lf 3408225) (lf 1062963872409681958) (lf 7379382255801213173892)) (node (lf 11745452171) (lf 8264825971336519286800) (lf 11745452171) (lf 11745452171)) (node (lf 1026937276696404162) (lf 8265105214304626065460) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7449976939) (lf 792723703497785352) (lf 7449976939) (lf 7449976939))) (node (node (lf 1543675923) (lf 810727102260609040) (lf 8781713136357328388164) (lf 1543675923)) (node (lf 106114751766673) (lf 6641584554839210524696) (lf 106114751766673) (lf 106114751766673)) (node (lf 15034097808) (lf 1130494775062216712) (lf 15034097808) (lf 15034097808)) (node (lf 2023543) (lf 1062963870664851468) (lf 2023543) (lf 2023543))) (node (node (lf 10330428900450345598984) (lf 963862690173468712) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 100617327796375) (lf 7895981175048344272936) (lf 100617327796375) (lf 100617327796375)) (node (lf 761939) (lf 138001997414432) (lf 761939) (lf 761939)) (node (lf 17248821441) (lf 140749300744214) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 7231862348606289805445) (lf 3375425) (lf 1108015258624950304) (lf 7231862348606289805445)) (node (lf 6715398561535624495238) (lf 963877535526600768) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1564735) (lf 810743595539005486) (lf 1564735) (lf 1564735)) (node (lf 7047258149) (lf 130855843250203) (lf 7047258149) (lf 7047258149))) (node (node (lf 42334217707533) (lf 3285391) (lf 1062957276011003972) (lf 42334217707533)) (node (lf 103915728511141) (lf 774698305845559312) (lf 103915728511141) (lf 103915728511141)) (node (lf 1646665) (lf 1144014369366573110) (lf 1646665) (lf 1646665)) (node (lf 15906717924) (lf 114361021562888) (lf 15906717924) (lf 15906717924))) (node (node (lf 117108257235091) (lf 1008895936393117712) (lf 1108013065641574504) (lf 117108257235091)) (node (lf 16308953267) (lf 8264916047727113371672) (lf 16308953267) (lf 16308953267)) (node (lf 12544308438262509879364) (lf 137998104789004) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577781943) (lf 1062963870799069198) (lf 16577781943) (lf 16577781943))) (node (node (lf 14832279693) (lf 94568939356204) (lf 14832279693) (lf 14832279693)) (node (lf 31339772715033) (lf 7896026211044618059816) (lf 31339772715033) (lf 31339772715033)) (node (lf 2056403) (lf 1130511269615927332) (lf 2056403) (lf 2056403)) (node (lf 3383707) (lf 828752495148040224) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10134610055) (lf 3375433) (lf 1062946280089419812) (lf 10134610055)) (node (lf 10920940896786378440712) (lf 116561319460940) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 2089151) (lf 9371810776238875213870) (lf 2089151) (lf 2089151)) (node (lf 15369543845) (lf 140754334613612) (lf 15369543845) (lf 15369543845))) (node (node (lf 9731956875) (lf 3309943) (lf 7305793459875714990136) (lf 9731956875)) (node (lf 34637770711055) (lf 810727102864588816) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027399365) (lf 7896161332227578953792) (lf 14027399365) (lf 14027399365)) (node (lf 8523735087) (lf 8707745983091911983112) (lf 8523735087) (lf 8523735087))) (node (node (lf 10256632912558071889926) (lf 864774695835664408) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 103916265447589) (lf 8264952076524132401176) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232641372183) (lf 138002669092878) (lf 52232641372183) (lf 52232641372183)) (node (lf 17248985273) (lf 882802293920530452) (lf 17248985273) (lf 17248985273))) (node (node (lf 53330676293657) (lf 878307492130979886) (lf 53330676293657) (lf 53330676293657)) (node (lf 101717107875993) (lf 1144006672785178664) (lf 101717107875993) (lf 101717107875993)) (node (lf 8523620447) (lf 1130533259983028262) (lf 8523620447) (lf 8523620447)) (node (lf 3391763) (lf 1107976775717404704) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 1597575) (lf 3162407) (lf 140749836845088) (lf 1597575)) (node (lf 125905692598437) (lf 1008905283517022260) (lf 125905692598437) (lf 125905692598437)) (node (lf 516123) (lf 7379517379178834346028) (lf 516123) (lf 516123)) (node (lf 17248821457) (lf 138002669436984) (lf 17248821457) (lf 17248821457))) (node (node (lf 79791760605869320014209030) (lf 3408215) (lf 1153056755543883812) (lf 79791760605869320014209030)) (node (lf 8560118009301034123428) (lf 1144037459110920259) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 581699) (lf 9371765743541136310324) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 96766150311944) (lf 15503777959) (lf 15503777959))) (node (node (lf 97316511015049) (lf 13086851107) (lf 1153051259327840312) (lf 97316511015049)) (node (lf 8781442908838841073806) (lf 954842291477512208) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7449698375) (lf 9371954913417183887446) (lf 7449698375) (lf 7449698375)) (node (lf 2007157) (lf 96766418747404) (lf 2007157) (lf 2007157))) (node (node (lf 13745439023113) (lf 810740302842593320) (lf 13745439023113) (lf 13745439023113)) (node (lf 65424633159703) (lf 1008889885857775640) (lf 65424633159703) (lf 65424633159703)) (node (lf 1843415) (lf 1130531059885998102) (lf 1843415) (lf 1843415)) (node (lf 1720444884026638398) (lf 114359275880470) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 4630683653) (lf 3424565) (lf 129756331606048) (lf 4630683653)) (node (lf 88859811120685952419553314) (lf 1144014369366499382) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4362575925) (lf 954857684640301100) (lf 4362575925) (lf 4362575925)) (node (lf 1892547) (lf 140754334285892) (lf 1892547) (lf 1892547))) (node (node (lf 7379454317793767399556) (lf 3514795) (lf 8781713119864653971494) (lf 7379454317793767399556)) (node (lf 24741897609229) (lf 6715371526736136437776) (lf 24741897609229) (lf 24741897609229)) (node (lf 1026937276495052932) (lf 864791189114060854) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906726059) (lf 8707601867903835865096) (lf 15906726059) (lf 15906726059))) (node (node (lf 14161191059) (lf 864770297789153296) (lf 1044949476047650886) (lf 14161191059)) (node (lf 797232803100295312) (lf 756688305382555672) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 7718232147) (lf 1130511267736879112) (lf 7718232147) (lf 7718232147)) (node (lf 69826975031351) (lf 738668406630514702) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10268893333) (lf 1144006675268616232) (lf 10268893333) (lf 10268893333)) (node (lf 7010591510958326464662) (lf 8264925063722461151272) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778315) (lf 138004279394336) (lf 778315) (lf 778315)) (node (lf 3195139) (lf 9002893895968383074326) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617319431) (lf 3506497) (lf 1108019656671526944) (lf 2617319431)) (node (lf 8486322024707295297670) (lf 1008913531800387648) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4228309039) (lf 7084369475098456277038) (lf 4228309039) (lf 4228309039)) (node (lf 7852564549) (lf 17181573147) (lf 7852564549) (lf 7852564549))) (node (node (lf 9731940491) (lf 3482023) (lf 140750777352262) (lf 9731940491)) (node (lf 130304007577741) (lf 9371720687753653223440) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729259970569) (lf 8265105215404137693238) (lf 57729259970569) (lf 57729259970569)) (node (lf 130307833233580) (lf 140749300629512) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 12147957909) (lf 1143993478645571600) (lf 140753327751276) (lf 12147957909)) (node (lf 64324987412517) (lf 7084333434206809341976) (lf 64324987412517) (lf 64324987412517)) (node (lf 14295916693) (lf 1130511268005314572) (lf 14295916693) (lf 14295916693)) (node (lf 9372058511608756486326) (lf 6789077440436839301140) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 14765490324) (lf 963864889196724268) (lf 14765490324) (lf 14765490324)) (node (lf 35737953443865) (lf 864783492532666408) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510321749) (lf 1130531060825522212) (lf 6510321749) (lf 6510321749)) (node (lf 3260681) (lf 1062939679260966944) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13355901063) (lf 3440973) (lf 8707691955289546227748) (lf 13355901063)) (node (lf 128104447402149) (lf 123151745384483) (lf 128104447402149) (lf 128104447402149)) (node (lf 11806208975238779568160) (lf 9371846805035894243374) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7986815079) (lf 1130538762775740532) (lf 7986815079) (lf 7986815079))) (node (node (lf 11745222791) (lf 3219847) (lf 9002893914660080746552) (lf 11745222791)) (node (lf 11142328842320922066958) (lf 9371756716550672252944) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 15638077641) (lf 9371909865326282195008) (lf 15638077641) (lf 15638077641)) (node (lf 1144045712696983726) (lf 1153030365385375752) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10256777044238822162438) (lf 83567984533528) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 134702591025301) (lf 819738700165857304) (lf 134702591025301) (lf 134702591025301)) (node (lf 12618104422856248672278) (lf 1130493676355878932) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17248886969) (lf 936849887495389204) (lf 17248886969) (lf 17248886969))) (node (node (lf 1335331) (lf 1008901984982138926) (lf 1335331) (lf 1335331)) (node (lf 106115288703129) (lf 9371954888128416448552) (lf 106115288703129) (lf 106115288703129)) (node (lf 17114603743) (lf 140754334040102) (lf 17114603743) (lf 17114603743)) (node (lf 3293461) (lf 108863462883360) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 548871) (lf 3408153) (lf 134152230699040) (lf 548871)) (node (lf 1400995) (lf 1144021519413788718) (lf 1400995) (lf 1400995)) (node (lf 106115288604825) (lf 7822203208151649861676) (lf 106115288604825) (lf 106115288604825)) (node (lf 1843297) (lf 138004279984232) (lf 1843297) (lf 1843297))) (node (node (lf 40133315338247) (lf 3408207) (lf 1044949473765949476) (lf 40133315338247)) (node (lf 101716705222821) (lf 139651063988300) (lf 101716705222821) (lf 101716705222821)) (node (lf 141300197744817) (lf 7896161322331974303790) (lf 141300197744817) (lf 141300197744817)) (node (lf 7986798631) (lf 792714907404632072) (lf 7986798631) (lf 7986798631))) (node (node (lf 18143082831881) (lf 3473789) (lf 9002902921859335503928) (lf 18143082831881)) (node (lf 131403519221931) (lf 7896026197850478526480) (lf 131403519221931) (lf 131403519221931)) (node (lf 630859) (lf 9371909869724328706120) (lf 630859) (lf 630859)) (node (lf 7449976937) (lf 8707908112678497615880) (lf 7449976937) (lf 7449976937))) (node (node (lf 12282175639) (lf 1008895936929988632) (lf 12282175639) (lf 12282175639)) (node (lf 9002857885867424759972) (lf 864774696439644184) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967038151) (lf 1130512368053829652) (lf 14967038151) (lf 14967038151)) (node (lf 2056435) (lf 8707754996888236507156) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1597587) (lf 3457321) (lf 1098986069003108384) (lf 1597587)) (node (lf 125906229502117) (lf 1144021519816441908) (lf 125906229502117) (lf 125906229502117)) (node (lf 1548467) (lf 9371765739143089799212) (lf 1548467) (lf 1548467)) (node (lf 942183) (lf 1130538758749208632) (lf 942183) (lf 942183))) (node (node (lf 92919001325701) (lf 3391835) (lf 140749300875302) (lf 92919001325701)) (node (lf 1400875) (lf 6641512492847125954576) (lf 1400875) (lf 1400875)) (node (lf 1663171) (lf 8265042163909842763828) (lf 1663171) (lf 1663171)) (node (lf 15638257865) (lf 1044909887320227848) (lf 15638257865) (lf 15638257865))) (node (node (lf 114910844559501) (lf 756694357259911184) (lf 9002902928456405270596) (lf 114910844559501)) (node (lf 106114751783085) (lf 8265096187314162008080) (lf 106114751783085) (lf 106114751783085)) (node (lf 1504262754990112782) (lf 138005219033115) (lf 1504262754990112782) (lf 1504262754990112782)) (node (lf 7852433461) (lf 1062926485121400844) (lf 7852433461) (lf 7852433461))) (node (node (lf 18143619751945) (lf 900812295390167080) (lf 18143619751945) (lf 18143619751945)) (node (lf 93696104730989123407757334) (lf 8265105198911463276568) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1745097) (lf 137999849668640) (lf 1745097) (lf 1745097)) (node (lf 9445881521099734106334) (lf 936838892513165334) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 13221568645) (lf 3178809) (lf 1062977062656868384) (lf 13221568645)) (node (lf 96218610196615) (lf 105558217089088) (lf 96218610196615) (lf 96218610196615)) (node (lf 499757) (lf 9371900847131911159852) (lf 499757) (lf 499757)) (node (lf 1990851) (lf 1130534361642156102) (lf 1990851) (lf 1990851))) (node (node (lf 11476770955) (lf 3342691) (lf 1044936280431722552) (lf 11476770955)) (node (lf 11068532857727317475340) (lf 8264898028930557345808) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 127007083520135) (lf 7822320307239519846454) (lf 127007083520135) (lf 127007083520135)) (node (lf 7315742797) (lf 936839991085285384) (lf 7315742797) (lf 7315742797))) (node (node (lf 29138736029715) (lf 107212048007184) (lf 1153049061244076102) (lf 29138736029715)) (node (lf 3691421747) (lf 6641602569237720039448) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 1130533257969762312) (lf 14430134419) (lf 14430134419)) (node (lf 13798732086115580952630) (lf 1062927584633028622) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 10268876937) (lf 810742495423397932) (lf 10268876937) (lf 10268876937)) (node (lf 9076653868811560468630) (lf 810740297004122152) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827037) (lf 138005084799008) (lf 1827037) (lf 1827037)) (node (lf 3318163) (lf 140751448227862) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617434119) (lf 3227973) (lf 936839992964333604) (lf 2617434119)) (node (lf 31338833174537) (lf 963880284506996808) (lf 31338833174537) (lf 31338833174537)) (node (lf 1581247) (lf 8264961095818015064110) (lf 1581247) (lf 1581247)) (node (lf 15638241477) (lf 1130538761970434152) (lf 15638241477) (lf 15638241477))) (node (node (lf 11611021453) (lf 3277173) (lf 140753059053672) (lf 11611021453)) (node (lf 8707709976289488486564) (lf 7822203192758487072784) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 110514274869385) (lf 7896107289032050409536) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449960495) (lf 8707691939896383438856) (lf 7449960495) (lf 7449960495))) (node (node (lf 14295408773) (lf 878296495538143256) (lf 1153052362060709992) (lf 14295408773)) (node (lf 93091568025198314593337364) (lf 9371729699350954491928) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16443416725) (lf 1130484879860072462) (lf 16443416725) (lf 16443416725)) (node (lf 17249001705) (lf 1062930883167911956) (lf 17249001705) (lf 17249001705))) (node (node (lf 12751913102) (lf 1144008874291871788) (lf 12751913102) (lf 12751913102)) (node (lf 106115288719541) (lf 7822320299542938452008) (lf 106115288719541) (lf 106115288719541)) (node (lf 761933) (lf 96768163627035) (lf 761933) (lf 761933)) (node (lf 3244301) (lf 96768163627040) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138821) (lf 3244321) (lf 891813885987192864) (lf 1138821)) (node (lf 29140078338053) (lf 878307492533633076) (lf 29140078338053) (lf 29140078338053)) (node (lf 7084382990303170461848) (lf 7084360466799689891884) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1585320401457348640) (lf 134152230699035) (lf 1585320401457348640) (lf 1585320401457348640))) (node (node (lf 40133852274697) (lf 3375445) (lf 1107999868549251108) (lf 40133852274697)) (node (lf 128105521160357) (lf 1144030862041055299) (lf 128105521160357) (lf 128105521160357)) (node (lf 869299194305118384) (lf 9371909855430677545006) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15638257863) (lf 6124994647185017716744) (lf 15638257863) (lf 15638257863))) (node (node (lf 1224988445433233416) (lf 3383707) (lf 1071971072872398904) (lf 1224988445433233416)) (node (lf 105015240155279) (lf 864770298393133072) (lf 105015240155279) (lf 105015240155279)) (node (lf 59928551661581) (lf 1144030862041055308) (lf 59928551661581) (lf 59928551661581)) (node (lf 24696946792) (lf 9003074032256896827400) (lf 24696946792) (lf 24696946792))) (node (node (lf 14429642899) (lf 1143997876692082712) (lf 14429642899) (lf 14429642899)) (node (lf 9002857885867424645268) (lf 9371810764144247308312) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16577650839) (lf 1130534358286712852) (lf 16577650839) (lf 16577650839)) (node (lf 208914994659388) (lf 9003074038853966594068) (lf 208914994659388) (lf 208914994659388)))) (node (node (node (lf 1409359877) (lf 3506477) (lf 1044943972181000224) (lf 1409359877)) (node (lf 8412526037914533249156) (lf 900827140072210486) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1564843) (lf 7896071249239915102252) (lf 1564843) (lf 1564843)) (node (lf 1892581) (lf 114362363183131) (lf 1892581) (lf 1892581))) (node (node (lf 110512261177481) (lf 3539291) (lf 8781478932684030279718) (lf 110512261177481)) (node (lf 11745468587) (lf 684626313297985552) (lf 11745468587) (lf 11745468587)) (node (lf 97926681079912863791333380) (lf 1008905279020564532) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638012073) (lf 1107960283042938888) (lf 15638012073) (lf 15638012073))) (node (node (lf 936845489248256136) (lf 783705504496336912) (lf 1071971073677705284) (lf 936845489248256136)) (node (lf 106114751783057) (lf 9371954874934276915216) (lf 106114751783057) (lf 106114751783057)) (node (lf 15034097864) (lf 1130485978969063432) (lf 15034097864) (lf 15034097864)) (node (lf 16443416757) (lf 828759097855115276) (lf 16443416757) (lf 16443416757))) (node (node (lf 10330320810210796666888) (lf 92369916100648) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 101717107859607) (lf 7379472340983537303592) (lf 101717107859607) (lf 101717107859607)) (node (lf 1646745) (lf 107756703186971) (lf 1646745) (lf 1646745)) (node (lf 9408965512754617893054) (lf 828759098526203926) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11074183301) (lf 3391803) (lf 140753058463776) (lf 11074183301)) (node (lf 127004935774343) (lf 954870336271843392) (lf 127004935774343) (lf 127004935774343)) (node (lf 12685058221) (lf 6715425586424339398702) (lf 12685058221) (lf 12685058221)) (node (lf 7315726437) (lf 138004280246376) (lf 7315726437) (lf 7315726437))) (node (node (lf 909820592747806859) (lf 3309929) (lf 140749837828152) (lf 909820592747806859)) (node (lf 97318390292621) (lf 6715389541134645952528) (lf 97318390292621) (lf 97318390292621)) (node (lf 1035937878814244998) (lf 954863182198439990) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315497005) (lf 828759097586679816) (lf 7315497005) (lf 7315497005))) (node (node (lf 10182981059645284720644) (lf 963859940119330832) (lf 1062977069367787624) (lf 10182981059645284720644)) (node (lf 12148170899) (lf 774702703892070424) (lf 12148170899) (lf 12148170899)) (node (lf 46734814781461) (lf 140754333794312) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114783975) (lf 828759097989333006) (lf 17114783975) (lf 17114783975))) (node (node (lf 221203) (lf 878307491996762156) (lf 221203) (lf 221203)) (node (lf 31339772813337) (lf 7379517376979811090472) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827027) (lf 96768029392923) (lf 1827027) (lf 1827027)) (node (lf 3482023) (lf 1153056754604359702) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10134560903) (lf 3260743) (lf 828759099465728036) (lf 10134560903)) (node (lf 57728185999397) (lf 1144024269602144328) (lf 57728185999397) (lf 57728185999397)) (node (lf 17114325175) (lf 7822284274044454305838) (lf 17114325175) (lf 17114325175)) (node (lf 15906676901) (lf 1108015258624950299) (lf 15906676901) (lf 15906676901))) (node (node (lf 25839664226315) (lf 3211639) (lf 140753461706862) (lf 25839664226315)) (node (lf 8707709976289488437388) (lf 6715425569931664982032) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15638012103) (lf 963875879145537600) (lf 15638012103) (lf 15638012103)) (node (lf 909359) (lf 7305793433487435923464) (lf 909359) (lf 909359))) (node (node (lf 47830433718291) (lf 819744752580083736) (lf 9076897092324469669996) (lf 47830433718291)) (node (lf 99517816152213) (lf 810731500911099928) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426781003847) (lf 1130504671069667342) (lf 65426781003847) (lf 65426781003847)) (node (lf 2023609) (lf 8707601874500905631764) (lf 2023609) (lf 2023609))) (node (node (lf 122058542596238) (lf 810743594935025710) (lf 122058542596238) (lf 122058542596238)) (node (lf 106115288719529) (lf 954855485617045544) (lf 106115288719529) (lf 106115288719529)) (node (lf 1826911) (lf 1130512369261789222) (lf 1826911) (lf 1826911)) (node (lf 3457297) (lf 1044926379994693664) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1138823) (lf 3260709) (lf 1071957873766367264) (lf 1138823)) (node (lf 88255274414891845003001860) (lf 107214463926324) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 499739) (lf 8264952087519248678956) (lf 499739) (lf 499739)) (node (lf 17248821471) (lf 17181925552) (lf 17248821471) (lf 17248821471))) (node (node (lf 79791760533807327459983364) (lf 3490133) (lf 9076861023945032040484) (lf 79791760533807327459983364)) (node (lf 128104984289417) (lf 1144031961552699459) (lf 128104984289417) (lf 128104984289417)) (node (lf 1153027620096901296) (lf 819754093328646196) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16040911015) (lf 8781325793804024987656) (lf 16040911015) (lf 16040911015))) (node (node (lf 79724190736521) (lf 3506559) (lf 1153049060304551992) (lf 79724190736521)) (node (lf 131403384938639) (lf 9371810759746200797200) (lf 131403384938639) (lf 131403384938639)) (node (lf 12249124504285601153036) (lf 8265105231896812109908) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16577880275) (lf 1153056753664835592) (lf 16577880275) (lf 16577880275))) (node (node (lf 7896026202252887867526) (lf 878296496611885096) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 65424767508519) (lf 9371846792941266337816) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430150857) (lf 82465519788054) (lf 14430150857) (lf 14430150857)) (node (lf 1720444884563640414) (lf 96767089836054) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 2483134469) (lf 3457327) (lf 1107994367903711264) (lf 2483134469)) (node (lf 30239724199943) (lf 1008906378532118582) (lf 30239724199943) (lf 30239724199943)) (node (lf 2056363) (lf 7822320301741961707564) (lf 2056363) (lf 2056363)) (node (lf 1876131) (lf 1130534361507938372) (lf 1876131) (lf 1876131))) (node (node (lf 7379454313395251101828) (lf 3440993) (lf 1071971071664439334) (lf 7379454313395251101828)) (node (lf 15772016811) (lf 9371630615761105649680) (lf 15772016811) (lf 15772016811)) (node (lf 954873085387358340) (lf 9371909858729212428340) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7315742795) (lf 6789140484234552836104) (lf 7315742795) (lf 7315742795))) (node (node (lf 82814444134824463330082835) (lf 819744752043212816) (lf 9076861041537218084932) (lf 82814444134824463330082835)) (node (lf 106114751733905) (lf 6715371531134182948888) (lf 106114751733905) (lf 106114751733905)) (node (lf 123159329702032) (lf 138000521560072) (lf 123159329702032) (lf 123159329702032)) (node (lf 69826975260759) (lf 140751448145932) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10330428900450345582600) (lf 1008898686447255592) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 135801968418967) (lf 8264916056523206393896) (lf 135801968418967) (lf 135801968418967)) (node (lf 761931) (lf 13958905883) (lf 761931) (lf 761931)) (node (lf 141304291655872) (lf 936849887629606934) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 1105927) (lf 3408193) (lf 140753326932000) (lf 1105927)) (node (lf 8486322024707362447522) (lf 1008911876090232867) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 4362592311) (lf 7896017207143898185774) (lf 4362592311) (lf 4362592311)) (node (lf 7852630117) (lf 138004682899566) (lf 7852630117) (lf 7852630117))) (node (node (lf 9887652990688889487364) (lf 3375473) (lf 140750643134532) (lf 9887652990688889487364)) (node (lf 97318390243469) (lf 7822194185559232315408) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259987013) (lf 7896161326730020814902) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307833233580) (lf 1044931879700856840) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 12147925139) (lf 1008885487811190800) (lf 1071986467645800556) (lf 12147925139)) (node (lf 8929043885775664726162) (lf 9371720692151699734552) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12544200348022960848916) (lf 1130494775330652172) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577650871) (lf 1153049057485979662) (lf 16577650871) (lf 16577650871))) (node (node (lf 14832607381) (lf 94563100811308) (lf 14832607381) (lf 14832607381)) (node (lf 35737953542185) (lf 8264961092519480180776) (lf 35737953542185) (lf 35737953542185)) (node (lf 2056395) (lf 1130512369127571492) (lf 2056395) (lf 2056395)) (node (lf 3178761) (lf 891802890870751264) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208351879) (lf 3457353) (lf 140749300858916) (lf 11208351879)) (node (lf 97318121824421) (lf 117653516156963) (lf 97318121824421) (lf 97318121824421)) (node (lf 1581121) (lf 900815588086579246) (lf 1581121) (lf 1581121)) (node (lf 9003074085041038983332) (lf 1130537662861443182) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9731956871) (lf 3342711) (lf 936856486981173304) (lf 9731956871)) (node (lf 61026049777679) (lf 7822230214356251344912) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912455598217) (lf 8265096213702441074752) (lf 114912455598217) (lf 114912455598217)) (node (lf 140203773485231) (lf 1153029265873731592) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10256777027746147745798) (lf 878307490654584856) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 103916265447573) (lf 9371756720948718764056) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426780905495) (lf 1130531059349127182) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007273) (lf 1062946279015677972) (lf 2007273) (lf 2007273))) (node (node (lf 53330676293649) (lf 900827139535339566) (lf 53330676293649) (lf 53330676293649)) (node (lf 12416639145) (lf 8265096200508301541416) (lf 12416639145) (lf 12416639145)) (node (lf 778327) (lf 1130534359494672422) (lf 778327) (lf 778327)) (node (lf 3522835) (lf 140748628738080) (lf 3522835) (lf 3522835))))) (node (node (node (node (lf 1204363) (lf 3211559) (lf 891820483057057824) (lf 1204363)) (node (lf 99517145063557) (lf 1008905279020490804) (lf 99517145063557) (lf 99517145063557)) (node (lf 417835) (lf 819749695282135084) (lf 417835) (lf 417835)) (node (lf 1153045214564942032) (lf 1130531062167699512) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 79791760605869320014209028) (lf 3424599) (lf 828759099599945766) (lf 79791760605869320014209028)) (node (lf 8560081976655523119240) (lf 1144037463741677664) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 614467) (lf 864790089602433076) (lf 614467) (lf 614467)) (node (lf 9076870068535266164902) (lf 828737101985218568) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 114908697059465) (lf 123156241842243) (lf 1153052358839484472) (lf 114908697059465)) (node (lf 8781505959783715651726) (lf 963849490866470928) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7449862215) (lf 137997836312584) (lf 7449862215) (lf 7449862215)) (node (lf 7852679253) (lf 828739301008474124) (lf 7852679253) (lf 7852679253))) (node (node (lf 31337759301653) (lf 819747502097350696) (lf 31337759301653) (lf 31337759301653)) (node (lf 93694038668630720082395158) (lf 1143997876692156440) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1761481) (lf 1130534358420930582) (lf 1761481) (lf 1761481)) (node (lf 14093884494345342271550) (lf 1062931982679539734) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 4630814725) (lf 3506485) (lf 130855843250208) (lf 4630814725)) (node (lf 88859811084653856798556166) (lf 1144021519950659638) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362575917) (lf 963864884029259820) (lf 4362575917) (lf 4362575917)) (node (lf 1892515) (lf 114362497417243) (lf 1892515) (lf 1892515))) (node (node (lf 1138699) (lf 3539297) (lf 9076861025044543668262) (lf 1138699)) (node (lf 33538124849165) (lf 7379454313390888255504) (lf 33538124849165) (lf 33538124849165)) (node (lf 1630279) (lf 7896071254737473241142) (lf 1630279) (lf 1630279)) (node (lf 16040943819) (lf 8781388844198808289288) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013723795) (lf 878307490117713936) (lf 1062963874557165638) (lf 12013723795)) (node (lf 864788446912544912) (lf 7895963151853741735960) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5839151123) (lf 891787497707888648) (lf 5839151123) (lf 5839151123)) (node (lf 13798732086116386390102) (lf 747675606019473422) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 101715094462601) (lf 1144021519011135528) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653869361651925158) (lf 9371729708147047514152) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778267) (lf 129749620097051) (lf 778267) (lf 778267)) (node (lf 3219847) (lf 936857584211116054) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764803079) (lf 3522881) (lf 140753863868448) (lf 4764803079)) (node (lf 1384489) (lf 1144019869408149568) (lf 1384489) (lf 1384489)) (node (lf 8523341879) (lf 7379517380278345973806) (lf 8523341879) (lf 8523341879)) (node (lf 7852564517) (lf 17181925584) (lf 7852564517) (lf 7852564517))) (node (node (lf 95117487743115) (lf 3539313) (lf 127557308907624) (lf 95117487743115)) (node (lf 103915460010125) (lf 6641611572038928285712) (lf 103915460010125) (lf 103915460010125)) (node (lf 1477220814650114056) (lf 9371909859828724056118) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 15906668716) (lf 7231952413996934955016) (lf 15906668716) (lf 15906668716))) (node (node (lf 14295441557) (lf 1144021517400522768) (lf 140753461969006) (lf 14295441557)) (node (lf 31339638464533) (lf 783709903146827800) (lf 31339638464533) (lf 31339638464533)) (node (lf 117112149942421) (lf 1130512367516958732) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249001717) (lf 828743699054985236) (lf 17249001717) (lf 17249001717))) (node (node (lf 14765490316) (lf 963864884029186092) (lf 14765490316) (lf 14765490316)) (node (lf 11511056563710617616424) (lf 7822284270745919422504) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 6510321741) (lf 1130533259848810532) (lf 6510321741) (lf 6510321741)) (node (lf 3293449) (lf 1071946878649925664) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13356032135) (lf 3457357) (lf 8781478931584518651940) (lf 13356032135)) (node (lf 101716705222823) (lf 123156241842252) (lf 101716705222823) (lf 101716705222823)) (node (lf 1441187619047702560) (lf 954858784151928878) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 7047274567) (lf 140754334679156) (lf 7047274567) (lf 7047274567))) (node (node (lf 783705509597364358) (lf 3375485) (lf 1153029269094957112) (lf 783705509597364358)) (node (lf 11142328850567594852366) (lf 7084369458605781860368) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14027399305) (lf 9371954901322555981888) (lf 14027399305) (lf 14027399305)) (node (lf 131407344877742) (lf 1044949471886901256) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10268893331) (lf 107212584878104) (lf 10268893331) (lf 10268893331)) (node (lf 103915996881045) (lf 7896026202248525037592) (lf 103915996881045) (lf 103915996881045)) (node (lf 12618104422856248573974) (lf 1130494775867523092) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2105529) (lf 8707691946493453205524) (lf 2105529) (lf 2105529))) (node (node (lf 303139) (lf 1008901980485607470) (lf 303139) (lf 303139)) (node (lf 12953526453) (lf 6641611587432091074604) (lf 12953526453) (lf 12953526453)) (node (lf 1843423) (lf 138001058758712) (lf 1843423) (lf 1843423)) (node (lf 3162391) (lf 13960085536) (lf 3162391) (lf 3162391)))))))
set_option maxRecDepth 524288 in
private def p42876 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e148e5529581fe07b2949c409091d239647e88e4a523081c1588028a51f0e5c120528d88ca123a945c01b0c954a2625184b9001e142a473c81711aa239a943c34d08714a1610286970c954a0e38187d6a50305042c28548a4ff1e8c380527d8132204e409927b91fa1f6293cc703119149de15783189b2338941af8d90a4eb1554939c905112723e44495271894613ec02384ba8e2f192c3c387170bb149be005881111f61ee2936c90f109949ae22c847aa4d311043c652678bc21e2a932c49b095d498e47d886aa4c33f4c80082651fcd497e1cb8bcea4bb07fc10a525b853a0a9412380b49e6304247984f5d834e06840d68f5ca4b311143c652578dfe0abc21c525586be195401d8216a4a70f8440e88fb108d49460f5924d88ea11c438052438a0e177c28952358c0a11d43d651a788da469a919c4592485474622386d30f2140ce22085e10be23fae0fb8fd78c1e11fc7cdc8bb117a217228dc2af064e0c7a28ac5150b6e146a7cac5e70d96463a7a4c5c703d92cc6375915e892f080c022867306f60a3411744959662114c0ec40bd892e109424a40bb817a003405d4f4380de02ea79fc051096d1efe00587bd8f7e1ef279dc6bf0a152cce06480ea810b01f4042484b8c1e1e74404d18911651f0e19391d083cb22dc043c8f91011021625285910d32134a041c4732471001602d805d00be016408080870106021408492331e763d0c7cd8ffd1fd6015c18582051b6a1f0c33c869b0d2e40cc0028255077207923d7c655042907960f281870f5e2ccc37a8b42800b015c925902f000a000413b827f1fae212c80747c380ae492c8178205000a00043fe825904ba403c13b83bb1fae40dc32a867d0f853cee084805b00ba016402b84a51e7e3cec7ca8f9706161a7426992030c063d1623681ea8ffb08143fe481b894a206a79fc4a50212017402c80571e8a48d47ff8fed1e7e1a7492692029e7f3d2479f83131fe53d26186830b1e91493e18b924e9e8b48cc08480850106021c080805d00b2015c0028001246a3ffc7a28fed0616081434e924b2406096481d83af04ee19ec8088fd9109719543e1c6a5119623343df87c31026212c10a83e3057611dc19f524fa4061a74252924d832a134a3fec27f075e096a3e3c81902961f1c3fe524b840a1a441418258a4931d1431186a4a48f0d341df524580a205aa921c44108fd21269148848a48323ec464523f85760cfa91ec139032d48ee21f917ca4731e143d7523791aa212a919c10900b6017402c8057072248dc9198f3b1f2a3e5c1859202a46f0e440848085010e017402f805900ae00140008f431ffa3fac185820504ba095431786390cf21a4413b902f1fae195435288cb0f7e204c10a82bb05821b64818523580ae4892919d23300ba042402b8fed244b129491252338722042402c8057240648cc7ff830b1e8948ce34e805709d248621c0c4a30406014c014437186e20e0421c5231a45e1a923fcc8fd0ff123a63e388e8a45f48a4465522d8cea014c25c522b916221a2914c8fd1025489e1e58b34a44b163427484cca44713ac910c68f2431206e2c684e909a11f2609d843886131f2440d430386120c0c21c521f894a133290cc4a5099d4676252921891174674445521da40223fa90dc78504ba1a5c34d87aea4331a7426752178d36096a90ac20504b9484e2f59178a4230abc192831ea41f114c2414885910a243c459520d82ce056401444838bda120a905c4a509a548268fb860ea40f1294902c69d09a5480e102869d04b91f9e47887e6a403243c44247fb91aa1fea8ffc8fd10c947f634e825aa3f722cc44dc90f11351f3e3e7888aa3f3240c41551f7a31622d28fac89b121e23fa451c8bd11451f363e6889ea3e711340ef51f190d222c440c517f8c5a45fc43147a98f0a1ea2003c0070002194c25791ef8d4a47b643288fd119547ae0468eb4a3d31aec36b51e78656473a486c90d0e15479641e88f91209478e34986faa3c30abc18d51df8c76190437d51dd8c5e18c437d51db8dd6474c8ecc70d121b243448788d6a3af023474e48db8f9e236a8ead18911fd474e2fd86eb0f2d4746225848ea39f101c24751cd87fa46028e5c207041210e28e4c2af05d545f6375917ca38f09947f151a988ae46a28e2c7d508f9470e3ea847a8fe3217408887d18fa21fc28e0c219089e0b928dfc0fd03d946f60a081eaa377129c25485d8a37314ec2ac51b78a7615f28c6d18d0e1d46d603e84cea3671b341645185869a2406157844f08711f568c588568f97111c366870b11ae23643ea87cb110a24043c885b3230946c622891af82ba07728d6c219068146ae0ef81db08a205aa8d4c3470745469e0c381eaa34b0a541a051a38ce212ea8d0c8110e0723ec40e47018e0218e438148c19232217e23d87d38fa6217a41cc7d310711eee3dd88c10c59467e8cc879ca33b237448a519b85fe466648a883791ba20da8cbc6ef05521c2c8cac2ff11ae20ce4878832a32704e40145191843e0a828c7c70b0f22463646c918b920624028c4c90f1219461e48689150faa1f3c47f888b0f2246162db8526a3070fec8c0c449091d45fe47d88c0a2fb116c2fd879d08fe45ee486890f10a945e622981dea2ef17cc307448382be0772240c48308221202309c6ef0e19184630985b30c2145d61e984570901) (q (ReplayFast.packedGroup 6 0x4f0446488fb0ffe05d29e0c4a3210e4b6432684bca77f3ae47d3908700be12743f0885310e62344986908f25b219449dec7632119492646888f724914eee3f0880526314ec610293b09bb702746ed809a89a71a6425284d2a40b015c02e920520cd4ee6847876921214ede03e84cca76b421c03f932f20ce4cdc84653b380ba4ecc102906689a701fc269489f913e23e445453b380ba016c8338fa727630ebc8fe53af819217629d6c07924154eae846877321214ea645a86088fc7194496c40c38a4e030c44389030fc54d267b6802f2692026a9a8c67d26251d1e84384db093a152c2b29351210600cc258874701354e560e29394a74f20943168853118d4e9626a921889df01f427751b5a36a3e9a9d1c4a500fa164426852f180ce4bc29bec26700ba1a1c9be44cf894a01fc26753a18d161ac29cfc1ab06c64e6a9cec65d0aa61ca29cdc26727330e5c929809ea72f071c9cac04301714af633392bc91d72094394885311d54d4e0359352a57b159495e484d921e21342115271a6a249c484153938d821bfa9c8c45108714e2e0d2938aa71f190437f530f8aee0e64987538d88ce079a9c5c26701364a0c9c4c39526814e1e0e3804301694e1635780b4a7073db409a8174a703129434784f3099d4dfe10291fca6fb027c3888745269e20929bdc1b901714de602180b2a6ef112c17253759eda41e4846838b06c62db29b9cf6d03363f629b8c4a309754dbe7b6936d83523f629a9d341013e0e449a9908ea6d717b40ed53698c621bfa9b3c44d03b14d9647d87fea6c70e5412053618946013425c535f8c4a188c3108577261a0e649a6c871269a1d129a8c5650ace4d44841535d860a10e21bbc37706da10e204fc201013d45fe35a917ea6b704d40bc44ef8d1e129427792f8a6b30c2c9255357875610e29aac2f101fd4cce24e839d261a4d049998870a6a7163c0cb42d1860a0b4406582b8a6a3197484647498e92192a9a7c85311ed230e47e88c30c594d3645888f491d3081412d486991d221a2476c74511c623ec476534b9eda4d260d38fd8a68f031408c80fea51f080402e809f8d0e4a3a04ec09d0002027a9a2c49b006612c299fc6bb0dfd48f60dd923ca57b128c95e527b856e10e23a3d27b10c91d0e3a386270e85421e99f9086a687422c2908f4ca57b014495e534184021a24120533f8ef6424295ec4f909754aee0d68fd8a4a30c3492550b3861a0962423c101257a3f6485984d524a23ae4038906720e249fc83c826926364234038906700de3e9c0068019072a068c99b92f51eda20740e3856511f605ac423835907c1494608384db1e9a01e484250b3a57a040402b92511d7201cc038806d20ce42cc7a692bb04be09a483c81cb09f602ea95dd2bb11f62324352527f83960a4c05d52519fb242240838f4d20e201d4383908b21220c4c93f9250a67b11d499dc60503d54aee10092baa673233c3525337872a0d8c92992f4a65f003400e86712613158c25d52bd80ae420c95e8eb9006613747ec81071e9a01dc03c807520ce42cc8428fa704d64cbc0d09308a66b0b6c1678438a5df08040d1839504d205d49778240a66722c441152bd80ae420c039908500e242cc833806d1e9a4af41349331a64241e295ec201257a4cbe26b86a4a65b003400b864f21124cae16e80eaa653193c35245898d261d7432087048b0b16242c285d8a64f1a94992d26311914c8e2018338a6431dfc8484ddb9fb200bc7b681390066420c25193110056376c0838f4d018a00a4104820703a6078c21c531f80fe4672987d30d261e05e298ed07903463f6298dc6710ac649c28d1c4a323454c6602d81790006026a98bc1a11fb14c561ce92f4a627135427186a50ca6420a988c031005a3cb2987d2ed10dd4c36342857709854c2e96c805f2613233c983c09b260b22c43ef5303838201bc05c43c58d3201cc26843c3878610b41e253018082045c95952ff80c205da97ec0610182002a92ac1ff24a94bd610092f4a5f70bc438052f98b1a134297bc20104ce08fc941809aa5eb1a040338240a5e7129426552f1840204d40cf8395048205e4977c82125db235440142998532140c05d438f80f2133a1c5c38f084e0e2a8fec07f23f94bae2c584caa5d318b439f88c311fa23ba973c441088e303a972c0410166005c07552e3a5c64b947ed826d20254b9613882731fa94b8e7538e9f04de3a62970c203009608a236fc3db079a0f5c5bc46db8dbe18c436d52df8bce03548e886d325bb0b2496dc907105b2374416483190c220c296cc67f0d494b5e15482fea5ab19d411852d38dd61f2a968c425259f17fc0f652cd81aa3cd2965c46d08e20972964c447258f1794962c6cd25871bac8c752c188d60ef295fc62f0c621bf295ec8c911f64aee40e80f1047d4ab63c28700a33f467c17f482ba55a20aa859c67f0d0242ca10ac1ff006e0b0410a52b988ce460c0f592b7827205aa95ac0c501fd4ace06280eaa5631bac87752afa1c2438c86fc70721bd4a4e198844b08ce4a4a936c42324da23fa956c903122146f68de85d8a52b171c94a529982b24a62955c20525531a6c12e451b88ca146a953c0ff0562031417652a588ce123a951c1f312e54a8648c885188462184428529f87464a76489884391f2210a94dc4a30ce212f42f6856903b94a662f681dca52f) (ReplayFast.packedGroup 6 0x12c67b690790006421c84284d721064c6c84683630716011c25184d50d4212c48338269266e2cd47d3829d00de02d4091936b096d12c600184d5210e421426b9083008e01c426580b8895f41e47b69087210a19fc0018dd909763e9c0e088472106194c859906704d247f496c803d093a232c46488fd11f6219443584af0962130c2a8854f0bee141c44fc5c5113e15f28fec269013e46d693c86a4a167000c25d8fa7038201bc842886f20e242cc448c8911e9942ce001806f023a0c2c844c0b3001e03fa75cc2050776485a448c205265a148412c8697211521be2658002908f000c98d84fb26e912ee83c8f6d210a000c09a8891211e12ec8338071108e21bc83844bba10e09a425d486fa10a1a6c4374891893a4c3a437c2052785211e84280031eda41e412f84bb20ce132e14090708977421c9999337277a423a12ec3990aee3322001d0871d72000c139933084b7081412d825907520c0a001ceb9210e097426a84dd09b6420c84284a30006015c02e805b20ce3e9c34e92f880073ae4843825d09ba420c25184db210a13548388003108e159402884bb0c6e18bc336867121124234265856d0b1616348478fa70cfa21bc388874511e6235441092f520ce1c1c13f807f2166422a423ceb9210e097426e908309b6421426a88470b1a128c9db48479d723db40178003210e097426d908509aa41c47d38135033a211c2b6858b211e21bc0bc880311aa208497a931f20cd211e8438eb904ba136c84284dd21061354448908f236a01e4997807f1e9a42348338651108e4c528dad0871d72097426d908509aa137484184a309992246251869925d5211e40e88fb0fae025442381030cda4d8479640039d72421c12e84dd2106128c26d908509aa22442b28051097618bc8da8eb9210e097426e9083094622442b284d500a212ec338908d0c5e136c8429079000615b42c5908f07324df4267906680073ae483c81a5210e097426e9083094622442b284d500a212ec336862f0c9a136c84284d100fe211c83386811bb6207447d8fd90fae025400192ee9123097426a8eb9210e137484184db210a128c448858d276d224683c8eb91eda06ac12e908709b642147d38135112215b42c5908f0cfa0e640bc880510a623dc3a287112755224612e84d5210e3ae426d908520f23db40d584dd21063e9c9da84a30d42134434c869d211e0f0c1508399039a2cda3efc8b50e83240c44844d384fe4ec21d8c30b256909768388eb9210e09741d8856d0b1616348478fa70e8241e443784d310a61f8440287de90df0e441ce906704fe4dfa3efd31726311d061cc81a509a6214c9dd44d38cfa49221d8c25d20e23ae426983b100ba4ecc13f90668763134c12e8eb9210e47f47d383b10e82423c33e934900fa421c91e8391075e419c100886f04811d061d8825d23fa3e9c03e84d31d720ecc3a09324876309748fe8fa700fa134c0e184a5210e1f843ef83b110a622c483388d11046080434082410722065c00886a5262619343288653211a4c2484152a98aa6481624d84b090df209442988d10d4a194443751fd9d7247f498b9324a3fb134c84387df1162208c1d89067262a1dbc84743b18fc2214c46884d304ba12948389087040a01fc34e827f09a247f41d892a889a709742528eb9240a41e42698eb925764c9612e84a51d72026c019802f21063db427187ff8aca3cfa269c25d094a41c475c90870fc2134c429805700ba016c02c88d120ce3e9c7a6869d061613443a392a889a709742529071210e1f843ef88531162234441184d300fa1ffc847867d013e4c4c833869d09a11ffe843869927464c4c33d868121161ffc833531184020902269c7df1162208c3f0885311a2097425290871f4e376c833807f0d3a134c26892a9a6a2423a6edc2010d024d8a269c4d304b90b4635e82d084bb4214990825c90df1de484647ff861a1d1a3a0d23d2695097612e906720f23ae402f87410fbe1ffc458908f1046027a3a0d0791d724aec83c825d20ce1d047d38eb900be376c04e809b001a4cac98847ff8402421c33f87e10fbe214c45888d1104608fc178932921121bbc8458693267d1d0675c805f034a4e2c1ca938900062084311c8d5100605d212ed0791d72017c843867f093a188c2b684c310e221ac45888fb119e1f5c12e908f25b24d7c954425da10e19fc24e8eb900be188c2b684c310de2354401886b11f61f5c102825d20f2163c34d8fa7034a4c6404e809b072200ac988932b04b5188e12e90791d7241c49df8fa700f64c9484793c1040a421c33f88d111ee4cb496c825904aa188c34b83910ffe1d029dfc25d20f23ae40d293bf211e15dc5f485af167d4efe102825d1d72017c838869b277e214c3f0809d013600ac988932b27874cb412c53bf8d360814843867f11a24cb412c80771e9a14848459329267e4222954cfa700f64efa12ed0870d420a8483c8eb904ba01ec95493c190a61f849dfd2bb1bb54d0e08180989bb7017c6ed5325a65a1d1a954d08711a21f8c9d547ff8dd6422a3a3c07b040a0eec954425da10e1a8415090791d72017c24e8fa7034a4efc04e809b0056000c019802f2622420c7b6874704ba423c98693252781097675c81a5040a017c838869b0ffe4cac12e932d86160c349a1532b820241c48438017265a4cac42347ff8722))) (q (ReplayFast.packedGroup 6 0x199c25c5255889a0772924c34f028549062d49370a46b0d4c0a15071a0e241ba916c28100e2243a912c39504d22f3c0558b00a4370fe41e152178bfe07a28d1c5692345480e039921ea3fb18140f751bf9bae1762005d2ed001546ce33186b0a35319b425c50b38d5a1db43bb871b0c95423e23583bea11b0374014508788da4b3a842c06f2107070405a50798bd6076a838d07304d2418a487c30d12071a5c12c48fd8d3a134247dc68f09a1096e13f825a91f3017497b48f389b64c2a478c68123f9238602e939a91bb111c96f48d5840a486a469c4472365231e03b908e918b01b484648bd80ba4e7a45dc06b266522c624e930c915f01ac9c447af83fe1eba109c1ff042508460ff8210842f07fc10b48ad879646a2121c201048508ee100823a89871274261423f840208fa11ec2010479218623891be826f218409b480b90c2202a3f9c8610fe51fde45e87f6912f22f445d4881917a225a429c8bd11011fa642987e88fc3214c3f047c591621f12438c8b110e11ae646e86b890ff237443f487791ba21da413c8dd104d1fbe46e87ee8e2723e4389483d91f220f23fac9030fe9108e48184228f83240c3e0487b920621ea427c90f109d2106487884091572354479480f91e2203a3f2c8fd0fc91ee647d87b88e27238438946b991a61ae2316c8c70c5922a6462862c8b8b22bc2e248a791521712452c8ab0b89213e45285c48fef22b42e247f5914e1712211c84f084504de3fb81368f831fd409b400b8f82002a3dcc7b900151f163e2800a8533072c14c506780d64d021c7c4a5071d3f6610292ca9edb080c96a42158cb608527a6c4a925013cee2538f3a9e8709bc92a4f3f89463cfa796c4671e911f0e23287c29d7301f491247fd80f61ff240dc07d10351c6e3c3871a8573081c15c47a78f0a1e9a3d5c7850f551eb63c287ac84b3081412c4257840a095a285c4a70a1508c61018230845f080c117422b840608aa116c203045909561028254896f128c25b44bd894612f2268c4a509a10d5e10483568a9312a42a44229840608a225cc4a3097112d625184b4954301ec75c486f8d324e8a168c20705a1188e03b9358899b1e1491a44af80fe480a032c4a32459001e219842f077d000e2669085095e01947a6800310de2a840018623000e097c859859f1e852a862669085095e01947a6800310de133484284af00d6419c001862300de001c12f90b300ca3d34059800f0022010c0208197077241c4185929503b5001e00184cd210a12bc0328f4d000e21be08e9070892b00a431e8258800f21bc26a80030c4601bc24a90b30166011c841859f000d21be24a90b3099a421425780651e9a000c311806f210e3d0c05c8117008e010c8418f6d09ae2cec9b581d917ce11440a48bc4892b133484284af00d621bc83340079fb242cc2669085095e01ac83390870cfe000c311806f016600440218041032e3db479683af20f206a40038aa101aa12528c2c281023a3d0a859c0030382188a848c17f0051423e140811d016d1ef609180b2899b1ef425280030c4601bc2c684cc9f4f03d401447bd89e2000a120c681040246d412042ef80e20814140830b04b10ba6174842905dd188e84780030c4601c47d380690f7a4212847c0030c4601c425787bd8d3a13c490c46239f4e419c3de8622a11b0a4c08e80b28f7b000c03384af00e613c43de907100060a4c9ca93728f7b000c03384af09e21ef47a6880320e1422e252856d0999200e08e927e8f7b000c03384af078a423c1ce820120e2000c0e584af09e201cc149927f272a02e40918f6d0056011c79681352106126c0ba92fd0f7a2002311cfa720ce41e4843826900ce188c26a84af00060f141e1931d1006071c7b693372755200e8339079072a421c13492f510422354401800300ce12bc03986a1166e0a748458f4d023a4e1c9c1508b8006019c2578073211a2244845508d872a421c0018067095e09a459b807305ee2d6c848832d0ee64e1c84693371ed9188e7d386232309224634a92188c47000c0e584af078a423c278889100e6421c8598201073a485c12f9397017202ec8388f6d0056011c020811d026a420c7968fd91e9a126c97e819b0c461f0290bc67d236a4c52859c003095e13c403990b2a30b421c00184af078a423c33e84f1112201cc83c91fd2167467483343c589e212942c583c49bb71aec36a481d8cfe207492092d8895f4c842574b35868224041a1474588d64612257c4af210a421c83c874509aa135c841936f0006011c402c4a30aca12da3a2c80520f212bc842874526dd20168338b3500063db40218071095e066440290849bb31a5c37d4b35a64212bc9b690789123000c84386510ca6423498d9082904b214c412486b84d2376a40ec201093a2074435824109860e44432c56d032d211e23881ec895f12bc8429087108e135426b90830fff128c3ff484b875210e2423c84720ce4cc43a2c7450006071c843867f04d21a9446488fb103a376c7d3806f02724d4a423c00300e2071c0218805a0e20a04059811d11211d1600190870c9a194c9384551808e13ec981454f832e007c07f44afa64212ba25dc601010512c62fa884a895f41e47b69087210a19fc00184af09ae420c98d908d096207047d3813509764ee2265c269266d12ee38883990aee05e43a2934f1009) (q (ReplayFast.packedGroup 6 0x3d647e5825b00b2040c0ce82d506ea025c11587d90ce647fc954d2a922dd0c3e187916aa76b4e6c8b153b380163c440d2819d22360de47c853a3a756096c317822f045a0dac166830308720eb412a430f80163c4412f8e71061e45249d1916304d609cc13890bf223643ac84b807f0d3a096c9d5c2d506ea08a29d1c00b1e224e8c84b8263217e01fc62f53a38d1e097c334915b09d61ac29cfd0bf04ce4e6e88d938b8efa45c29c4c07904be002c788826b217e43ac185869d04b10c3e12f800b1e2239c48ad85211eb20c3c8b1826b04e609c485f911b21d6425c03b830b04aa09641d483ad0c5e4e0e117822d06ea46961668438861f097c0058f111ce243ac0908623217e098c1339097223619a4117822d05aa0b341b58439061e12148d25381820e41529bec00b1e224dd60d09054a6e714847ac42df85be0b5c11692e10c5e18c41b5825b0606005c12b82b9075a10e216fc37505bd4dbe03880b8a10701b408b9082a6db1ddc8b75363807a0d7c10b535f80ce0e5498853598b1a480a9aac893114d4d4e339822ea6a300fc26b9223042d0ec61d888caa69718bc90c53418c5e08b20c1c18302854b7e0c09290a54319a41165223a452232c96c4c5fa446456a005c00b21d5231e1af8f43102f21241f242df85be08a23dcc8e904b208bc3a2822c89ef19d411741ff8896123c21782ea81534a843cc400b8f7242fc916916b01523d64005934a8317011c27b80b680c319d4116400b8f7242fc140807100163ce40208123268202da005c7b9217e0a049bf839100e2231c7c880a91eb2030401a915b025213b447e80b7017615b402380450332062c89b90971f96126c0ff8061026a002c0bc47c785ae08b20dfc06f037e02ca3dcd2df0f721f1a400c04504511f1e3e3823301523d6493f911b100202ec0e08fcb07860e5458081e708e203c462f4801a4fe446c3e388c71f22097c14b828922c6425c3408f430caa48c23e3c0a91eb2018c4638f9109aa456c094927f22361f1c89b803d1002425c330826106be085c4088703102e02ec14b91630d0221ac26b823f1f96452417b881b0d2a45aa40bc801212e1f1c89b866109aa456c094927f223609844638f91007a0d7c10b881126ca02a47ac806303823f2c0bac39502e920064638f910f8e44dc01e849b09aa456c094927f223602a47ac80630402011414480b7260601cc7e59149026a0e5426b817522c6200433487bf045a030416b8f388f8f13543e38065212d1f1e4638f9109aa456c094927f22364c6c8b7836301523d64031803b0cbe098410b88110e06205c8b182970f8d205e40b886b00de3f2a9a5c52122914bae3bd9170918f231c8a4807309e21ee49c348c78f72071c02188c7217e4b7c9c380bb24fe01bc14b911b07863f2c8b192eb09ae201489b52eb872a2dec0d19054918f01c414080b28f7304a48ad43b1a452085a177c073270102a6054825f023a01b4177911b0762072c05943b18f7242fc1d880a9008a425c13291630a02456a3dcc2ef223602a412f811d00da0c2c0e5908885df02a412f806d1ce21ee484b8045118e458c13490bf05de0c2c3178255045a08bc1a682d5059a48962368438918f140c1d847b984de09848b18623217d02a605483b1823a14cc8ad40a9918e44dc3dc84d501520ec2463c7b90512425c14b91630caa4bac149911b050242fc08e806d118e135405884e722924d2c035824111920e549968fcb003e2072463c7b90526446c14b916300da047414090bf102f011c05a819926364e1c0e093508f73047403687b9226e011c27d80b68f7304743dc802b008a010c84b8f910cc24b7c3e3c0bb24fe06640e0911b1f960d7c09a87c7042d1fee3fd88168f73047403680b709aa0ec608e806d0762458c14b8503016d0ec63dc849b0762194c79c8039038e072c0e08f9122363f2c09a88c7217e0f0c100806710d6207c8ff87bf24ca034c96f9224918f4b7c46352eb8cf21a0417790be8f73047403680b3016a0a5c1409163217e1ee4340801f26962324996934122914b7e27f915a8f731ee48ad45678ace05aa3dcc11d07623ce414082930512425c01b8655217e446c03692df09da02c48a4806b25d61ee440e8fcaa5bf195434080b525be3e449188f42a5bf06e47e58067072a4b7a1d8c3b122b54d467e58f91099645ba1d8c0c5008204749a883b1212e0b5c07543b180da047413283b0a6a30474036804126a64d4405b5353818a047403684d509da13dc8a4913725d64cb41d8c3b1217d4bae32992eaa6a303140368281217e1a04094935109aa4d0427b9149226e4cb446492eca6a304a48b8861d0a6d4d3e18980fea6970a2484b93498caa1a929a0c4ed22b54cde875933386264d1a998c68104d608fa96ac703265a419c00f92d48f731a240358201093a1c0c931932d20ce130c05f81730f714cb6344806b0e064d5411f532b8d2e48527d3c1391f4d240e18b8902a64b11b41e04175826a067c0ba532187e2123a98ec60d0fea22d298cc13924894c5e34d8258a6270adc325530f8c721b52986c46709254c2e345933ea61311bc21c52fd8852077a1d5c3ab032d4be6033886a8f7b01043de52f78d2a482a97ac47525df18140f652ed8ca61a92975c8c925b14b7e3298240a5ab0e440cb52cb8ca21a9295dc65d24094a062b29370a4e3) (ReplayFast.packedGroup 6 0x8bc16a82cd069a10e4237870085bf053418686971eb2133c8b192510506003403f807b04ae45242c182df0fba48dc8d186ff0e021b04237939b07223f2c0058f11079206941e083e3084e0d3423b822f06760d04176812722b5468e9b4814c8b07002c78884d509b24a0c35844cf829a1a5c7ac800b1e22160c16f84d509b6133c8a442df80163c4402c92891e720b7c84b803127b10b7e0a6830d0d2e002c7888e7104ee0b5c0258259045a0b7c03d867522363f2c89b81a522d700cc04d4583829a0c3434b8e710b06425c13b825904ae003438086ff08de18c4360822d045e0b549434583829a1a5c32a830f229201fc2c145878bb204f42a44583a416167c90c430fa60a233c0058f1109b64b620a6d16b0b063f2c0058f1123de002c788830f029a3ce42c388cf260a4ce28b5d16b061e161c97591632346425c32a867b0d494ce60168872a51300b402c9342a347161c8b592eb22c619ec18791a3260a233c94492ed226d4a268b592eb22c6456c8d19305119e161c33d830f0cea014c27a93710ac64b2c8b751a38b063f2c0058f11234647be02e805f217e45248f7915aa40f163427188fca3df1a7440d51a38b0e002c788814d1e7200b41878873a77202622c1c58700163c440a68f39005a0c3c02d88730b06456a8cec28706f608ba2c1c58321d545c62b18c5f80a64dc22c1c7d70e06002c788805b0b0e053479c830f22d645c47ac852118be452485f858309d246728b8c1210a6a18748b84873a6ea026a2c3d2eb22c621cc7e591a3212e19542c351a380163c4426a92eb22c61374032913690e74bac8b1800b1e22456c26d8eb92291161e0a68f3900163c449dd802d061e016c2c387e1a6ea02522c3c00b1e224bac8b184dd226e136c8a484d5029a3ce4016830f1ce21f643eb92290e06085c2c185870fc205dc90c862f0c724a223f0c561096a3cfc3388f9106ca45ba2c1d2eb22c645ac0058f1100fe01e42c1458780163c44975916309b6452426a921e8b0742fc9eb8f5882ef161c2c185d8829b4bac8b1830f00163c440bb84d509b613748ad9149226e01348f78065096e19343178671212e152c2b2881b22de00c47c88fcb06ca067409a814d042d05de875800b1e2205dc02c8f5900ba42fc02b817d86164d1a0bbc17d25d6458c0bb90970caa4dcc8b5867b061e002c788809b0a3f4c1499c417da2b6147c8a4800b1e2241540d08eb91f9505de9b9851f22920c3c0058f11009605f47c881771eb201643f0809b033a06ac7e5911b22b643ac143881b05ae4d023f0c1771eb21f84875417782fa3e44025820326e6147c8a484a525d6458c187800b1e22031403c80290266468c9ed920701361f5c381936510e615b40c781771f95481e0058f1100b601747e590bf031e481a9edc00b277a3c420bed3db1eb2468c0058f110096147c8a484a504064f6c7ac8079018a00a409c8fcb00b64dcc18793dd01321f5c9b2870302664bac8b180ff10e60bc42b68177266205f40d290bf0722446c13c937e90e701e40058f1101fe482c178869d10e54f7602584a5040601e40628029027639c408080ff08e243ac0e9935ca7b743ac0058f1100b24dcc18787e127b34e0404c47e180163c4402c804b25d6458c8b587d7260a1c0c46787e1217e4f5e17b9330a6e7147c8a4800b1e2200cc89b8031212e19d48ad91ef89c24d8228fd16b0a3e14847ac91a38236456a28fc51f005601340258049226e425c7c8830f00163c4402f91a3260a4ef404d51a3a5d6458c8b890eb0ca60c3c0058f11104620649b187af22360aec2468343067e09fc1788873a66242fa28fd16b0a3e4dca3f0d16b25d6458c33d830f05ae09dc116864d0d49147e0058f1122b64f5c8b5800b1e22017c97591630cf641543f0851f0a3a130c068830f1cde21cc7c881a701361f648ff922927b244dc95982bb08a61ebc0ee90970bda19d425e4873a2d64bac8b1867b00163c4402f90550fc2130c28f851d22b603441878e6f10e6468c89b865323de4f628d1c4f523454f6632993ce90e745ac0058f1100be4bac8b1867b20aa1f8428f851d09864bac8b1916f0ca2456c0688e6f10e6232c8ff93cf226e13d43ff4873a5d6458c8b7865122d619ec18786a48fc3456c062800b1e22017c18788730fc24f6404c809b035a06840d381f103e643ac88d8fcb1f2201d409c91710c3a123452c8a5d00514f660058f1127af00c40199097226e4f5633a84f526c14f4e14393c122354f4602891a2a79f481493285e30a764f3628b887f11494f2e147866927930de411753c586c24f129e3c00b1e22026404a81a503563f2c7c884ef257a452426c9136a44301f491053b78d1e4eda62fc683005a040c62f53c58cbe085a9e1c35f178921261a683c08ff7085c1f0c84907c105363fd814ca47f48fc10853c180163c449dfc1ad20a94e7e119911b1f960f0c1ca8bcea507199c89b4c5f85ee0264941823e861f45ac62f830ea713049c1a14c5fa1d64e248b1800d00163c4462f939ea77b069c82a53bb80163c449dcc10920a94ede275838e98bf188c7ac852118be45229c4c02b001a003c0058f1104d609c485f90eb212e014c027804b226e3e4479c9389229214848ad8f5906164ec609080fea713194c0058f1109ba09c484b90eb04e6446c13590bf04be39c49c493b10d3a)))) (q (q (ReplayFast.packedGroup 6 0x47fc02e82010066194c3df920524ca14242f185270f9e2292061c14d029e0b7c85f80792292002c788805d02ea01d47e582f522c6136c3f0882320ce030c069803309ea44da069c00b1e22136c344849d00ba08040ba8e6f01361f643eb91ff24c6130c2ba817309ea1efc89b85090ca64f3c0699264818705340a782df217e01e48a4868900163c4402e817500ea3f2c17a916309b61f84411823f20ce127410080ed0dc239bc402809b0fb21f5c93184c30aea05cc3df90550a120ab408480c2900b002c7888033005a44dc79c867526c11f860ba800b1e224c1404d8033005a44dc9ea8f388ad305340a782df217e3f2c0058f1100ba05d488d939f115e06944119305013600cc89b84f522b50bd60a6814f05be42fc03c914900ea3f2c00681750cd208bc1ac93b30f02446c457839524a505d60a7814d04be0b7c0ba90be85bf01dc481417580163c44133826b2769053e0058f1105be42fc0a7817504c615a4027909682f71a04352417582f6002c7888f5900b205d489b80332716026498288cf0fc20bd4976916285eb1e0417a47e185ea0b7c85f868107cb1e048b142f582f6002c7888f5900b205d489b8033271602643eb870305be42fc17a839107864c4483383e485eb0bd43f0880503da053c09c817b00163c447ac805902ea44dc019938b01321f5c38182df217e05343028603032e01f48a4868922e34bec11f4805829e06f43f0c1e705eb49340a6417b9eb2002c7889381029a002c7888175226e13748b1868b09b2452426a92f30ada13bc7e582df217e3d6402c82f50fae4d9482a81a102f60e549cd42f582ea44dc0058f1109b2452426e916309de3f2c0198f5900b21f820bac14f05be42fc0058f111eb20164737805102ea15a495e856522c6201484b803105ea4f7c04c84d51e7d0bd632a80310d0201643ec87d724521c0c3d7821726624c441a3844305e60bd44268829059120160a78565239915a60a782df217e002c788826304ce09ac84b911b2796458a0bac14f00a2201416f90bf00163c440ba91631eb209ac26a9289260a233c2b446218c764e3a2b4c2df217e1a040058f1104d6053c35286550ca2425c108d16f0ad247320bad2bd029f0b7c85f800b1e223d6402c8f91005e4bfc88d826703560844080809502ea3f2c0a7868907cb1a048a484ef22c5053e7ac800b1e22016416f90bf1f2200bc97f911b04ce06ac1088101012a1f643fc83e522c618840a791368fbb012c116414f80163c440d5802f26da154c1b1814e8c430b7c85f800b1e224bfc88d82671f2200bc7ac80590356084408080950fae1c0c87583e522c64c443ec92290c424f5c84b43e585be42fc97f911b00163c447ac80591f2200bc13381ab0422040404a87d70e064c4487587d924523d0c84b83e5226e18868ad867500a6002c788802f00b206ac08080950fba48dc3ec87f90fca049c79c80c101ae0aec8b884bd079648821f2c2df217e002c78892ff2236099c7c8802f1eb201640d582110202025498288cf274905d63eb936502e908460058f111eb24e048758f910422188423b800b1e224bfc88d81ab05be42fc133802f1eb2016404a87dd260a48dc467923f212e45c489b83e506b20d8c8b7867304560a2c8b18681274b1374976517180a645c47b6523f8fba48dc0058f1103560d7c1f252218a96053a8b8c35907c921ae2438438842318847c8800b1e224bfc88d81ab05be42fc133802f1eb2016415d844b21d64f7c04a87d92452084484b82d703b118868ad886b0c423e440058f1125fe446c0d582df217e099c0178f5900b243ac8b8809b11f21f6417887e524520cfc15d8211212e0b5c79c80c10206035a108c35f042145c68758f9110d619340058f1125fe446c16f90bf04ce00bc7ac814d09aa45c48b1868b278e1ac43ec87d7051648a4381909724420d7c178923ea2e3135432686530caa194489b909722e245ba435cf9100163c4497f911b03560b7c85f8267005e3d6402c886b27020252435c2df217e4f848b186811f22002c78892ff223606ac133802f1eb201643eb93050e06233c4358fcb274a23cc8a453a5829a1a5403e93a50d494f868ad90eb1f22002c78892ff22360b7c85f8267005e3d649e387d90fae48a438193e105e248829e3c00b1e2201649c093c6a4430b7c85f800b1e22099c7ac8059047e08ec344839522923f2c2759220a7c30d0419f828b0576497484b52ffa5fe3e429c5d3df1eb14bfe0058f111eb24e049c5916321d60b7c85f868100163c44135802f1eb2016497f8099260a233c97691370d4a193432a8651212e45bc029919c98bf19d462f52ff80163c440178059029a135426d915b22921a5440d92f31f9615b409a819d012a1f5c9b292fea7bf002c9c08f1085bf0b7c87553dd8c0607b29ecc4390e2b1c541ab53d7a78a4db29ddc67500a61ee29c1c2590e8a23a29b9d1ff00163c4401692a90fca08ac15d80d6a553193433a8673255244da9a1c04f0ce60e0c1175339913a15e2941c04d096d4a062719280a4a3194401791ef835623ca8e6c67500a612f28d1c46323990f8e0648f3a85bf0f8c16f44cf8d820ae21f1c14d061a1a5c9b4814d061a1a5c12f8259001a095c0058f111ce20f8c8b1827304e2446c84b83ad07524e0a1f1c25f00163c440a68e712716446c1369097045a) (q (ReplayFast.packedGroup 6 0x20d620383370179201607c831e8ff31a4412b47e5907222323f0c8a3122d1f5e42989088f7f142c2ec4583920e21fc28b4575895614422b8c0e703bd13e617282b30da913ae32086d487c3118c1f39180861f013c11442f5848a0c6215fc6690455084611582290c5e003412c41758bd6077a0a7c07d243d053623183f10921052e3348045045904ce9e2836107c1035e0ea85d880134bac00440d380ea464a005c689047d00260a7814d00163c44004805700b6017402f8fcb217e493c8a4400980120bd48a440c382760d5a004d16300163c4433f84db001200cc01791371f22035c8b1867f00163c4426d8009006644dc0178f910266130c06990971192233c38182bf018504ce0058f1122c6136c33f8871119e035e069909722c605d4965821081871f848ad400981a6425c061800909d642fa004d16300163c4426d80d3212e0c3c3eb80090e06030c0ba88af01ae446a004d1630cfe002c78884db01a6425c18787d724c6130c7e587030ae242fc99887d90fca1fe43ed880f260a233c15f80092236030c06bc28721d500260ba8703217e419c1c8814f00ea002c788916309b619fc0699097018603b40a68e7107924b2c151916f266619cc79c813303c6415408480091f22013c1c18231059a0b549ec400988ba07e41e5814b0012465c06b4133829e01d40618175003e00440998139265a3e4419984f9046115c60699097018613ae13b90ea857f15b406990970186002c78884eb0b063f2c15f82790ae90afe069909700160afc0618175217e0a8c8338391247a15c22c1c0c302ea002c78881a502e2446c8338279217d13ae0ba814f00ee01d485f8fcb02e2419a187c17500163c4404d90eb057f4f4c06140d3a2c605d40a780ed029a1b840058f111cde00c417a914900be136c15f8077217e034c187809a81a7195401887d90fae48a438187af042e4cc422182a901a50c3e0a7807526fa3f2a15fc00b1e22458c17a914909b619fc02f803102ea053c2758f39061e42fc15f881110321c0c931930520ce130c1f280990ada06640b8810125aa3f2a187c00b1e2205d426d90eb0062030c13f911b061e4efc1f2430f8caa05d418744eb829e4cdc0a643e58136001404e42f5829e053403c82f4857f458c0058f11006205d43d782bd057e195410b814d029e03b43708e6f00ba034c411930510e5034e340805d26621efc98840c382ea053c076814d0dc2002c7888e6f05be42fc02e80c3212e00c406983e500f2160c04c87d90fae48a4381880521d64d1c79c84eb22c61a0432a87af26624c4410b82bf057a1efe1a3845d0f7d13ae0a6814f07ca0dc4275915a900b0534402814e8b0705340a78583100b0c4c8754583829e0f94080807900163c4407f80c527723ce21f2c58300163c440619097006205d441a881124ba0aec4028101029a0f940a74835900a04048a4814d029e0b7c85f868900163c4402e81750e0608fc178915b0e0211d430287ab0c3a14d2402d1490b0605340a782df217e1a24069800b1e22030c84b803100ba05d407686e11cde02643ec87d724521c0c92e821720ce08fc221834708ba0aa43dfc423106a0bfa2c1c0c3212e19548b1865f26d915a62fe87aa8a13040429943e5a1d60c4c19e40d3829e05340058f1109aa0dc48a484db01a6458a1b8c0791121034e0a6868b0b05030e0a6800b1e22030c06984d51122452426d91630d1619a435840d381860534069914905eb1a54448859f2415034e17a80d307c90bd60058f1105ea3e4401780d322c619a40a6814f05be42fc02e8175223606ac04d87d90ff20dc40088133045e13e61ac814a86e305340a782df217e1a240058f1100ba0bd47c8802f02ea446c0d5809b0fae498c261856d0e06419c1c887d923fe15a406991630186065c1b8913707024db21b8c66900a60dc21c0c55325750dc627c924085eb034c8b18669029a1a2c061800b1e22053c16f90bf00ba05d402793cb045e446c2b4836f06fe04e417a87d727821efc04d42f5829a053c16f90bf0d12002c788805d02ea39c4381823f05e2078c9c9843881a7002c78881750a120dc40698f91009e4d0c1bc916f045e194417a40d386e214240a6814f05be42fc344849d00163c4402e8175005e026c3ec87d70e06498c11f84c305e2034c1bd916f0ca223ca069c5f700163c4401791ff2552030c0a6814f05be42fc07686e11cde08bc0078053009603fc89b8f390202194c90293730a76002406943718a1205340a782df217e1a24061800b1e2201740ba8e710ad220147c8802f01361f6498291ff0ff2233c95492cb22de2294329913700a608bc1ac838103c60dc21c0c00b1e2200bc1c08133029522960ba800b1e2214242b488051f2200bc4794371801e032c1b8822e900b030c0ba814f00163c449a1813922de194447987bf806600b489b8f39018a0e02284c00b1e2214242bad3bf223514260058f110a120de49de8f908a1306649be8fcb0a1215c69ed8f908a13030c0058f11029a053c16f90bf00ba05d40278139045e193440e40c380163c440a780751f964dd4061915a85eb19d489b8173806623ca061c00b1e22053c03c914905ea458c26d814d05be42fc344849d00ea3f2c02e817501da1b8473787e11046419c061809d0fb21f5c93184c30aea15c40b980d3226e13d407b8abe81a7) (ReplayFast.packedGroup 6 0x192a429c0d5059120be429882ea64b0d3499254c98bca346aa63c45103b9531610c82a4a98711848c353a384f24e8aa2bc44128ad4d463309350a8df1cbca3754c18ce212d2a55c4611f21527623394aaa92b17c48db54638ca2518aa2cc65f292950ce2229432a86f17eca1b524188a249021f2c02d07c948fe227923ea69f04849a743ab827e0eaa09bc1cf026d1f060e787c08997067c26548a388be228a0bec07702f94f7e039949ca3670a0c8d9400b80d6002a9cfc67328b10e062f2939e807b00f41c053ab888e4f7a2b8c4530ae13c462f68f10a50301449405207850e4eaa458c07d240d01a603488b0a97f119c9675259a38649621b9c44d090504ee1b9813a80c3014c030414b8522052a47ec07f11f93db60298f6ca97b119ca1c54bb8bbe183a999c5f5266552e60ee81df018a4832a5bc16703c151be1a6816928dd4b0612292c0914717e445154b58bfa11bc3d5474f869e1d3aa59c0e727f952c62e681e0a95f11b41a6818707d646b63a983c08b7f0d342278745235a0e121cdd1890f3a1e642df839b109952b61e88480a9570cd424948098c1a20243cd42f588d60bd2a54c45b230d529e30284750f55171628385e30b8952960c394a388da0ef28c9c433084e0864173474f86360c7c06291928e931d3c3a451fd88ea47f2a50c071050202da1d3c04505124fe21d2c3a708320e927eccfd903d550f62fb853b287a15eaa4fc0310e2b1954479413b82761c52998c05d26615276276947ea93700fc3309204a93301bc09c81b9032d525e34a86faa92b0d9410b54698cda51a2a49c287071152461ca8240a3e3198401f91f0a517007494551f1a4ca47c492e5307a6c606ac9838818a6c719849b1417990224d940bc548f8ca64992a46c4e12351522e2708064a41348243c854878096521a9cec05327f121a6434939ca91306e405954878cde0b8c11654858d261bfa9fcc2d927f14676339919ca9071e041c454818cd20a2c358481390263d0aa3fc125008202da93ed27d24b951f61318098a8f709940015479905a216aa3bc50d109d51d631a86430db146ce34891b2a8e71d5c1e05433829250caa38c1ab06be2db2a37c3ed0711512e027944aa8db15b4a33546b8d161bea976d305119e4bb2a34c4f50ac612d2a33c05f0985519635d9284a8c719f435254618cda13d425c545f86c20e5c504545d8c721b72184c3090c5922462748890a8b7143c26e9264a6b715b41c8805b033a4d6a273c58b0781139627384e5053d4eee34e807f277551661bd822aa8af17848e28790a8ab115c1cf945388fa210c42c54518f121afc2ec544f8bda033406285d90856077aa26c18f032600a2a25c383285151262ef8516a88f023408a5437855203c4a1b544588da180c0ca81eaa88717c42fa8cfca88311b40c381e6a87f180c0c481e8a87b1494a1dc7cf114150e6301818903d550de23086f5233d50d6236819103cd0b2e3f988be858f0b2c20a82c69dff44ac77f84d9227950ce2f287270f2649cc8dc45838bce160c9ef54318ed20f0aa17c15d071550b621f93e0a8573af4849826b20d5458e2ef9162a85319cc11843218ea218043d5431d864210bc18e542782be4daa9fec45127f947462ef916f23a1509629d884ea8471fdc3c854218d9e4f3aa0fc5fd0f6211cc3d6541d8bd646c2a0dc9130f35506637a82fea2f745ec3cd54178dea466c3cf541581a20762a09c2a911b950463938366a3cf11948f3540f88161ed4248540d88ca502e20593e2a81311241fe8490a80f01dc12a5405846a0bea9e0d3c11209500e1ad884ca8031b847ca51818dd646029ffc465065e123a9fec15d03b14fee365890ca7f319bc11653f785fe1f9429353f58bce1e429f9c0d127cd4fc61ff8490a7df01ec12a53ed8a5e45729f5c66f04554fa622693e7828a07629f2c45f25514f8e226849091030aa447f8907106620b446d82fb058a0994384483f90660bfa2e1c367107620fc42688810b8615629f0c2a905914f7e36985e70f254f6e36693cea7b3179c8e853d788f610641b353d3828a155a28bc5070a2d4f3e22d93cb8dd617ec48653c7a77a23fa9e0c8930ab14efe23d8855277b462495453b984a24b029dac7c511514ece22d879aa55317ec954532188c64c829d2d163122d4e7e22287270f1d45263f0857c8b7b243438585bd229223629cdc52f02614e4e3768f94a71f047406740df81ca037a9c5c3d708f54e068c492a881bf037c014537d8666086414d5375869a0e223fbc7f712114dce8e1878ea6db11ec99bc7d50f214cce375890ca5ff1e443eb8510a5f70d1c7acc4451eb21e3a975c69704ad494e22992528a87150c0a152bb84c64282954c6eb0f39494e2f58570a49f102c247524d8cde08ba920c15d071148fe10c8386914b112c19388a4874308d41d0522181ce07628f2c5070a4d465e0b18388a32701dc01451878dda2432275c63309d502f620580bca303461c3ce4845906e21128b7c90922c7225c304515b8f66124a486c90d0f39452643d8516a26f118c1f9848ea23717fc8d350eba5b60b1285fc46307e61242439c47110e5425e34c92f2a0ab222c2914fcb8bf6141c79c4f918dea1e727acd1e506cd3ce63ce888b0a4d3c460b481dc9ce3214c48b4e6f91261552481c32f114b119424948a38e7a1e6a439c0f9259d))) (q (ReplayFast.packedGroup 6 0x42e4aa5921103dd552e07e954aa17308940b0838a9f8f42e47e38395222555ae9ec87d710a555a614e80710549559e07691fcaacb557c9fe556381d200a2ab0c71110d1557e0f680c52a25557603d8258aab318148d355578196544aaaac15702ca00a2429c5e70da6214aa37d44d03d5035ea3780d72a654da60cb81ea8a9f235403b92ee855b18bc9b440d7a8de0ab4a9880d70a9e55542d394f6aa5f01ec0f754f7888253dc48587d32466302ca6f8c82a9ef4fd462094f72a5d55563d287a12aaa1104370951b08fe215490088572316555c9fa8859010e167c2d79559068208641c58145088254e4a748cd32aa2556e0b881b0aab31104a8d847f10ae462c9fa95511ff1555e38e872f0f1e16dc2d985e5191203c42935555869a0f041df869700f609643b9923eaaa70acc21c5551888253a4aa7c3d319a5153e2d794a70ea6153a06bc0d72a6651baaa6c43308524c4aaa5c0fb005155260a980288e3707ac8de819686a30d4438d40d7a8de0ab4a9880d6aa8f0c5c977486990d200f2aa2c02f2a8706ac13988f2aa830e1c1c4804f045954fe4f089e50c9554f661283d316a9035e37080d708823e5462086cd231e17942d38d0caa771b346205211a4222a8419144bb8ea212eaa9cd3f51a21035e06b9533899a1da4a7d54ad888228e454189bb27ea1f54a5647a3869e00a2355c31303d912ce51c83d11375035e37b86f90dc2113c23984410f0a53fc3d184b30d861b54319866b044e0e1c1c5859f0b4e0d3c2a480d703be176c8c740d787c6035a259c6e12a6612cc355953689670abc22789012a6e0d441a782270e5a0bb4259838b07c6167c2a480d6aa6f113c48091cb06a2192aa9ac5e51a1954ce2208f95150554c6156836d28dd1f463e8885caa5f34349ec8c44aa5b0c6ca92831eaa570ad4191552383ba548c0ef5313a3964c4c21c55298c0a07ac1d99238aa4f03c4633551b88b2546aa92c07711d1548e02480eaaa43077c0ee804925653d067a08be118e63304a03951f846a3f9aa8ec5db0f21546e22b8c668e6303148e0467786a210e2259c4b30e6219daa8cd4d7071953d622794f4aa2f01ec46a5515856203faa89c1eb03da01d407f547ba8f642d2a84c44f06d646922a7c60508ea529c0f581ed0ea201d42a754e3803e065a1b6d4e306da30c436686db2a1154468d08216aa13100c1a1900286db538ca848403080a0fb45f08b8d198202341b69510aa13538ca845511868231cc11a950f9d3a542c7f3436d8f0a11cc480836d089e14d40ec82dd1ffd543676c90a32a1701c412a550999e2540629a86cb2079538ea71877f2a01541e3709238aa0b1e142399505089e07841b68900aa0b0344a74944717e5540620195010806534c22786c308820f24240885723161e442ed878508e624041b6900b05ba0782a81c53521c954061a1900aa9ff14d482254f585ce53c61b58438a9c711041e48403080a538c1a1848110ae462ca7884410902215c8c594f4a9fb1b84a7dc60508ea48e2a7cc6cd200553de2f286cd0f2153d69fa8c4117e61b3404687911db2176c2f292e508a23434a79c16903c153c62028b550d9a1e442f285a71745538e20184410792120442b885b23161fbca7183410efe402aa77c37905d153b68c594eb88824fd2a74d3f51739538e9fa8cb2a9731be43254cb3855e11cc227840508061e145ce8bf3011a0454068890106d60bb2156c2ad28dd23462f694b890a7035428b47e98ef6529a309c6d310a50ab665194e318b248cc42b918b1966328ca718c59055a16bc5ba42ad888248cc42b918b27ea216c46d87ef10aa20cc15d845909aa1bbc07886130e160bfc08881130602193c156808d01121a0406d86a50fd22342a71d4e3194532ce60b86cd1946110465954e3995e110436593f5120e242c46d87d308fe115c64d86050ea6538a8e2c4572389539e3e9847c99671e442f285a719655396377870aa9c7020ca70c6e10e15536607692eea9a70d0480554cb8ea6529aa37ccb929b251bca658cff0f6e4e44a6986daa9b35364a3754df88824f6446e890b0836536e3e9847ea9b333fc3db94db0b9a1104a6c847f29a3215c8c593f51a29532e2ed8cff0882534442b918b29955376416942ca9b3116422b8c910e8a3382a6ac471064553461e484808f8f012c3e34f1188a23c42a66c6cb231a4fd636593f4a8df33fc22087b7299a5344361939129a616bc5d5946f19c245d442b918b0f2217942d38d1aa8df11443618441069a51bc1c38d1b0cde179436b87910f121af448584390fa6115423f54d399fe16bc5d594d519c20f4c80e54c987ba12029c8c441153e2a6c396872b2992242c3e9923308fe324422a845719c20d3412987890d7a4e42129c64b0e9a094c1df54d1a9a2534ca6c94db989a1b3482b54d999fe40741e983dd19c22ff41a6923ea9af10cc17654d599fe0d3491f8bfd07ba38a486787450681534e2d78baaa9a333fc220871d0e5e1cb4a648d1b120a241c48585e5112620b43e9923308fe1204648841b08aa115c670834d29a206540c38d1d175646e41ee814517fa11440f0838501a208644698c4ca9a30d3454f8a9b25820f043a687890e8a2cd462694cf8d9a43b2a66ccff0792120442b918b0b4e346c67f84410bca532e3c886cb1a29532638e872f29921e3a3a6c74d0eaa) (q (ReplayFast.packedGroup 6 0x33fc37687b70332296c52b82bb06b233042578799042616842d78cfb19d21cf4045909d22d21c548a645bf86621e142a785bf069a092c0a994e88613237c140828301220cc4639821904be113cab18cff0f6e1bb4184834d049a554c37e905a861331cc67f86ed171a296c52b844f05760d6466084af0f32084c0478ce90b3e33ec39e81711f9e01ecad742139e163c547608efd1e2e195434b86fd0cfe1ce410986b306111e66639846104661cd43cc8915106e56e2ab1c33114b2297413a854e9f5b0d343a983be91bf02441988a5914ba09d419888df0f2a02447d4cc730dda1edcacc48df81220cc40808cff2aca0244198821919fe18140f6844f03d603b403a8c73171a3ea4ad092390dc23eb404881130fe6237c38595518d9633c2a9bc77105413eb6040808f05421abc6744fa98662529c3a88cfb198208645c681712a6e086412f844f05760d6414b8fa92b463f1a7d4cfad04723ea27e3c06f032d3ea6266810123fa3f247d4806d0caa084c91488cb0d4a135405a8fc7001e4d3aa9bc76d054154d63f78112aa3b210c1d2550580f6243aa74c44f087255d40b09290a9a7089436a82e6900f1d0440353918022065a995c07111d14aae12a940724b701ec0f352238662460a8ebc7872a6d32ce8e080e12ac5209e1988467230509d61a6923f089e56043958274902b0a9414e874f80e24aaa37cc071265509d6aa9864b0e9a09341df409188ee024206dc4730df10246abc80db0806036c1e481011e920d6406b8091088202ec240885710b6462c3f794e92b0a023413a87b71d6109d69fa8cb32a0a1b0ca8e40db82023d241ac80d701220abc22780db04320c9417391c101d2496c33186d50f12190c32286bb0e9e240491f84732721036e0488f4901b6242c3e982750901036e7a4809101b609d6ad695cb0e8a535c3c28a9a81b73d24080835901ae02ec22094e92b4a5612048c0db080602443ca87b72b11036e220809108b611fc42b918b10aa46243ca87b7089e0404a69821901b60d3491f83850e3a05a43c785b30bca1e743768c8881b704047a484410122116c23f885723161e543db94d329d2475c10c844108b611fc42d87ef10ae462c42a918905760d64840827501b6023c7c88c7a81b7433c12f8eed052e445c32a8213102a1f9c9fa8115022600dc06080da84eb420412f84d50d5e09d41509117095e19548849223042509d626a90cf04be0a5c1409117216219543409231042502462278f4906b2040406b8091043209d41a683e9247e0e140a281690882209c482890b010e1f4c919847f16ca324463d8455011e1d4cac181ae84eb3d24220951b04ea11fc42b918b23af4fd4aa842758122100ca8d844108f221640438857231602440808f4906b2035ca748275011e4fd4680427584ea53a2413c71d104d09d610c82750e3a1cbc413c78f27ea54d213ad5cd071502460808f4906b2035c05d834104ea0f24ad6834d2b0202441ee95b317d502461a6810101762d045d58b9508de1d4c04886a329f60efc76b86970d6109d6080834104ea0fb47fc42758902216c4138857231604047a4835901ae02ec1a0844104ea475cac255cd828a06da13acb6516822e045ca823501221a8c13a55cb93160f744dd55c981d20b92ae3c16d03dd56e637a95b8ab8b1d5cae1c195078157060b681eaab7f47042198384a9e717b4a7955bd90aa46247c855bb811a023c5f555b981e20c02a6bc34d2b021d143c394d6ab6f115c1e9847cab6b210441981ed03d603b40b682f985f2107c1cf55b3811e3a72ad8c043070956bead18196ab5b56b41ee83d317ad56b65c083d1168156ae04680911729239e4738728ab5311cc302886103d607b40cb95a7862612eaad2c08d1d3d153e30284750a9d568e1a78139070956863a8875f032e0d3c1c342ff81da0bfaacfc4410f1d56763ad9238ab3717e4a5555998e02416aacbc42d2abd535e1a6874508d61e2412941638e5e058c1c55211889e535c1c251af88e655b420292110e5a42e48d7521188e6484437cc6f90dee54daacac72d04420e2aac9c21f0709564610f838aab1f11cc37c831b0d3653eaac6c5352021562e370873529f53d262028f48ab130404a694f918bf63e42ab7cdcb2395559623a86052ac953460e181eaa95b09141df4f49a95a11047a4845b08fe215c8c58101088255ba7a4c10106b2035ca5694d12b12040429b8f49043e50bc3b99044ab1304041ac80d7295a0d0c08092ef8a6e3ffa8d7d54b25dd3d26228847127fa46bc9598f488e9f10b4219874eab0f08243d15585a7ea2fcaa56d57929595336227847127fa46bc07080e90b8e1734430956d005152b6a68844106b2040406b94ad1a121edc29c8d1521ca533419286a317f952b6080835901ae14e47ff878529a21d1419294ad0f0a113c23991cb0c0a1aac908558382da0f02a68d4d12af311048be54d1aaf2110464894d12465554e3c49552ab03113c113872d070d55be22893fd235e171c2ed878f0e3a4904a17842d2add0e6e1cd82fa8fa31f440895091830a4242abfc20b0e3a0e2aabec06d016d55ee36682a9058955e623a860502025592abbc4c12059536623a94d8aaeb113c21c8385044a4a42ab9c17f0a8555c68c58790aadf07b402592b2aadb0d3c480521188ea1e14480834f055e181426694fb0ebe) (ReplayFast.packedGroup 6 0x5b40d84fa981c20b74ab480289e834f3c5d54f398c0a46ea37cc68b0df1044607881108b7b118437685bc996731cc0788f4086db0db483992bb1dad0db61b6826b04e2418a550c5fb1e711d2e97590a68d570404ac645458a6a3ffa1b6ceb504ca3b0a1a8c63d0c861bea13ac4670921024634b86fc8117022c2388090844f174407080ce8123022c23a8091044e3ea467f422788ce022a06dc5450e961cac1a8408b8116036c1b682272a8e547a113c36d07da0db411380db01160abc13a86972a2a1bea13ad2ab012233fc95580910116089c157831f1982117c13a436da556024404580db044e0db43c28a5914ba5424480824719650db6955809114b2297404594d7044e022c15792ab012233fc660845f04ea0c7c3db80db14b229741b68be1219e53341ea8b8c86db1a5c52c8a5d055e113c10c824705ce1aec659958123ad09d695580910dd646ba113c0db01160c34113951f0116089c06d830b04ea0ebc3a283098ba607ba13ad2ab012233fc1138cc108be1bac184422781b6022c185830d064a089c8fe8aa129f5089e04892ab0116036c52c8a5d29ae1edc67f832517c20c340808cc10dd6457c88f853707aa16bc5c640db81160abc355831923c209d404892ab14b22974227810101fa5454a6987852b1e0db406d956d29ea48646748537044e198c336954b05ca010414f8eff0d462f82a69ca5d14b2478415783190dc233fc37d91af0d26534c22f954b19820d3c0c683c68d57022c13a950f0c0a1aaca8fc4cd0ed653eaa87c091255609d467f87b72a3e1b84184845f07da3302184c0912556022c1928be1055e113c2fd92a9121a245436187ef080a2e34046811501a23f3c176427581160abc184831923c202449558a5914ba113c07e80fb2a1e1e1406d956d044e552c17382e5009219ac13a550f81224aac52e8a5901160c248f082af06321b8467f91dd235e117c660834d077e1a4ca8751af8bf603b479c850719e1295e7fb839720390c268d780912556022c1928be1089e0404a92834d03021d14a52830914ae36b2a92d2ab01223304045832517c2296452e94cd171a0f5480e551f8dd6416a8d7d2ab0122022c3db8fad0f0a55b452c8a5d0f0a46bcad455158f121aeca7a550f8e8a1e1c3c4864aa3af475c9425509855e1e14ac787452706549403d91fca9a718e4317844f29a553a626b8ef8a5570ffc3e1808a83030d341de408b8302022c20183ed2555022e04894e918e60604045950907da547c6605509812253a45f08403030132ce219834f196553a61ff8180a96307ac03a81eca5df113c0b280e903b1496e059879900860762925c8ff2312228a8a6d2b503cd1e6602080b28e9f34dc6ff82731c0d1cc613793508df31a3491c40a9872602a213ac44f07160e2411287a28303024404587990302113c048848f14b2297413a41818f3208640c086f9054a1a4490a807724b51be6227848f0f32060452c8a5d020201c437c873103ce4ad4a8a91c08e631d3c10c844f2b463f1c301873103d91d3e10c844f00860104adf4731a89a4a4439846f98302113c24786f90e9e3304639854f287233fc67d873d0dea41623ccc181089e123c52e810117c236ac7fc8799069a10e48a6924aa5bf01dca1a514d9ff21e641a6807b04b21a44800826f04e63f4c74e822525be0c223ccc23304ae543c348827320010606227848f18e61e640c0509d808202d23ccc219053a040435792ee8303113c2478a5d02022f84a8f8dab1ff23f9c6608267069a0ef474e806f06120604a74408b81161e641f6827f25551e6604583ed0f313f3e227950905ae0de4a584799a13a3f3c045809107fe31cc6608235020210145c6808d1d361ce40df806f001e00443cc8196a13b100c0454fcf811602441ff8be08e2b38a4734826f1bc9022e0458715213a3f3c080834d229a492e1e081e722d31a6c03b8258a29b0d34227818703220c2492592e3059a10e46988dad04e636f27e7cbbd1f9e2ff430281eb03da0eec16f94fa9f9f11847e7509d8e2a022c955506d80da4ad252bc8df059a10e469882671b4d237e46f826d04ce3f4246fce9b04c23a6238ac71511be113c248844f069a554c1df8fad2b021d543af86fd070e080c166874d08722a7c50086ed1b89237e38a88df297a502452b909d19ba1ecc6338ce10dda17e4a5589150fde1c04a93906d202e099c089509da13a52f464694090f663244451891511b6453438086eb202d453664887010dd61c341348ff2a13b08d4a0487b320db1c043778ff294af022c38a88df17ae2ef422e906d2811237e045810114ae2d945de8c67011a0f5446f8e9ea1130d3c7e34a578e2a113c52b8491211242745c0808d1d363a7c134877b1d4d427611a8e9b1fd209cc3bd8feea1131c54227849101162f5c22e906d8f662ff47e7cbf31e2f1bb417fc6cb121a3e5438585ef082a235c0f6883305fd0bce1b78438815311741cb82f301513b3699f92a694af022c08088df8e720c24037834f0166065c00787998c06544a39cc1e700da422238ac08b02020d02184c44f00de0c2405946b3a1623b34136906c8b7f56e48cc8f9086130894ad84213846a0f54762408b91be0a041418091066231cc52e821904be113c08083090b7e33fc3db86ed01160d34125824d070a554c0a986fd1cf653a2045c09118e6))))) (q (q (q (ReplayFast.packedGroup 6 0x11ac8f05455868e5152b07c4710c7e191437d95dca70b4e1414d545587965152b06c63f0c8a1beab05c7270bca05247ac55d58bf25752b04d44519f5581e21e917cac0b11149fa5603814e0a92b00c203040a0a72affc70121dd493e233924eabfb1bac3778c90abf718bc37e51cf88ce473aafcc1711d8957de22b845b19c11fc63f88480abe71cd4af6c3f7077d57ae26a8536abd3133418992f4ab3b11bcace55a98d1e192aac6c53b0aad46be23691aeaaef11642308cfeaa9f0404204833ca2d345a4633845f192154f635782a2aa5754ac17a47ab88de1d4c3d987aaaa5710cc96044cf8796338218ac315099d4a7e36693ca9d8b117c39e929f11452146428890b0f190c06a2081871d8a529217ec30108360bf2a88c66905d1514ea2988aca97341bc9f590c8a95f09c488b44f780a613daa49c06d01fd4e469c88c9b07ae33029c8c3cd07a2328a9aec011003202ca963c04b00920e12961ccc12bce33fa844c45b2551405ea49838c8def1bdca5c4f49852a4e440754eab832247f2659c655042d0b2621f82c886130e240278386860f010c14d4295802e0034075418180825282045ccb30202022c0c082952a3e4bd4189854483030ffc04540d788e24b1a045ccb306b204040c08309060e1e5497a808b01ae14dc7ff847106163eb2045c309196611c4183860503d6063497a8181295e022c1a693b90202297452c954b2b260d0ca884307811606046598309069a4ee423881010f6e54546e58343258206342289593239610e415a83070052416c3f9c6eb153d0c260c08cb308e21fcc3c2860525ea21840f58eab1e9211441848305062610e425d834f032d3d260c087f30f2a32cc238860503d63aac0458359020230c4a9e80d70a6e4042755ccb308e20404a1c8f490b5e33ec6748537029e55da3f9c1810f6e40743f98eab2bd63382755c08b2a7a111c8be95e919811fce0458cb308e250e47a48cfb1862330467f87558bf2117c37586cd12190c260c08ff92ad633c4aa78b9c830332cc2388449091e1fcc1a681810f0a4d7497a4181811632cc2248471091e0cac3f9834d24f6563418493b909223aacaf68181077e06343af87552a8256a437d86350c6e552ca954eab996611c41a6927b2772022c08089e513c2574c62682530dd655041c4838723ba013c0598eaa8fe71124659847109221ecc2248cb308e2123c19595f3202e42245d58bfd0fe63452844d5f3202e111c2248cb308e2123c195810121123c4436695f5258602341ea8e9f258f496c07e92c6a5874b0c5fb55f5a5863362963c06f03cd42267888447258e2e8a80bccb3089211c4247832b01162d546128bb72ba631341ea8e9f0dd636b480b8313060e07b40f384390c064222af9c449196611c4248808b020257c68d895efa7fa171c0f692b30ee64c8aaedd5db008a0e12a88ccb301160404228925b24f6563474e9511200557b618186cd1b81544636695d2852b32cc178808b06b204043db9515068609fc14a8293050e097c7fb904f1d623f94998865500625442af5ccff07a62eaaad6d5ad19822e341ea8be0abbf1b6c82b552baa5600a2184c46b030e5294185830906055636aef958cabd3022c61886cd2bcf117c9e547f381aa214c44187f3288d579622b8478a77306449dc55e38f6e433aaf0d56b19e1577e33586d6abbb081c102831a9e5f432483782c11e5d576e1c295c30459576633786d6abab1cf43cf4253869a1cb43958252a4f71e2493d55cd832206340145531a59201ec18c46778f0e19da991c04900960e2a964c31f06321a5c4744cb3a5920fb4ae6808b2592040499195cd2baa32cc3ca92c906b2100ca9855d79d4e3a6c1328e98ab7711d4aaf55ab801a03faa98c1012b563a74a9880baab570404a9895ab2b762d02aeac10101165734a9244cf8196133aae9cb55011a2edaae8cb81011a2f5a39cc73900de1e62659d2c9011604047a48401067232caae6c3ff2591571e07695c6aacf05b4ab3559388a20594ac9553daa7a30c2accc43f08fd53de2f185bca5934b2404595991e22573415488dd29ee33c2ae6c08b18621104919885723164fd4620559981163c4496494f718e54b2696487b32b314b26acc87b725925424ae655cf8dda39aaae6c467011631342308f1718814b26788808b181632449648c88a587179496155c588da5712adfca7f150600a28a4c5f90e7a228c29d817122911f76ae187dd070956ce9ec92db2b115666acc958f011656fc7a48101067e1334a5386932b66433ca65953cab870e143398388ab7f5664045958f02021334a538693067e30c4ad9d33f299d56c636d9002ab5f11b41df55a988a205941c5804b03b1569603e8196ab43111c1648793a5b61e4a912c34d24495666045958f02025492ac8d1d71a29563e2288274ab1b0e1c3379540a82f17eca0b558981aa1b4c1635585a48210b4a0455838b821442abac2a923ad1ab635682a0a5574aac3c8439b88c220cc1cd556982c256429dac45b08fd08de11c82372769558e3d994caaa8f01b405955278faa11faa92c33f2a2b1edc805550f869a570aa0cc4612831542607894d38dde1f2a95dc46703d94aae2d9879ca3af111c9d592db0c2546be301819503dd45a622e846119c141ce47f91892b353b2613790a09d8b45a41e04eb39d8a3acc1378ec8a0c7) (q (ReplayFast.packedGroup 6 0xaa4ad055498c6e191436e4183869e060aa2ec62f28b9546675284dd204153c60249548a613081414d50ab9faa0b0480a466d8cda12d202ac16100a941ee2878c34a0d301cc02280b69d770dd4a784eb78f0a0d349844eb39d76419475b826504e23aca832cebb04e609a47594eb79d6e09ac8324ebb9d7641a4130826d1d6541a685582631dc93aee83d906904ce3aea850c44f009a0144a8c4ec3aaee427c85082731d8555deabb8ed704d23b3aabbc26b04ce431aaa7c4510f47472c3d18438aa4f1f5424054e38882549cacf54cb8b92050aa42c3dd07a62af2a29c8970c211f463e88480a82317c42bc540d802e538a2c1c6d3088e160a9c8c1f312ed4d762f6857090574f8441594aaa49b0bac027924c9e633cc49865335a9564c1e8ea93f4a58747543c84f17a5c20c3c0ec4ecd80664c1a422c5ed03bd0fee1f783fb06ad20ee1fb8245000e0bd239cd39117ae2f241e58be084eb09d4b2446ad8806565216ec21b2b9109d616e810104ea3c5c13a82dd099a1b8423a86050f0a040439c91a7107607acaf4854f08a63b3442286aca56303a494fc15b03b12116541963914b91ab6af484750c0a07ac97a84cd294e1ab442283b68e730b7423a86050f0a1ce4a5881eb1d9a3cce23a94cb0642065a766c453027e04e499a81d88e7309d416e810110750ede1db87388b7f115ca29427585ba529c266869308ea1814080844d04ea4bd4a5895e91e620fec2df8fcf1d993cc6a53844d04ea11d430281eb076652c497a84cd0f0a1ce421c8315266a0764190923c9cbb3cc476a4845a94e1334349860508ea52c497a844f04323b323a4cf3302123b8a356c40d08ea1e148e59553087239743a482cd014e1ab21d2c23505fa21141d2529d801e56aa8b4d35d1f8d3c5eaf483409cbb552ca42483babd20cfa39cc13f0e331c641ab45bfabd20cf216ec5bf2c9e040416e8cff03e211045d58739241e345468d85e70d963e543778c9108e250e429a8d1d0a0e17dc72e853b28451ce62df8c4d2ad6345216ed6570b7e3c5c452844d02022eac986827506622ff4046833117fa0f242338d150d96324422683f307fe33848b48cb9046a11141a382dd03be07642e385ed028a56d468d883b28210b7616e87392ca13c5e2df8c4d1e2e4a74ac882a9281a324294ec40b06e6346c38e87272b0a32e278bc5bf089a04045d5930d1e2e0cac06b8bfd011a594a78bc44d04ea553c98647f78bf603c4b1643a188be1cf4aea929d07411d2e21f93be8b7f4ac41e48f170e9616fc08085fb253e1fdc96195f51e6f03b4a20474ba5620f243a58f1788b611049df474b8b7e4ac40808c732aee1bb46788f1708da3cdc6398cc1081a0d045f090ef046a1d2aaded5bd08f54ac6958929f0b7e0404b1f84712bc61104b1084530a6a592472f91132396596425994cd27221bacb265659a8820c4c5985621864a5922af1d63f253e11c4a1c85bf19f659645f095e319821cf48ed86a30b5e33a2af1c6eb030e5104b2d95e321de0b7c85396210785596e375830b0626430c1e1911f2c4309a439a91da8fef11c4a1c8cfb14b2297490794cd19e214d467b8ca30bce141c72e853b0fee5882b2cd63f2562593c375929f064a040487790e50a6e02c476e81071ea60c5c27e82a2ac7f040438086eb0a6a457a958c5bf25624b0cb0ec45b2a764f2a9f5c8c111454b0e61886cd25854ac69f5929f020251048d380fb0b8e4ac42139522a5635104a529643062e4ac2afad2d318614fae2df8101067e58fa94fd61d1e6f593c2df929f2bea1b2c0808f370d96179cb2c91690dda4faab0ed64f0b7e4a7cafa86cb020211b4b0e8f378a6a4574b24845302020c9416e80d71e6e0424782561dac3a596663981f116c95876abb8f16abeb33c40f88b9ca53f593c2df95f518624a7c36686eb08361c2c3e588d9020a47e446955f583e24f6c5aa529fa53e30c2ae9c44107960e04ae8c7d524d54fae2de8f950e16041420a91948b7f57d49f588a50896119c249833107e645a42df95d107fe3162ae8c4671e2e0ffc65745bf888a5744ae985bf19061bac7ca45bf846a16faafad3eb089609d2af3c0d10b7946668cc82fcaba72ef49c98bf2aba3319c9c98cd2a7d7595c9f553e388ce4f8a9f5c44d04ea4fac1f995d107fe305aae8c6cd2bce111c3668c9b1e2257d29f5d61d089a09d41f98101089a4c3419e80d727d6574cb2953eb8d9a579c1ac8bd72ba2083478993eb1d8151be301946eacaf119ca05565580820732b29c1010db654ecb28c5351e01593e08094feac9b3e545f954b78bda114c07494b6ac97102c13a56498202540ab23c45f2ba9214622182bd06c20d6c42856458a6a000ab21d4a506165102b20c2f7214d0d9e21e8366ac7f1c0495846838d021a0c384563d86a658aab1dcc590796319ab1cc4411f2958de42a9635a3124222b19c4410f2158c602692b28e2f1a6438b562f913615ea211c2a90886108a986c44d261958b637a91e4ac570fdc9605629801e007c0b55627835646e2b12c7010d3d588e2cf8538ac4311149fa8cf086bb47e4211835d0589587e2dc87909bb745748ee8ddaac3b11342338409092154ee365953a87eb09141fa94a4ac3707040f554538796514ab0cc66f0da9585e1fb8ff8ac2b007c00c80feac271d4c91c43a3879e0e8ab08c325048a) (ReplayFast.packedGroup 6 0x1ccc10f821907061b746bf8df50356516c04d809d1aae016408092b31ad5354633984dd0ca61e242eb87870ba617341018d51094a192c38b86790d4a232c46791ff260a4d1447c854b07061cca6a8c7631c9523e66fd8d9300ba23ae0d5916a91cb35bc47584db2d9e097c47c8d5111ca37e43b98dfc91cb5ab43498dfb0cf219449658711119623946c78c5f09ea37c26c7c54b0aca1ca41b18d7e9aa312fcb5686a10d3e1d8c6fc86511be213d49ea8c5f1aae159401691ef1afd23e64758d6f2d5a0a3435082a32d9e35b473e86930b1e1d8cb56867904be10ac21a9171202e3db416c82d70666359c6a988f90332354247cc4db0dde23e26a9c02d005e354a6b3ce7724a2363a6a8c4db0a424a0496588c9119e4b549828d671aa206ac1f252818e0e39b28b8c4db027206f42b28c5f09ea395c72c85210ca235d403a881c9cfb35bc47584db00be12fcb568679051a1a8415196cf04be1e1434f9281289639f48b892caa8971dcc740528189b6017c3c288f10c9e1944a4887011cda0c947b6944b06b236340d588e091d735bc14686a105465b3c69a88eb0ee6353a475c06b2d5a0a3412f8d4b0ca25b5462f854b0aca34b41b192811a9a027c38888eaadab13d46a152818d264a026b7d6ad051a1a841518d6f1a825b4e34a9281ad8a35226b7d6cf051a1a8415184e1ad5a52442708def1c8a017432787071c8e1a4c72588f109aa317c2b285631b0e22f472444e1ad5a19d425187890bae174c2e682030e2e1a542708e790e0e0022270d6ad0d2a13847358df70c9e017447884d518be4a042b18d8f117a39da270c4ab0e0e5b2c72984e118be4a042b18d8d117a39b26adc4db00ba1e1446488cf0e06498c982823f09860bc42b687011c4614846b7807502424b549a3819907ca356a8b8c8c90e0645c2b67c28d2da60a8c70f96cf0f0a38a470e861d0f6e0cac38056d3851637fab68c6eb18f95b3e711870729223882b66c4dd0d49516e016864f28b54bc62879264a11700340278d8b21164bc2b65cdf11bda522c6f756c980ba23c2a48c78929215b1e3c48785292d5b163c487071a8e524616c95d8a2d713748b54da180ba12943c487870f0a080cb56864b0c9a5b14b6396c329223682b63c7870f0a5b1ab62c7870f0a5b14b63d6c31ccd5b163c3878509ba38ecb61c58b0eb95b0626d84dd1c5905ce3298172ad7f38f426c8d4ea50319d4940428d851a35b2b58c7b70f050a3614684d52d625ae62c6814ead630a34b5884d5008a4214b5c96bb2d7b390426b8e30ad77174c21896b6ad731354022867509715ade08f81ecad630a441448e06851b0a44144828d1c0d35b62e9843103d50a3612f827b05120a346b696b08b231a642c8875cad6b174c21881ec9adb1c0c6f48dff25f236646b68e15072e419c701935989e24d62b59c6f51c1935b63818dff25f236643818785078a163c0e08e030016419c17883910b1238342908d6d1c0a047c96a56b1851209ec148825f1192381c6f4868125963844352865326363802b57c7691cd15ab63c487870406128c33a864aad5719fc3408deead53390c71984d91a895a9e32986511c715a96038804504f602dab51d40d2a255a863659208ad3f194c26b92d8ad3b0d8c434569b891a0cea7e8d5d704e209ac7e856999f365792b4bc6ed09615a5622386cd24115a4e2ff846703d5240622789012aa61bfa9bdc06f00864dea359c6b304ce09847605691933e26841e5899cad1f0984853568d80da02d2a3ec03128f95a2e0168109012d4cae1c8932aad133f547f482631d3d5a1e23a81eaa2f7116c2fc917b27695a1643788fd07793b1e1308ec6ad07143c1608c12ad03049c82255f9889a2112835d06b1d7a3b9c1308ecaa0d757e4136826720d557e683e8263215951be233946ea4b310f43669258a32f0d1cafc43eb869a0fac8cb567f8662112c990567d88e2181497a81eb02fe552ab3dc4410d9a4cdcacc56798dd659de8bb96758e1659ce46d88b8a77f116c9df55739f361842ab4c3cb08f51a3e34792f2a7830e0439393c0a1a7434c26e84db21a13eb61f68faca93f09c4a4f418182460602200c4012ad105560aa95729f2311847c8545980765162a4ec44b29392076035881ca5ab01d496a54238882508a7d3c0751f4d42ce35490b2a4131784904567188be3172b37ca4923a2273ab33c58d2ccd59b622d845908ae31a2b35c22500a91256220957082c710140b14183840a12520a9c153030559a69ec8ad0accf01f426856658d3a192a86ccedf09ae3b82869d0d309b2436287cd0f909b2440a850d0a1096d598e3c8918b08b6598642b847aacbf3b5c76884d71da559762fa845b1fad596e30896599f361202b2bc01f002203aa791c50f1e45594e397856aac43080cb10564fa72224940fa893ea72307dc9c8564d88b612c2946c449251959260658438a9e71144a79563f811e06d2b16d55503b9588610382e6abeb177c2ee8ceca76b11049da5323a6464aca0c1c5470305578e2ef85dd16395466a8c903aabab019425a8f3f0ce20e2aae4c6650cd20e1aadac5f523a156aeaca84b6ab43116ca7150a180a6428253ac5df0bba29d2404c5f5101156562288165009a076272ece5d1ffd5646228958707120e1c1019554ab0b080c10282a09fb31a6c3a38fd8a613080c98455778da6))) (q (ReplayFast.packedGroup 6 0x31a412186f10e6e4e9a2c8c4e709ba080c2ac84d50b221e1c3c484a50c961a546a496c51a6d164610184a5005a10dc2eb84350baa0114834822d26064e5c0a1802901be033c08e811f1c0916269cb81cb0711156627384dd09aa19cc337862f0ca6126c2188435071e4d2c02b807d00fe01cc6978d351a8e352c69586812d8e352435a82f70ab235343b783bd04f915661008711073a18b4412824289cf02fc26a84e71a8a01cc9a5802d017e139c6a284d500e6011483484a5086e175c21a85d5040608b49819397028600a406f938f1c0d02fe1018669017d139e24d84d5005a393c27387790ede3994733865d0e223ae46ce805b0ab24dfc6f9839d0d0e5b1c2c48079243e381c090859d0a6d16266bb8df3040210dc21887851cc60c8c17b824318d2207c37888c28ab31dbc2188435263e0f1a273c4d51d72387c0168431086a36740d280591be60ef4133839504fa399c343908b04ce00b459b88e10b520d645e993530e4e399213ec7870f0a1a64b614059a6fe139c47e402d805a016413e82771c0514f602d81a522d509f6101802d051a19bc34e827704fa381c70587890f0a1c1c37d8e0c877739947198e671b161c44b4e428d8f121e1c252966480b30a3402c802d04ee34da1c1c58f07750166016827704fa01647034279ad5e399a0b9c7890f0a376202cc02d04ee097c33f84db00b219d40b99329043b1e2436a8e0a82e705cc016805909b6017c13b88cf260a38149ea8dab1ab206b4b454173805a09e413b8dfe80b300b413c82771bfe016426d867f04be14f401983831a4a05cc0d5821c8707194c019825f0b120e0c479803309b619fc0d58d21043b5a7c46588c923fe498c10e948f28ce178c29d85590a0e17dc9aa45898ce61e1c399854b2d3e47b410e453d805a09dc70043bb8f0e1e1434d83bb0eb90f963b18e3a80b300b413b8e0104be00b413c84db00be09dc3f188cf260a45ac6ff802d04ee06b46d5402d80b20a1c0168de88727135c01e402d851a0164143802d1a6d087632984dd268900b602c8287005a38142018392805b01643bc802d0e06232410e8681050e5a9c12f96cd1c0100b610e8059050e00b426e84031c0238141c9cf6d0447014c21b842b04450dee3288e5929163922016c25f00b20a1c10e802d0d02017470080330ca60dec70886a50ca6232c46791ff260a4d1401e916b0a9636040cc804f06f205ac09c8d99034236aa1bdc6530f0e0dec33987330a964814147d1ed02f500b610e8059051e0a1c12f87890bae174c2e68203094619d401683930e2e3854a318e110eea385a1c9c02d2d5a4cc41788e030fc638443b28392805b3814467930500ba00b49ea8d59021236aa016c099005a4f546ac43938f0a5892111d3d528c20baa10ec059051e0a1c7034059851a10c421a8d6d2d9e01641c983e5054637ccb5783bf1cce14f4721821d00a6088c2c885891b15088e3c2833109c6317c2b185a32d61087625296af1cce0e5c3c487870f0a080c7198223043a0b6416b83250c9639846b186950a1e318473186ed19a9088e03e8e670f0e16446c588bd0b123994008821f04461ccc2d48599032d164609c858d037a56922c4c1ab117a23847328359285114f612f96cf00b20f946f98393051a5abc733928f10464c1402e84bf0a7a38ccb5480330b1114f61f2805907265b3c14682a31be65abc25f87852d5a1a7c29e83250e0114f67338f6d06b214f44704589813614f60d68dbc87cb1aa41018669017e0a2c1c996cf0f121e1cb56864b07ca380a28ec77b1c990f96218843507ca13643b683bf1c2a1abc51783970ef637f21f2c77b1c790e4e02c828d1a8a0a2c69b40bf8f121e1c25295a880b35b3c6b6828d0d420a8c47280591a6a34f405f8d410b1a01f414696d32415088602582d7026f046495940bf851a097cb4f865309ae01ac4788d4d09361a041008d1f02da1e1446588c9119e47fc3819263047e4c4426182f107220e4c2b685f70b123524290851d0de634ac6a188c300ea4d1c090932d0a7a34a405f80390f8a481493285e30b8a229c09b803d0e250166472828d0d420a8cb678d6d02da097c02c849d0cfe017c26d82210066194cb4f88f31196232446781ad23fe1c0c931934524ca130c2f1853b0a0e17dc1f288a70f9a15f49478da687cb073c0e88d2304021f12110c4db0cfe37b42c88e3b0442136c02f867f0f0a2324467870324c64c1411f931109860bc41c8856d0b1238dc2908d7100ea4d1c6ae8db1035a0f922c8d28f24f2164202cc8e51ada01647168eb91c6116463408221a652524471a4059ad9e35b412f865309ba01646ab822123fe232c352817b2d5602146fd422184be35b4b6780591aae137432993450a96164498288cf0d4a05ec3138df904425a746bf459184be35b4b6780591aae13746b588f90b2237e401e8d7e8b23137432987870f0a0174120916b072206ac2c88d869ad7194c26e93450a96097c6b696cf00b2355c09c822100ba09048b58391033206b46da858d2b49088609c804f0f12175c2e985cd040637bc6fd84a510de1c5c2d7822102d5355e26e8653086210d439a867d077e1a9446588c923fe1c0c9478def1bf201f401e8d7f0b1a354609c81bd032d016626e86530066097c3c487870ce6354433e86a51196232446791ff0e064c149a2928f0a96) (q (ReplayFast.packedGroup 6 0x38e41dd853d04ba352a29ec67f00664d1429e946724ca14ec2fb85070bc6227a34dc67902e6018401682030ce64d0c3ee87e31c7638646c2869b09fe34f4410c05f005e06ac04d469b8e061e243c3878513562fb4325869b0d2637b471b86f500151f8e01693430ba610c43b18e271b261f8c12e8d4c8f8b19fc33c80610f8a1f7435247e380be23aa3eec67902e61f743b18e268fbb09cc1ef87631a991f160308e250d4a0eee13982691a9637e41dd8e108cf305cc3b7877f1d0113260f9860a877713fc09496a482e701843c48785077613240b986791c6e1dcc3bf96a71bb21f7233cc4c90efe05cc26483bb0d0a018421585d308621e141ef86790c3a1edc24786f30f8a37ac69c826b03d6356cb4f47c58ca61cdc3e28d348cf3194c3f143df8ba610c4016825d8cf207aa0b9c3df09920eec39a8243097e018401685d3086210d42ea8e630efe387c0b986791b3a164c1e0825c82e7387c39a8431086a35140b98df30ecb0efc133925e87bf13241dd8735048600b42188785086a18743b984ff0f6e1dfc2d384770eca398c7328d451c3e05cc6f983bf04ce14741cb882117a648dc39383de8ecb13243bf878509fe1dcc1dd87892d4e1d944368dd91c6d21b63c487851bb21f8e6a48e230b2237123b2c4c90ee65a9c3bf84ff077601843ee8765255a388c39b8df68fbb37b439b8e188ecb0bc43b28d351bd61f162c88da68ecb1cdc69c933104d61c0c464969e8e6f01ac47846f38f121e14378c30d0121139e329864f09cd1a7e08085ab0a6919e602284ff260513261dd82431cd239ec71e8e17099239d43c291dd0ca6018401686790f8e3594287948f10c647fc93188cb00d24b646d1869f0de254146fe46f184d209ac7148d4f025206fa34fc7890f0e005402292851a9e09ac6fe4679805a00ac01c822d05ae3592264d4911c2d0eee1dd84c90e0e385ca488e748b13013c9e444c987761e1430e87730f6e1dfc26485888c4f38841398d468b135a9c383867887771cd412185890c5e01840168e690ee61dfc70f83bb009e08b4379877f0f0a18743db842b0862123c730877f1c3e1e1430e87b71c6600b419a862705ae36f429b8d451ac606b408485af0a1e2aba264c42b086213222c4c243005a1e243c382030b12192c9458015045a1a7c37887731cd11bc63838779005a4d0c12187650e6e1bc4a4882d71c6a38846c68d530ca6550a3b2c01509fe02dc3b981291c2d1bc601687dc8d3f00b410187870f12192c00a822f2516090c21584350d3e1c1c3b287c507121bc43eecd4729221cda3e2c70706b20de4b5380610f891d9603096a70e0e0d643b283790f8b19e4a488d811c0255847084765805a090c040873729225a9c33c47378f0a1d3c37589be8d3f00b400a822f06b208b40308e331cca1c444348d8b0de2351434f87139cc21bcea488e068de313fc0e380b88d3f1e147348e070c3a1edc19a82d71b7a358c084828c8b131cd41218061005a080c32686350cde19cc33c87071c6639a4703877f1c3e0eec02786271a8a00cc2c4869f10d91ad60de81ea8b131a14a3685888d3f47fc36592648cf3090c030802d1cc238d473687111c1639d43bf8e211b825a746c685912d8a189e27f81c70b8b04a405d459184e600cc0d688f28b131cd4218843500d214846ce8d7700ea06f409c81972a9609641df424389fa090a28ec267251d0a363658946848714cc016866927425ad40908e0d2d6a01843c286ef01f25b420a5c02d0a02052c12180bb0b5a14da121c43708560a3210ecd4309b238c2030c061043a00b427b84d518be4af42c4421d80c2087428e806104861decb5f4589885610d4397948280c30184121821d09aa0194b544061843a090c2ac84d518be168c0304559ad82350426b8d3c89c336d426d8d3080c3018410e82432bd60dea264d491091d0dee6a184db1c81018612185d308620dec26d84d71a7a01846a1437b843a090c2e984311a82390426e8e2d00c3018409081ec851b049409482ea848710c4121806d0ba6088e03781ee80c300b411180608487011410e802d048618d411784d5017202dc25196bb09aa10ac21a96bd0b121ddc7274243805a135402280b70486007c05c842b086a080c9cb81cb051a037c3ee8228851b00b402284d50172175c21b80b70486072c9cb8789085610d4067811d051a576cae186d505d5090e016804509aa10d42ea82030485087626a802d086e175c21a85d50406129410e84c9008a41a4039837b024604740678243848600a21bdc4d5043a1324016804500e602e483484a5086e175c1018e0527be047c0678029051a054c901428d805a10dc2158229045e19bc1754243a6064e5c0a1421d848602fc26a821d00ca38ca10ec24309aa0dec35184a5097e00b43c485d70ba6173410185590cea13dcb568c5f051a1c5c1ac86950a965b2c10e8e571cf2158c73b87110e52238c38193151d72367a10ec2030cea0a3425f802d0e0e08749ce84e11cea1dfc7104559ad8e38dc38384e79c6a5244700437b848612fc26a837b2d4e1dcc71e437b805a13dc62f872f06f513261218d3d2916350a121c4a50f1210dc2eb87870ba610c42e68785086a080c24d84e70ca613742ac828d0e2e192c33c86950b22015c03e807900e6132469783c7064634ac69a8d4d1a920e7417b820118ca) (ReplayFast.packedGroup 6 0x1a47fa469b8b9a18f42528027003a40c40049047202a1cdc2bb8ff11f3e4e0c0cb83b5247d143632186350daa176c25186cb204a36fc2a9854d1ece0754793850d0be6213a346d021201a155c27f81ab1d4119e6a9a88b88ce71bac81f466982523fea148c5a913150a1625282850ef640e2142c66909aa18f431a84d90ef63ac43b687770f02418482f86b1203a097c14882851fca3fdc52b803f20ce46849e2466989461dec815465989ba53a2313c6430c7a18d4323953f0a7a288230bc4a509463bc47828ef909ae1dec77f458ba21243fc26b91168a1f48cc5314497892e36e428790448a7b0ccc10c82e88a1f186c30b91ba89db25640458a20897f1e142fe91ba892f187430a86191b9646ea1efc3ad109505ce02d81728443017c018927c82e700c40d2826d0135052e869965e8207111c36685e10f21036622688d0817f196433c4061826a49ba02cc6bb2bf61b5201ec03f240900b6016803d0b4e473201ec065005b036401e81730d86016401680611c8608846a24061817e052c6a0402d80b200f406c83df1c8600b43be8e4c805b036403086a701b2386c33481730f121e1c101864b0206380c33480d91c5a00b43e389b10a1e357a081c02d04061e1c3c486690c960054950802700464a2c06c8e2d04ce380c6f786230f8e060c6b98d5f0652143c081894680c3018401684972902380a24bce1b086210d434686911c961d946f743df807a174c2188eb903d5016624b803d00b212fc06c83df1a81139e0379488897f0884b638d4880b3125c01e80d900b2391c0b9864f01b201847268e030de637bc02e877f1c3623c43b48e4a80b3125c02c96c70efe39ea02cc497007a05cc32796c709d21a84030802d086210d47118273097e206c02c83bd1b3e37dc5e783991b4112fe34e86991bee5b2473c4497807a1c1c0b94221805a174c2188220877713a4298417381b205cc72294911c0505ce05f87130f121e14a4b8061005a10c421a81732922139c71a8e6b09360eec27484971cda12fc004876f0b165a1413e44bf8f0a2fb44d2867b28c61c4446486e30f75125ea4887731ce90eeea48802d051e351c313826b1bea1a743fe8d6c851f13b40949068844313b4b5b906882e714f4705403d8f121f7406c8e41017e393c3f1803d1c3a036472080bf1c9e05cc718865300c21e243c286950d361bf470282d7061a35846f8828f0cf100f606c8e41017e393c016803d1be201fc3838e57121e381201ec0d91c82088472c8e31007a02fc72787850e0e12fa01ec0bf1c9e1a04100865309361294030802d0f12175c3c385d30b9a080c38b85890c96396c6c486950e2200f48bf8e568443036472080bf1c9e12943c48787040619cc32586950fc505ce71880d91c8202fc7278061005a08846b084971ca6143c0b98e59113e1b345d841739c62194c24d83bb1c3a1c1c72b81730d3709cc1348e051a8648b46f844978f1257621ddc77f1cbd08867188061005a012c970822d06b219cc72c822106f2362443487111cb61dac72f422181b2390405f8e4f005a012c11686731cb2521c7298e310ca6126c030849702e7397c0b987691cb505cea3187110cfa23240b98bb113261b1c3dd41738d921b4c4d687ba81b300b40b987e701b20eec6b0804b045a38143c282211aea148425fd1dd1cad125e016804b045a4b8421584351c3a570c1398d431c0a057425f43bb82e60eec3e2869b1c9e125c3f380d91ca600b43c4878510ce0c3c1bc8e1d04d237c470287070de2395a433c50f1cb217342ea8d890ad6154c3668c3c8fcf524470240d982e61a6c7278e5301b21f8e3838e5681b305cc06c886d1ac103660b98e5305761f1434d8e4f0ca60eec0308789086e10ac3c280d10072143c33c82eb10ce1bc43f38df104d609a46a18e1d0fc635d406080d9020a36e224bc7890f0a3814a488e530e0e395c3788df104d609a424b489f8ce600b4116939f008a38741398d42892f350c24b8e1c90db0b5c70247e3808a072c46247c582e638c21ddc1731c620eec34dc1730fc50eee43683bb028a05cc01685cd0baa1f14339856b1cb2154c34d47c582e6393c436865902e60184016889f0f8e35843e28678913f05cc702486d82e61e243eed6191ca51f168ff88cb2d3d12fe16b812325c90eee01683bb009e05cc25f80610f8a1f746b087e30a0a2f942878e5327f238123eec02d02e6521c72987dd1c091f8e3bd8e5e8fbb05cc25f8061005a1f1c16b86690a0a2f943698bae8f8b0eec0278173005a38143e28d6105ae048c114815d25c91f160b983bb0a7a394c01693431cb21974030850f0cf22f948ff88cb0a065a7c727469b8d962fba33cc03925e114f63c4961887cb4dec0f5422380da088a1ddc1731b1109e63758e6a84bb1d7c6fe4243824a077a0b9c25d04f213fc1dd82430ca219e40b980610ed2349c71d8e2707ca3534b4f88cb1192233c8ff9263260a14f213cc2430cf205cc030802d0f0a097430e82790ed20f96713827307be353213ccbed17d617842fa8609116622d48c4918b0f361e5c20887070f2109761dd82430ca219e47148e3d1b96164401685d3086209746a7424382e6090c13c43bb82e6090c1dd8e650ec6399a1ddc1730776194c1f296a6877719e40b98061005a174c21887c51196232446791ff24c64c1434d8e251a4a)))) (q (q (ReplayFast.packedGroup 6 0x100c0d381a911f23b7c2a98eea923b02544c58145094a128c25485ed0b4e16642b58a6b152a1ddc04784c11df523e63bb87791dc923ce3bb8ea691d702544c581a7151a154c80c48e591ca02544c58145004e007447987770f0223ac47c819d012629ac2d3859f09fa2a340a48a2108a20e241a681971f6d23ae12f80951316051447548f98f021ddc2518eeb123a3b7a479c8e5094623cc77988f91dca1de4784891d8aa62a342d38599135923e604a898b03523a9a479c0951316069c0d5819d012629ac2d3859f151a05245109013004e00743bf83ed032e3f22472c0951316129425188e522463bec0d58093220629ac3bc85a7228a154c54648e584be02544c58145094a1ddc3c088e51dc223aeae583db07aa29745108669147123963c08777012a262c25284a30356024c88390f514d6154c2d38a8c913f531c51046698892227a259c4752871025648e88e514ba16842d785a9152a29ac546853b012a2a0c2f284ad09662884393855511262414acf44b38b522a342d78a6b150612b41fc86430c6a128c1a694b32482218c36e8773227102562d48a8d0b5e29ac2d08a9511ca297431a864714720254510873311d61c9c2d484a5094623e489381c30ede3ef42bb913a812b28e425981c1012914569fa86cb120e21fc28a4095880a19a448e810111ca29740cc86430c6a129425194b311e607ec54186dd13ca203c36987db1dea449487d805f005e0f4404a44b3880a16a454685af14d624744728a5d028a190c31a84a3039a02ac25994b315061b744f284ad0da643ea4d2c34d08de46b24c9d0d909b6137487a4669923a16842d785a9152a29ac5468993038219a42a989b3134919a625186692041264e2d78a6b0b422a5425284a31326130480f49938b5e29ac2d48a8d0aa6264c4d9c7730509264e25284a31d5a264c81a49b1880a28824d6ca6b09822a524d2c4a509463e8c813903509ae15dc825876d20b9264e26c9026923b16bc53585a1152a129425188f3098214c489048f98c6a191c251835907961c9c39990fc91e716a454685af14d623ae2568a8291cb05142c586430c6a1b54541936701a20dcc54684a30b5e29ac256912d0a2a14e443f80e7120e238e9ec89e491c311049b948c5888a470c1c048c3888a4e2c45ec7d5070122a68c9923e913f0d341f3838890db0d341f3886988c60ef2431c6d313c9212e2f991d09037119c9f84285894a40e414284d7209d15ce2018219071507268dd8435086210ac016881b03921ad40168de5094638f42548d950ad615ca0e4c38d03920e1a40dc4a31c7a00b42158435004e0054431854b0aa6206c6ca816b070e00b46f284a51c9a128c71e863d003a0fb43c084031cd223a4425935090c7128c71e865d005a37942528e4d0f0a007400a84a910c615ac2d3859910d2090c01e897914de299c50891ff06c2232c71491970f0228bc73483f725b209c405c8d4e8487129472684a30856007400a96bf1cbe090c05a4869805a3794215843506b20e1c3c08403272a39a46a7886784e24d42431c02d1bca10ac21a863d003a206c50c838707da1e042018e69136623a4425c2651bf9206e0168de5004e00541ac836502d63652253c4a7095239fc2ec47fd91be5a223f3c8b50fc7462c1c047df88de3eb23eec5f527651f1649f876581f21bfa39bc76729f51c8e29d8a548e3f1bf4ae744bf8bd612fa38bc6cb279d1c4e36586cd13b11bce23393dc8de30ff494646e3885e0b92363c46524ed1aee23894388d6f29242568a4e8d37171c0ee468d8fbe155a2c5c6cb150515ce2a983651431143625284a30b1512663d9949c83cb5a6430840bf8ee6190c31a81e5017e1b5482941e58a961da424b85db004e007400a8023093256fc30888b523160e043c581e50a1912663bf84970bb612645359177116a462c3c893d9082211042b98a428933190c31a84a3095a12622b9c6430c6a128c3d986d5204a12b44e98a6f0f865a5c4fb41e5828a125c2ed85c7094a009c00e80150952008c53295bf142e057430885b112fe22d445b85932316021c0b68791035e1104223808f012629244ec894713620cd495c40bf8a1a190c31a81e50daa02fa286c6430c6a14342a986d51ecd14363218635094612620f2c6430c6a128c0f284998daa40920f2c54b004e00542d7816b03aa167c26a87230ee61dfc3bd8769092e176c321863d0c6a191c2a681e5152a126447f93d92a7e1b5434d4499892e167c54a87690c8618d425286d5206236fc0048f270ae651da0f2c5f30bb6183428688b2817f1c8c2d7859f09aa152c3b9877f0ef61da424b85db004e005425180bf204a154c7b3816b150629ec2f8869b0c1a276445a84472ae102fe38f87230b3e13543bd8769092e176c252849909460794811902f1b7641342a9854d0d0a3d940ea8a831e4a247453d80bf0be2218c30687bb11661adc42741e58b5e167c26a877f0ed2125c2ed84a30d761a34806901b0aa62a0c53d897f0be215dc30681e503611aee38f8723094a1264251901f206e154c33e8f6103aa3c8448e80bf10c61b143dd468d8b5e167c3bf87690e3e1c9c39184970d8a1b3433f84d50bb6173431e8499004e007400a84a3004656fc48e8a7b142e25fc4ec86110f7622a429d88b5116e23244388741010e4ca4346825f04e609a42a99383035e) (q (ReplayFast.packedGroup 6 0x2a52286c29114421c147888a8d0bca13b44c581f112b207543f988e10b8e115422c850d03d91c161488a211e222a342f2844103aa009c00e8015004656fc3c7890511261c14313c5af14d507560ea85af15061c740ea862713ca29ac2f393d9120a224c382c0950b5216845468a95095a5632313ca6b0522288404a8027003a005425180232b7e3c449fe815d151a26c4256942f05ae3dd20eac70508820a44510898b1e222a342f287bd03aa16c4a228a3908ae0f4c23d88572316189a0eac29114423c4454685e508820754313c58b0f210756276898b03e225643f981d50b8e11043218635121623043e986d505760a4451084ed131611440f889590c4e4724ae5926b14011ef63f985c7002a009c011801d05222884adf8f11151a179438280950c8618d425189e50dba218c9ec88ff120a241c449887f11f229ac4608e0921aa141c2a6884f0bee1ef247cc4ad2b06155a460c905010e23fc8c484ed131607c44ac88c102424bd447c48c189da262c0f88959012a12942518505010202bc08e95cb03d205b40d941d5802a009c011801d2b7e02543218635094a128c0ea80e70dba218c7c68f871eee3e0c26b8123024e141453547f3802a009c011801d09da262c0f889590522288422895bf088215c44fb81df13ca218c54f80d127b2116c483890b105a1f4c164942d08f60a9c50083d32b9603e419682f514711c162c58015004e008c00e95bf0d42179c220918d0f210a461ac80950c8618d4013801d002a191c01189d905222a3439987270e0a05ac44f86dd2b7e218c7c7470593660a4614889d90bda0f644fb8a9f08b61c142f787f3087a2302382c5ed13ee2a7c321863d237610c421581ed03be03e408c8a010e0a5aca4fbc7851e712766276895903e2262c2d484ed12b207c44c589b3812a2a342f285a1152a14ec9e049ada5ea1d942664993932643e4772489f804e005422980e726ba05ac0ec44ed812a190c31e86350c8e227c2208445088e297451084ed2a7e039c19a86d50b163d9c479d4ef03fd227e321863d0c6a009c00e8015004626b444f95bf0daa162c9fa905711fe1ecc54f88f3065e280437e86ed20a123ce8c4844d153e44dc9f28a38913f29744d9889f0b52262c1ec848110ae462c479489f86b2190c31a8647151a1ccc393889e936726b44798a2112161f4c52e89b3131645d451c88ff231223e4321863d0ea64bd43b294fa93670254321863502ba52cc36b953b1ecd26b632186350daa162c48ec535207923e68448a9e91e74fd454148e58a6a40fa44fc6d50b16414a3f9c7f30f39209e54a859915191ef62cf8a948ad70cbc13a89588a1b03e45004095812a262c0a286430c6a128c44f81a70a1a2a340a48a2108a20764541882701ce15ac3de86dd10c63bd42a98f0e904f051444f80951316143454681491442531c2e6845103b22394350863d0c6a007400a802312b203ac0f88a5d07fe119c413848f137602cc9c187c71d651ef60a2889f012a262c2868a8d02922884541845103b206a40d386430c6a039c36e88630ad61de4773456b828a227c04a898b0a1a2a340a48a21150611440ec80e710c618d432186dd035204943de8403221914360a2889f012a262c0d488e50d42128c25485ed0b4e15ac53587790ee6143244fc0951316227c2f68a8d0292288422884ed150605143218635094623cc52e83ff03b2039c43186dd202a40940d584ad1d5223e453548f3812a262c44f85ed151a052451084510b9a171c5418441012a262c0a293f511fe242c8c487d322ea28e41f6834d11e60e1247cc0af0f7923ce1a686350c7a190c00e80150046422454f87530fbe3adc23787b9048a0ae44809238913f02544c58145113e051492a8a5d11ca1a8404a898b094612a42b585a711d61de43b98a6b14420f6428648e5812a262c472814911f22a32472c8f3003a02544728015016625644c58145144213b441381f114b9209e00a8023089a076441380ea91f323cc00a8095003a23942d380b491e7239447988f90f7b051404a898b151a05245108451150602043218635003a0054a6381d90b8e03443de80e7022e279411686dd10c6111c48e871d2756241c41693e1108e280248ec9bb003a0e2c1c683ed085a10cc51c92c9140208d4a8648f9802a0074472809511e6169c05c48f3812a262c0a288f31442052454685ed24aa29741ec84a9094617b42b586430c6a4d7454186dd10c61de43bb911491e723940578a6b028a11445418f11151a12b420181d9150602544c586430c6a128c07386dd10c643ec0d4902491d7128c25485ed2ca5239604a898b028a190c31a891d12b223944758a8d029228842288a8311e606a40ec80e710c61b7478387811dcd23ce0a2891d12b202544c588eb151a0524510845111ca076454186430c6a039c43186dd1d51227e5468149113d23ae4728095131623ac0a284a9094617b42b581a911f123ae0a284a9094617b42b588f311cb02544c58145094612a40d588e5151a17b42b585a714d61ddc25284a30ef243e2472c0951316052451088e51376069c0d589ad136602544c581491442152c0d584a5094629ac20190f90ef623ac87f49b3812a262c0a48a210356069c25284a3135a29ac3bb840321f126b635784032025247608088e5137602544c584a3123a2a340a48a2109da) (ReplayFast.packedGroup 6 0x47824cbcff520b20bdc7a5483581ce0b92389c41125510a2e19584a882971c4c0e4828b133614d40e48095017e190c31a86d7106a052c1458027003a00540118129066e0cbc093822d132e060c9b3906b07fe05aa4cdc1c9051614bc22691370296009c00e899b0b3e065c9c6499b906a11340a5828b004e00544dd936702d60ffc95248358b4e280229bc97f23a2259a27ec27304de3b02203d0711366098476443178bea17c454c414b8b5e052c14581c90a6d052e0a5833706a20c5c23291e70852201218bc14b106a1dec0a5840701560cdc31e8635003a005415282a30462468c90a414b829613f4246801d004e0054011832f03060a2c0948635045a072404a86430dae0c5c4cb871320d513f60e48095017e13f24cbc997137e266c4e9c6cd0c8f17d4a6144fd82960a2c090944105160a4420586350c7a191c4e994bd0eba13f43c149d38c6a191c2d487328f5311a43d4414b8b5e072404a814b13a6285e2f98a118bc21ac68b78102829718d431e86b105161294251814b023e07049c64a0185160724297431783920c5a398c9911f2225aa36cc44d26410a2e398863d0c6a1b6435884090e2651d436c828b050643824d5c44d25490a2e38994750db20a2c14b90e085170a2c251871328ea44b4252913f0e620a6c780833709b22802145c71328ea1b6414590e08db3190c31a86d90e261cc425284a3227e44b48a784d714024384252913f094644b426b8635004e007400a8023065e0cdc0c1822d28f626aa500ca6513a6005401180eb259a2502398c6430c6a129400a84a30db228442828731000608b414490e121be0d4487147318946129450886430c6a1b643898a01227e44b48a7877f0ee64434398915894231dec500c6430c6a1b64389915c93cb118437a80f11541276653286d313a526ee00a8023023603aa398c3610e6107263da85eb0391087610e8e40839307242ff861e8393168c31a86470c2a07243bc958f0e65129e2f2853b02924f020e4c1c9094d26ce84f8265218d1b1e2d5809487f7119c31a8027002a191c36382af05ce10e4a7a83fb045d1ade35b8a4293630fc43e1498ba262450c26c8f0492b3116c22f8a2c928f117c25849259dee251c77e484781f2211a1a8c35108ea18144ac8027003a07ac492831692b30d444fb861b062d254e1e48848928f135c78549258b5a3cca25fc4bf062d23e622c847e91d74084791903c90c759d430847c588224fd23b2c5592d511b1e016843708560c9c17346a3864e1b1a254c44d091d0c5e04a80bf804e007418b860508ea02fc3d986a2817f0c5c254876513ee11d43028027003a07ac79985ed1492293c36580be8ecb12a4a9983170c8618f49c887c525e912a623a8605062e009c00e84a910c61d94a7d875326d1218e321863d2a66218c37f88e381f24bd2431c3170fe627dc2ed84a922ee22d48c588b90fde181c2f685b110c64bd425284a301da044c04085350a09218ea758946895354cc2548765862e190c31e939103ea4bd43b289248953167c30284a9094a1d442c981950fe60c5c3038611117e1f4c2978863145e45d44bc48c188823f5a431c4a50946408481684d7207513f627e86b08e6f1cdc26648278a5e41123dcc7b914a90a16251828520551ef623487bc862f0c5c321863d25ea1d94a9947b98982290a18bc7f30f72008c00e92f501fe11d430294d10b5e181c29b81eb234e070418b470589b63bc218bc705128228bc18b87b31486206e22b9032862f1334af483171d860a8c4d5470589821c123f9c77b0eda529a3dcc4750c0a16bc30385370b42254c53381eb03821ee40fb8a550f7b1ecca0547b9894a128c816902109b23a92382c4a50946448432c913c8d473ccc0f546278a0e213a30bc87f1171162e79996868ad71534427450d910a1822276cf9b08f907560b488ea817b11d41904095950602f40ea8a5d012a0dcc54686430c6a128c36586d509da13542568539225913b63138094817b075452e8095089a143447f9189017a102c3d993ff153e3e4450040bd803a18f40ea8a5d089a240c04a814d242a28e427680bc8a1b00540138023003a56fc47181d514ba02541b98a8d29660e04510409583aa2974226863d003a143404a90bf0ad628e490a84ed83aa29742b58a010c8618f431a82750dfe256437783370daa162c4dd82352179025628684ed1442075452e844d004e00543d98a9f088a1dcc04a81dd02d6169c2c58a6b1506075452e93f5120e3e5446d86ed0e1e2804351832b1375025651080950c8618d401380150bda1b542c58a8d02d61c9c7c7450d89da28844c581d514ba113489b8a39068e0f3c28687b3153e582c8cb88268a1b07549868a5c89db13b40ea8a5d089a1dcc40d44ed9316075452e850d09da25641ff844d08ce123c00a802700460074adf87b90b16190c31a86d50f662a7c3b480090e0a28e439e8a950de6167c53585392afa023c30b47b983aa2974198832b13ca504c50047058c7a18d400e8015069a491c1c38277005a1ee2276c1d514ba14343d98a9f09da3c4454683ff089a190c31e8635004e007400a84a300464ffcadf86d50b16280437e86ed226a446425681ad14d63c3427f91568a1b075452e8291889a206a0eac44103aa0a4451080951e222a342f28705131614341e9878f14722414a2288932372))) (q (ReplayFast.packedGroup 6 0x368c03a858f1af21d7417b86931cf505ce6fe80571c5200b46f280a31a9e09b401887890f0a027c40f9229278a39fc0b9807500fa35e472681c50a42125c73d946b054105ce714802d1bca028c6a7826d006237f402b809f103e48a49e28e7f10464c146d18173038a062c72641c5a65e5afa0c5c5d3086201e40f740a38146385a0c0c02d1bca0d843b18e7e8147028c0e282971cd206046fe82431cbe04a4714802d1bca10c421a93871b2a3d0c408870325f2368c0e090850022011c71e84d71c9a0f142c683bf032d028e0e282971cd206046fe818b048638a40168de5085610d400c800d014601cc0378e4d1b46135c4578e3d103e4cbc91483871e863654111c56502d507162e984310446397c094842b0b9a51fc0e280b68303397c094842b0b9a0604a5081c5808607820c5ce5f025238a40168de5086e10ac21a825f038a1c541308d95070a37f41af818100e246cc6b2818b1cea0bb4b418e3c8487397c0948e29005a3794252825f0e2a09846fe818100e246cc0c58242894b397c0948e29005a37942158435094a37f414094a1008636541c293c2894b397c0948e2904661694734829709491696714802d1bca195434086a51196232491487031e864be46ca8da30a1f010c03781b9016912fe0388281272d129624b84a38eda3a0224bc431086a1cd41df925e838b097c0168de5038a38a413682611a9e37f40389396838b097c0168de51c2e07146a782710f0239a20e2c1c50b8a397a121ce3d1cea00b46f284370856359417682c120f504f609e91bd084a07720a5c43308520e1205fc20d058d025600a80e32119008e0118f991d3e06747af40239eba3a240cd8e92803b00543379464802b007404a8015017e16842f9824314ea008c0a58a990c1258d4459414b848629d405f85f30c1222cc24b8a91150e128c0a58a6e894714ec25284a3095a13047158626892f125c48b88970be6090c53a8608892f422401143fb855e04da10ec0f92881052e2d78014804f224c43e4023804612fc5318023002a1e5410e8a55004e17e400e8095288203b41218a4f0bba182445992010b5e1ee40a58528848716a400a421d8b420052013c023145a29542fc88a31222245c8c58897004e02540eac5e10c11009e00a8023283a16945078381149d00762d6801583aa025424b81d5012a17ac013801d002a090c2ff91bb0b5602d410e89408487075404a85eb048617fc8dd85ab03aa02542f580270046007400a80b5043a290a121c1d5012a17ac013801d002a07c42ff91bb07f602d44bc821d843a187412143fb83aa1b1a1a8c909112e45da0eac1d5004e008cb2741d58c0e009c011801d002a128c0ea8977127e02fc53185f50bc245dc45988b52312462c1a885cd0bda293c524838123a2283c4e783fb0b3e02d452186b7011e14c477843fb8046298c52a88a3145a1d141fd435183aa02fc01185e122ee22cc8c48a630bea181cb4a94ab0f6e273c4fa83511b96180c8dd43518046298c013893f12ee0d4400e801514aa228c51696110166268c046814b1e2907563988023017e26442f0844122ee22cc45f889b0fa6143c8ba848108fe281c51f83c907b20f7422a8a27137e07541a68245152258acae2924702da2a6439a94948e63116c2fa85e111811c8e8c48f908a6f03e42388317855e0ca418f4285887a0f6423e413788e22012013c023026e13540138095017e0c5c2d8853714ea1edc14281f5096226444b586dd8bea239229bc027012a0c5c09b84d50b6202fc0118a4f14c617742fa860911664624a5589f50963180c4234317804e025405f81370b320c5c9ae84b1050a14dc0fa86dc8963009c04a80bf09611b76011966e8963008c3db40278bfe04dc2d18027002a17ac8d591bb08624b3c08d8117043904de09b84b1092e025231ac5fd0f4d12c609b80230c6a290c01180bf14c617d41a8814b1492370c2ef94bb0a0e12c4459884f0b4e256452794450e4518d605f81370c6a171c2f786dd0e622a1c2b891d113d51cc6398845b0c1a4e0445947318b4e29d236ec0bf026e29bc32185df14c9190e22d86eb096118d609b8847017e184445988bf23121f4c9199089140d0a362f0860e826f04dc04a80bf0be60a342e385db108e4e94011873103ea298c1fdcf9113e90a362b880230be659bc0fa8967017e4f6c4c841378c8618d401380150b56168c2ff85eb24a646ac8dd843113b21b7496781371c15087625284a30439052e01186eb14c5008e146814b00460cd4321863501ce227c9b386d50a7a07fc2c482e8851b052c225802303070cd4927402388ce190c31a80230daa0fec0c181c98b8e544a0c1c1830c8618d436a83fb12620a340e4835113ee257c376853522ad0fee0a5844b07f523969d294aa8307072404a80bf03060724321863511ca1b5450c891c91cb1bac0c181c906a223920c1c183039202540f980bf1322072404a85f512fe052c22586430c6a1b5436594c307f625aa0c1c14b06a2060c4cd801d0046119c94a814b08ce0d440c1899b089600740ee91f3037a453250cc6cb150d280619382e487f70c9c1fd87c28227023408949bb87ce491a4d8c5f5295518f623096968307052c22583510c7a060c2328327055e479c4d8952c8307052c31e8027003a005401192152cfe060a4d9cf532c8243ba4cdc465064e) (q (ReplayFast.packedGroup 6 0x10c421a80510aca4dc43178715248a006409c92150ed20f0238ac5d308621ad2270c2df0146093c04f931f0d421e143d3880506f61d9430e87b709c211dc3ff802d115e136c70d8dd70e2a361c0d688c6915f00b46998d391a5a09bc0d488c6900b10c421a807105021b1c0e085510b8a07123d3c0a30f4e187470247a78856093c218848f100902463c4878501210b7e16f830b2d690b7e051824f013e4c7c350842b08621e143d3848f05be1d3c3db889f805a10d4215824f01461dcc1c3809f0c3a16b42ce85a306f62cec5f48be7094e2f12432c53b104717949e042df8862093c215848f0f4e028c21b85d305be0c7c3c287b70b5a03e405d42df85be07b23d3c24f013e091c3d3843708620c7c350802d054a10ac2e68817270e045c0ef4817885617340ee480581461e143db47a7802a1e1c3c4820504921e9c32547d9808e12da3dcc32b0f6d1e9e3c291dc8e2b00b470d826f1bad1b1e98b83c104a91ade39188fe8d2748bc7a1466b805a1a4c3358dd28d2700b413782691b991a461e595e48d13396470e8d9b0996362205bc325065202da335c26f04ca37aa333cdad06c2371a332ce4906c2386a326c6cd0d96304a313ce1906c238e204fc0a30ef6027a2d2c04300de04e40cb859502d5159e0168dff1ba20d8470844a5805a12946e98de306c635f2252cd9106c20d946c144a3805a37446ac82c11c15027e04f8e06831702540ef409f802a00b46ee824f1c3e028c3c4878708621e1421a84a31a8a09b401884a5054237cc02e85670316169473383bf072e027c4cf8bd9103e48a49e28e650c4e192c34a86eb1cc5189e0168ddd00621934335925d0d9a39822d2cdf3005a37740188e1f04da21bc6ce81a5072a1d7c0998e648acf093c70f80a3094612946f9802d1bba351413682a1092e1e148ed8bec894b174c21881eb094a163447e44a580f608140168ddd1a8a00c470f826d1c86017c0c584a50332026c3ec9229278a1dcc73244a59c3e062c6a285670949062e0168ddd1a8a00c41368785031618743b98dbd0f6e39940d6847706c2205c9e24567805a10ac21a85a50ace4f441c3822380a2088a2b3c02d1bba387c2158435070a159a2d2c02d1bba387c21595a30272159ea388d8a894b00546a28e4300be00b46ee826d0ba610c471987651d9a362c09c84a51ac6012401480c503d91296b5a8e4f024236f40d681091559128e12785d30862128c2528567230a07b22b3c02d1bba387c2e984311be6098428e80110086011c6c58e3326c6204438185671f8e163c733809f00d64d6472145679c3e00b46ee8df304c210c421a8391077e419c4378e428a3b01bc05a811d03d91296251802d1bba093c70f80a3085610d46ce84a506b20e1c1c293d1008638cc28e8661007e37cc1308067042e2044381809f0ebe399a252c4a3005a37741278e1f0ba610c4252836106be39946c580430ace02d408e81ee8acf010c00c85668a3b0a049b744a58946093c25282810b8a393a252cd9d1c3e10c421a83bd1be60e545b481a31b79128e0e08d6c88470174a3e42ab85561b24b0f884c878b048c93f42838846215a13ec02d0caa19446f1424f8efe028a121c02d1bc209c46a441c5ad7a393a0c5c37b1c9d060637786eb191d05ce37796d08147028c0b98e68807b00fc8ff9229007a1c9c10b40a381461dbc121818b1c9a028c2e985d51d0206046a784db038a368c2c9857711762fa413e8dfc838b062c72681811a9e136c0e2802d1bca3a041218655049e37f496c84db00be00b46f280310cfe2324467870324c64c149989467013215b4078810125aa35e2127c02d1bca19540c58e4d01461e141d7824f04fb09fc70b424f89b619fc5f68bcf0e7a4c9ca3341819c2e028c0e581811cbd090e051802d1bca174c21882711c2e353c40181ec838b028c2e9843129a1062e72f818b1d72368a0c5c5d3086257020c0c2930b8905ce3c080a39c52028c6a7818b048639a40b981c5005a379432a826d0062136c96c88cb245206020b9c02d1bca090c7348655031605cc71480a31a9e09b4740867d049e4c7c72684db293e4b640cc81a5035623246d18d9524c604e44329466849f090c74087831cd238a40168de50146353c1368dfd0542147424b881f09ba48a471e8f4327a23652121c4a3002a062c0b98e29005a37940518d4f04da00c43c484350baa1ddc73f93c510221c0c28e8dfd040a1a4485988e88317062c1218e4d11fa1a7421884352cce51ca121c015031608143c48787049e39a4348864b04860a0c70b41818302085a127c02d1bca028c6a78e29293e06b46e5418b872238a40168de50146353c1368031086210d46fe83bf077a21bc13e41739c5200b46f280a31a9e09b40188431086a05cc1c8818b049e37f41de807d04fb3934833881f24524f1473f8761030232cc734424f8ba610c403b952e848738a40168de50146353c136842b086a199433395c91cfe5afc1b08bc4831710c421a83bf00f60f020b9ce29005a37940518d4f04da1e243c385d30baa05cc03f807b1c9a368c0d2818b1d02164c1cc857717aa332412796bf09b64a2c3338e68831701fc7268d4f005a37943b6949f1cd105ce0b98e810316071613e8e4c831737f434481731d0238a40168de50146353c13680310f0e1e143b18e7f278a2044381800b26be) (ReplayFast.packedGroup 6 0x196c05a89d10542023c7548e991d360854408870320ce3a8ca2288fa8cb70f2410282092b5e264414c89951346269c000c9c109aa2654322863f040a080c1c887530d5e279c37e86ed20a23f7c7f990490cb61a0400086a4934f0f2419586af2c01268e39a8963040a272c1ec89c50fbe1d5c4f3917b13b926464c8846d040e268c10489a70871273e80189bf85823f4a4d3c0d512f611442268a1307b229124d1c6450c6e080c6d286d7058237024c8c3c9040a0824a52429993220a624cdc463074711348e5429982020a644cd81011346097c10280130036082410183a29347097c08089a307e20d0a4d1c0d504be0404009801b0166268c231848912f6023469891ca934704044d3499b9346266a4d3c25f0685268e12f8101040a004c00d82090406268c1d1c3a32d11268e23683f904be0404009801b0166258c0468d31239612241a1499b82020a667fc82051fce080c7e9820524c2098c14c8e9c9323097c08082050026006c10482030792237c1d1d4a501650c7e1a383a2843711ac157831f08a610e41a98355003a03840748028814f029c10d829a92ff091492349798d9a1b2c56a497781162c62034c39900d125ae18f95dd07c924c600b800d1261259e2f287f492bf11c496749598bee1304294494188e203e40f3493f88e21e8a498c5ff097e03dc0f446b78d6e4f62478c4650656460a474c6b7070122be22685eb02ea22bc0ee48d183da52c414748c78be21a22145c4090515007e00f80190b2123062838db7263922ee7e38011210922beb49874f297d227e220933708fd00761578319239200741724867898215ea40bc5ff10c1201639188548f4f12b4288400191962324914870324ba000498847a38bfe4b3c00a81ea85c3116c40442d385a60b8421c476587320e54852468b9f660e5c7d5433d8d16080c322833d25ea1bea19ec29700da0c4c985833d0682112c953474f818a012400a474d83da1c5621281de8def11249ff46c78ea652d2349c079243d1a262ee860c8aef14ec2f8857a886b10d4215802d070a1cca034c0690aee4d32335c697061a0f7c12b466782364aca069c0c90a15005600a80d281b3005406c4665802a59f2325c01528dd189e00a962c8b230054ac84567802a561a2acc0150f4514e600a954e8a3f0054a78451d802a5552270c0152b9912fe00a909084a7005412944a5802a1bda24bc0151f510f9600a954a876300549894383802a55321bdc01529990b7e00a94d6851f0054468427d802a1d32127c0152899090e00a920c81bf005406f41c5802a3e9a0dec0152521062e00a928482f700543254029802a00a2051c68100ba1954136803101464c440c5809b079e0ec40bd418b8caa147a051c6810caa09b48da409f84ee4eea048c289051d018e0518773037a018c04f824f0122028c0c58243038a1562121c5d308620f9440b418b83161874350802d05420a740948538837b00b421a842b049e0e1c2e68d6d03ba15940de93188317062c0e2d6b91ad9062e35085d3086237c41bd81c5008e4c6c121818b04fa071c344427d86f61a840e280470f0a09f416f80b5066e1edc2d184b685bf00b421a842b06f61a840e2931b070e0064111868884fb10ac1bd85cd0176048c0ef424386f61a840e2802d0ba610c414e855103d5062e0e0851c80c7024404f824f0146062c121802d1b4e36946d68d690caa018c478827c8487093c04f80910cd61a8401682430542062c0518da71b5a125c13ec7691b91090e127809f012219ac35080a3005a10ac21a806d04860a749cb82de848701b421585cd023a4e1c0ee418b8122027c350824f005a10ac2e984310b9a07b40f5818b05420e0c0ef418b849e027c048866b0146090c4d385d3086252c40f5842b0b9a09f45f584a5027206f459d81f303162afa252c42b005a10d416fc385178a1dcc252427d8b5a174c21881ed0856173459d827d0f6a2f6a13ec1f1157e04640ef4243849e027c048866b134e174c21894b103d610ac2e6848f17b6090c5f585ad167607c455f81dd03be04e404a424383ea2cec0de81dc8123027c350824f005a10ac2e98431263e0b7c270824301221d3c152827d00f6095425f848f234e2f6c44f8b3b03ea2faa25fc2431b5509f6121809f0d42093c0168091054a0b7c2e98431086a1b1c03b81ee8123174c218961b0486138416f80a3049e027c2e9843103d6024498f802d04fa097cb5a83831ab2374470180370caa4b644659229042e1dcc2b343838082420a13ec0710ba610c412c930301760104b5b8437085600b417286a128ba4aba121c2df049e10c421a824300e20a0436396b503824612121c24f097e138416f80a3013e4c7c3b9802d086a10ac1c284a518a61e146548d6d070601ec13e825f121e1bd4121427d805a09f470d8dd71c92392c6c3869328c509f613e802d25b2232c91485911a6634e47a18d2c8b231bd40488d671c4512fe051824f005a10ac21a84bf0b22175e3b983868b231c54051824f013e0b7c27087650ee64c7c13e802d0bae174c2e685d50cce189c6e98dd5237e164469946278ba610c433394b11fb209f43d386650c4e201469c8e251c4e09c4a31803d1195201613e83610b22352a3d3cb6d0f4e386c69c88671c311e9e13781ad1a824d4469e46678d4200b49718db51b4a36c433393508ecb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fea033c03d081a58043b68973007a103427996012612081403381b90786128c49b8a3503ee1d8a033c03d081a5804984825f00cd074650e81f71265019e0e881990382019a0e8c77f0ef658020e7c9cf12363c9a01ec0130036008401e84032c021ddc2c8403d84be0814009801b004a080c50381cf03a20f1c8058fe7200e3f4c3b5877d0cbe402414f9001016a1354a3188cb119200f43818ffb262a13947cb881d1ff907460e7897303a2261c50e83d92c2e25cc50e898707b227844158a35068e26744fe835f2bca36a414141d1839e20ac2f081d10556258c4b6963312161f4cacc8459143125b6369897a923726fc78e435f88ae11644ce89f085570f6432286370dae0aacb0083f729f207944e442ab9ff21df480541d1839e2714aa494f8839f281c4b9882b039e25b40fa8a1c839f083c0e781d0841f283c0f881f512a90746322863704061b5c0e889630d9a0d7a0e8c6450c6e1b5c0fa83d9134e43220e7c20503fa080c1e483f7123607d44f0891f146a115c1a3899d13fa11ec154885510ae21348c581cf03a2383c6f38dcf05561c94390820e923708140fe820312de258c48d898708ae0d1c2f0899d12d20aa493588e110aa215c3928721109a462c0e781d11bce373c155820f841e08da50cc99d12d10a6e14d84192c15284e1a3960a941f24840fb898694130814104846f2bd9281e3bc96010ee2402c32286370dae25cc50481f5140d2826a678962940f5524a9d90ec93ef1784acf49ed82da15ea4cec205040e11c44f6482b887a10fc4e2476f8bea1e723b2c2a90dda0e6a345c76f294d0d863c2847523950d7e874907506c24322033d0cf040a080c7da90a720ee3de4033839506be00ec9cc813321e61d8487840b18162282451483d912dd128e25187650d163eba3b2c39d0eca427a251d0cd0eca3eca249c205040641dcb4790ce8747119c1d1842b0926283c1f9840b08120f244fb897307461e1432286370efa1b5c5038dab133a26f44ca89b712c2267c2229197094607cc2fa86cd136a0344493882b09622662507c3a30856123a503c2050406381c6e882651bd1275636686cb13a927de1d1842b07fe123a4fac6cd132927b607c831893d7080c83b49dda0de3b3c131909e93b33dfc7c783611edd274620580b2934f1b344f049a3840e0824225843893370f2c1a38ec4932306a474149738b5a191400980250c9200842f585a30b3a05ac2a481dd085617fc3df42c9920e242c41687d30592106c23d458b8f62162a47dca4503e225ea437c1010bfe17ac2ce85ad0026009432485a302d646ac2a481dd0856114c59985d88b17006c01285ff0b1521a62228f94903f282cb028a448fdb3f44aeb8fef04c63f6a3f5c6450c6e114c36a96208ec70814101800120163fe47f38fd30ee21d9c803945f2011196e1028209211d140e402926a8a031034279c0ab261111e622b845913e10f1e10280130036080c9c29600877b0814104886886c71ec405e431b840a082423681950eae0f1a14dc3810faa0a1214cc645004218543df423b895a16ac520410b90aa49aa058c0b1079e0f2c4b940b192da0f4c50540018026006c010829906361c742c8846d01620a6c040800106c608ec08587eb23f227144f682a911a508ee11d8299016211b41048205077e0a6ca5281010026006c05a83bd2c0214047ff43bd938a0cac505843f22fa1d4c5114363840a081c07692f501e227b4b06832281630a64102820908da0efc3b4810100020a6418d829b047611e405883bd27c6140cb00846d02da02041028207067e57a4b0685a7064603b408587ed010e0d8c393898086c706bc1b181b4877b0a641de447985360a6423c429b853208ec0808203040a0a6c15082090cb60cfc23584f28cb70814104846309e71db41df431b88da0c6c102829904121d8c1df4479840a082408080130036529405a431ba00e00840098299003604040008f290b22371c4cd9019067e080c7f08dc70c8a18dc103820908d610e436b81d320a63da41af86cd13890a661fb823b80020c6c11d8d550532266c4d0429980020a6411d8f1f0636040423b8f1d067211ac1018f191aaa18dc0098207003619240108539133a0f641b089611e52509c39943bd840a0824a51431b853200040808013004203ac10282031e323c6c1308f1e8533000411d810107e60d0c78e423b82020016009802101d5000614c800101aa26bc11d800502024bd400d802101fd08ee00280010cb6040400d802108da03fca8992cf0b8e174c2f791cb087603448f9823b047b297ca1b89f2847708ec5018a9b08b217847eb423b840a082422d847910aa4624af9879a800b000406a865b0532040411d80050c8a18dc10186d706860fdc855423bac1e11ac0008637040a081c101823b139e47a418d423ba9b2196c000954908d6080c855823b062654a211dcf3d05823d1a002c32b135d000614c899507ee11b400282050cb63fa41018fd50532191431b820907220efc1de823b10221c0c833900f10de1b5c000423b806e49743d7865f20261d8480c40058406196c7ea82051fd20a644ca86450c6e08241c882f108d64b041df8005103e48a410a86d720290016833823d0476403c340800510de404c2798e9e8cb755241e482050412529414c8991132a0f2408082050026006c101839112c6) (q (ReplayFast.packedGroup 6 0x194757805d1b92097c541904d201209cc80d826b1fea09c47f180a300121c1c830905900a60c34975800d2d360ea41d692072349028e33782d927f208ac007800d06ea0dac12d83030c720ae41ef825480bb0304821805d1e564024093853280bb00d481480651d5e00cc4679305014640dc94490431e960e3c34e8ff500ba142404c40a3806a40a40328eaf00662a0c826805f2d3e233c98280990202028a060c03520522a0c826865325b21a9481b80b9950641343408a94816f0e9c80440a38a66410a04fc1c1117501968049043025214ca030c075152100d601a84f52085014e12f890f201100d63ff803480771dfc83040359506413480480352036014c01d825f04e609bc1348eaf1fc63fd4023931b14d619d462f822d045e01c416a80b707d6542a01dc03b206e014c0328fa5013e00d480d9009150641347b580a320ba55142658eaf1fea011c03094a08147014c01d9037006a406c541904d1ed64c6c2b18eaf18be136c41088131fc5014e01d903700a600d480d8a83209a3dac26a84fb1d5e09cc4109305119e4b2c82e877320c10196032809f9506413432a86511fc62a3482e4065806a406c541904d1ed600ec81b90092a8a3abc0238064807700d480d9009150641347b584e300763f8c04f8c5f1fea158c82e84cb00b75ae47d2403b89c600d480d9009150641347b5803b04de016c7578047263641740328fa50996067c7fa81330d3a0a049954065a10a0186094904280b7014c01a901b1506413402d8ff500ca028a02dc4e3263d014e01a901b20122a0c8268f6b0cfe1a0433d90371fea4164271809f116223f4916830d1fc63e942b68eaf095e3d0c02d819d026a0e440bc4035a0122a0c82680350cfe2a6481b4035a012372401a8ff504fe01847f180530cea481c04f8a2f045a40dc03b82cd1e96026e3358a8680c3402401a8ff504fe026c7578a83209a09c4030409b808e13ec0e5936e80c301843bc905c80c3402401a8ff504fe2a0c8268f6b28b220449b280610172026c75740b989aa09fc26d903709a64dfc47e935b1f4901867b594592452232c5419349209900d6541904d1ed6080401a8fe304ca08540308eaf00ba02e4007800d009a3cac3bc905d28b2204440c8703260a08fc211928905e2040407f8f4a817300d47f18a83209a099410a86551ed602e482e923128b102e63388563097901867b5803b2012011c27d931b0526200c0e5855101720f144d4905d1e963e9402b8f2b28b203040304215806a3f8c80480651d5e0a4c04d406589aa2a0c82682650466402402e84db206e410c032800f001a01344488f2b042a2044381823f05e24ec44cb42159ed6516410a905d28d20022032d0091b925234004806505760b047959361024e18bc9418295166615840bb84d080cb52340048a83209a09947b5803b0f5e2044381823f05e229d434a86ff0c6212e201ac03509aa019204dc4d5013500d680482871506413401a826b0b8900d680480530cea0a1c116822f1f9e1f1c795919d20ba2a0c8268f6b006a171675784fb0137072c2e29042806b194402e80350d4a233c982809b251206747a581e31f492a66340867b1fea416403f827f121d2a5698f8ff4952303fc0f19648951b158c62f4a878a424162541c77b20c113fe27f904294f748b453ac70720b11c560f481e70b8e1c52537c011001a065a535c04526dd1e1e22395270f21094e1f68252886b1e1c21a42d3805a0b4a145c4650515027e016809e94cf0f3c8cb4a098ea62822273c04309cd007e008801e9377118c4dd49a587da26921c1c42f07051b1e3d886c694cb00b46ef4a63805a378252ec02d1ba5295e0168de486bb110c1ae485185822142054c2f7015108de1008236892f03a424b471ba9621c6a52ac5fb2301293ea068f4884a711ac1294a498cda4282313c4510c4d16fe21e85be948710f4a2a4613888e184a520c4612b7128fe223957a85bf0fb416f4a3988c2505a517c02d274528b678895aa944f00b475d4437879241921c1c43707050c8623487b30641288699d81c525e928660fb8610941f11642d985b70a4e4fdc446841529b5281e20a93f689db13b430649f188d624da4f5c20f12764a8c52c49cfa83a25ca4e2c20704121e142348438937f11cc21c44f3879213ccb48483588a620d24d6c2f10c8a18fc37f89818dde416a188c31108ea11c44c043118622416c233842508ea1e963db89730efe080c10485d686230c443d2960c9347100c4b94311a016191431f83110dfd261e3678a4493031bac501497f840a27ac853826521cd25ee4d183a292df191431f89ac92db26c42fa9163122d2076238847510390d9e1e5834706cd246e8e38ff49193115c415c5f31fad207652f864713e51fee9e7898c8f7f11dc0f888fb131a25a4a7b89808ee3116c22c8a028ec717f43d647618a921efa330ca2908ba27ca316d3cb14bd1396212820704060f0c07382ec89471bb4b2643c7840a080c7f98fdf04ca41221e1c6450c6e1b521cbc20504061fb43be87fc86bf1c94390862c85570084a89429f8dde4fda141c3e912fd058e2ff81ea80cf25cc3db403f840a08241fc94a4807b097c31b80130036080c01e8199081a13ccb0093090d5e019c1ac816326e200fc9c3838a807f081410187710ec2429c83b90cf21e6435c1cb8661007e) (ReplayFast.packedGroup 6 0x34452285e70d96145c041887b11b21c2a041ca450bce1b2c10485170dd621fc52f89070f0a11cc59a881e801700fc02f80050c8a18dc103820308a61b54176800b04ea020c0fb89ad062255ba041c275148a1b2c73a881d2395002e06886370c8a1b5400982070036008400589731e22507404186cb11f626b405c40839cea415c8e5847106c21efa005ca450d96291431b801312e63c4452584bd047644e2002c05f007e0cfc0058083000a272c366809a800b0bc400982070036008404d86cd10de00144b181f101730c446e58538813718dc32286d71cea026c43740b788e61d8a04dc013040e006c01084710a71020e005805f067e18dc32286d7007e09d42f08083088207dc00090570d9a026a041c9cb088e1b348c795e90dd6297a005c05f06860cfc31b86450dae020c3dc878508e6472c21d800b1396296436685e10206463c48486e1112e12ec52880a38be21822005c78508e6472c21d8a09007e026c366800b08ae28d40fb85f32411002e366878508e6472c10380210036004c29c8a0905e2097c01f863f040a07f405181f7041e074497a891f146a50e420683130796482c88c86e524b242b488286e906be209400540a38876080c7ee8dbf08fe227c42b85e1231628743c6835d06ca0af47b381d31e4d026e4f089c90bc207dc4644099920a242c41e87d327ad020e02f83430026006c010897308061dcc2c8405f889a119c8e585d3055618dc32283270dae119c10289c52396174c02f808301221b344f392bb06261bac060409194ca37d41308e208107174c193832b137a265495d86cd062609e202fc6370c8a0c9c36b832b091a020c4fa8e7480bb1b348b6403f807e017449d84850912123405b805f124d020e1028013003637f452b826313a2353a02fc2050026472c2e98dfd14ae07ac13181bf1a9d017601f83c900ba115c22c845b126e24b44ad92f5267a181418983b301050176220847b10ae462c22093f5128500fe04d893b0132249c051803f00ba024402f86cb1285024622d836112b501761048203070a0e1c38e81691292179404895a108aa4a5c4ad403f92760824101803f070a0e1c0b4814502ba1c744a489eb124217942c5959f12b6241422d889311c246e41e9805c807f02e449b893b12e600fc10740b9926624ec22b83cb118a2524241897313d5028e04c8927013624ec32286370026081c00d82030042109421584530dae24a419f86cd0a7224cc05180b9126e115c1e5907d24b2231438e8365129225cc4ec815f041d02e649d820912e60fd410740a3840e10ac01084250036004c04d84530a7224cc49486cd067e18dc32286d71276082480a83cb07b224dcb2189208133026c12f834308a6026c12f83411276028c05c847123961e1452e87b707ba026205cc63f0c6e1924104820314ae42041d883d113e1028e04d825f06820d0c49d863f0c6e192410480a3026638a405c41338136097c1a0893b0686028c09982630026006c23891cb0f0a34e43db89cf0165026604c8972826718fc31b82050c9208246f580b988e20ec2051c2050412080c1eb83d104c224cc49b83870cb609743a2409b8136122c24380a3126602dc49380b9064e24b409987b312b504ce322863f040a1e5437e86ed239603065318e2304c237da05cc6450c6e1b5c49486cd041a29948e540b78c8a18fc31b832b066224b436b89290d9a27148e5871f12b5028e243848b0c8a18fc31b82050026081c00d802101461b5c49486cd138a15644ad8a651c4237d4130892706561c7c49640a3890e122c322863f0026081c00d802106620c9c49687b312b61bf437680a31c461562051c92d124e082410183850c8a18fc3ca86ed0dfa028c11a826104ce24dc75f84e70779028e1028013040e006c0108df70ab1026eac786450c6e080c49984450136249c1958331125a1b5c49482a90d9a25cc4aa8103223a39cc84c88ff06b6462442689b108ba256cab18936813724cc1028203013642c4840826504c6083488b8eed12520cf43b68327223e1ea449686ed12b5026e12f82050026006c10186b3079a02cc01f8936800b00149fe4099a83a2482048c44108fe215c8c58209040617941c094e312661c742018451070d01fe103820300e3114c176405f92e625542f0889e80bb24dc18d894e80b703f407d802909c258f2029d2cb245e4f1201dc3b9076a10e201ac20300520ad40de934104b100ce01a90291506413401984d509ae137481b90431d5e00ec804931f0122246a01dca83209a00d4814803309ba3abc82184d7206e00ec7f18091201100ee01d901b0066135401a90291506413482184d7206e02e426e8eaf00e6402498f81291fea4e1c7b58f4310221c0c9af805a8067410c0388eaf00fe40dc02f805d006a40a4019809b01321a7c029409b9506413403f90370cfe00d4814805d25d901fe274805280cb1a6c0f5405d80ba002403280711d5d01960328ff504be2a0c8268dc904e609c4804901b01463f8a038c4ff00a50196541904d04d6099475780b71fc5017680480531506413402e8ff504d613fc757405d9506413402e8fe304e229ec757405d84be2a0c826805d121e29d202ec25f150641346e48017001a01dc038807f1e963abc81b82732036481c02e82cd013501769038229045a0dac31786310606095c15c83de80a7))) (q (ReplayFast.packedGroup 6 0x37e00082de812300041474083800209f203fc001049d017e0008242807b000406f40298002071200dc00102f50016014800180361dfc00282050002080c203877b003500960ec81db084a00862e381ea80370004002897f0f02124a005c43d2cb9000600282070406002c41a80830002017c00d80050c8a18dc01e89cb0dae533a00dc60700be1edc0028501133a191431f801b004a4cf450481970dfe004e3a894fa8017002c03f80008017000404180050fd6017c4e5809113e60aa422380050c8a18dc009820700360084099878508ea282429c800b1452282c36b83470d9a040c704926c8267017c49d8091047902a6230919e812300141028013040e0094238831912d603b437087ca810700040418005040a08241018973134611441c387770539020e02f8a5900ff00143f5803c80bf00143f583a280bb112c952400b88f21982000c0050016017c4d080a9124e36ac02e845508ae01fc000405d80be2684048899501060172048c05f1342002c04840a980be26840058005040e080c4ce899908b220d44ca80918122566202fc00508ce25ec0058daa800300044cf405d8016001444f86c308a65882005c00b00be26844ca843f00ba00144b989cf08a225840ba81f101a2249c4ce8999135e0aa40bc405f8016268402e9253124e07c44e789608017002c02ec9b7000a081c10180a901da017c4d081f703ea249c4b0899d106a11044cc8995055201741b0860508a2469c279926b0123215c8c5813480bb116402e89bc80bf02a44db80050746119c225897b091e017c2e981eb0122249c0f9896103764952048c00508ce25ec048811b1c0902a600280a91342119c4bd85d303d902a697a89bd136e001431f82050c9207dc0fa845b124e25844ce8441288250fc4cc899f0eba26d439e88a31ea2384c85289190152217a048c005040e080c9bb83a280cf50ac03390bb04c63c1a033c27104ca3b2a02ecf910dea466a002c0050c8a18dc0338335012204cc02e86d713aa074202ec0910c8a18fc0028067065e1bfc19a83370c6e26544cc86ef00b904ce0488645000a019c19a863702521b5c8ae800500ce0cd44ea40918c8a18fc0028067065e1bfc19a83370c6e123424584870dae04cc8e586370c8a1b5c10289d5012104ce4ca89990d9a1bbc73591ca80e31dec759406780e2019c00286450c7e0814101836125ea25bc471843b023a048437f89f30dde000c78190b704c6268419989cb0f622964060c6cd041d02c63d8905680e3019c1b0845300e2238c002407180ce191431f86ff00e20d8409986370dae0cec06089fd2a3e269c3778451141202c488c407180ce0d8421d813300e21784100822d08b208ec1a88102847700144b189c122ee0cb445f89950fa65322116c5e110550806229836080e301c4099c067000a0804099420f8bc2463a099c0050c8a18fc4b788e30dfe0ceca7d8767026501c603380050c8a18fc31b807103ea083c100836111c6114437f89fd134e1b5c50e951f0dde0f6488c420f80ce03063d885eb0bfa1e140028013004a187c093829920f215748d5407180ce0014100896325ea238c07694d312d1019e060807100ce001410089630d9a1fea033c07100ce422448c87d32c1a030411686eb000a080422d86450c6e004c01281f5041e25cc2f586d708823c448d5847b024606b44ea8f0c845b01c4abc806680e3019cb0680050dd608b448a88db0e161b0c0388987139508b67c8822d13e5083e002820100ce191431f86370c9254fca108a7e8183001410089cf2c1a08b419d81330d5e1edc31b86450dae27549f64067ac1a00140608067026608b419d8201878601c2099c0ab041d019e0608a5f2c1a00144c6822d14061bbc0338133040210fc4f34067800a583452f822d14061bbc0fa8a9b12e6494c228833b02ea048c0334201800a583452f822d14061bbc3b8847f10ba225c82d820112e611443d242018c222a6a099d60d000a0ccc1e389bc8183583400280c1045a280a060ca5f2c1a001417886ef04760cec4de80c1026604a48af960d137a297c19d80c10efa0804711807e8267081410181330efa41fc7748263215d0306102820707920f441eb80c11476288c227922484771bbcb06800506660a5c033c0670c8a18dc02e89e6845b081410380f929a9017636b805c842b0aa4a0c4071840e080c0738070841f1034ac240678412080c033845108060e1c10282030eea54da100c005090e139419d41fd8d6642c484082631dd907461028203218242641318f1282f31b4c96e93d8826b4f644d74133840a080c861909b04c63c5205cc44727b21b4c875409b8d9a463a041c5e7135d01fe22991ca80bf17348e5403f8bc245bc1c0400b8f6a0a444b94005807e001402f86450c6e114c36a800b148a1b2c6e091cb08aa0d84316400b80be0014005808308a600fc1048203088201fc1a083610ee225cc23f8f110806215c1c3918b0e3a4fd4a7185e514e1020e229808280ff0014229803f0016017c192807f0f6e1e1423991ca80ff004c00d89730f6250740598397135e26f436585e708b6227a01fc00b000a017c01f807f08a6020c0f8836112e6507447d86cb0ff5020e1b087b680ff001402f86450c6e020c4f984530daa291403f86cb0bce03442de836114bd020e02f8005064a191431b86d500fe) (q (ReplayFast.packedGroup 6 0x121e24d849d092606842434493893612742b28eee890f159480f41d5871a127425085f10af61f3445b81d488471b4c28c41d58be207521c6c02706be2a2c1c68a9d06be126c250849d093e4cf497a860508ea05b403a837b047e296c22989e3084607c44ab80f51502017c2fb85e70da64dac2bd80d1113a21ec28c442386be181423a823f08a6278c7888a1f06f6296c1ec933d02da128424e86cd09021e1c42a85b32c5d0eee02f936a872f1edc13a438d86be3c4450f85ed0936127424f8a810bce108c4ab8397071a296c8f980d10a2621e42498e2b077638ba211c5e706be3c4450f84450bf24d744f186d30846296c22d83d923864f62211c5ed0936128424e849f23e6495423380d101ba146402f887901ee226c4f681e6872f0d7c5408f11143e17b41c68a5b0aca49521c6c5e706be126c24f845b03e2537c14289e310ae45e443d848686f71134233823e804f0d7c250849d092a17e425784b90bca009c4ab84e509c2171c1bd81f114b6119c0f5816d0af60e5c45084df10ee108c534402786be2a042f280270b8e17341c684e988f2287a1c6c54b239a126c25084512b2a28b494d84e9111e155c0a2838d03b210b421980dd296214e2274c5f90ada128424e889b092615ec26981a109bd009e2f2835f0936128424f857113c61b4ca198a1f08a2531c0ef814501a2155c013851889cb0d7c2f285f90a9615b424d84a1093a13841bd81f114b649540a28557111e124c26f85b089c3152c2b6835f09361284269808b0926287c44781490aad12e624a84e10ada152c27285f90936128427485e5097113ce100949889cb0d7c24d849d1c56139469d44e986be126c24e901f1d42139627885b089c30d7c257849509c2178c54044e18bf2152c2b684e109a60dee24d84a1093a06840d3837b0af513862fc849b0942124c1cb888f033a155a26fc4e309f634fa257c5dd092a17e424d84a109be12bc25cc493072e223c25c44af8a9615b41af849b093a12bc7178e2b09d216c2257c54b0ada0d7c24e84e1095e38fa270c4f50a9615b41af85b089bf12542ee85f90a9615b430588b30926134e1af849b093a36cc2578dae8997119c0109254897f1d049e9449785223cc224ac35f092e125454e4497892e126c250849d0be2177430488b3116a226c3a0857b0973066c2ab4497892a0d7c54e85f10bca128424e8479092e231c51287351166226c2bd816d02e228f423683ed109112be27185b0894b2214292449789421274a0891fb118d125624e849f267a125497a44898936128424f848886bf08f41af449582da122e076943c86bf0d7c24585ad12e9124e250849f0bf2213a245c49306be126c2508495091622743a085570bc6291a245c59d06be294c24b8a610bf2128424e857b02da05c42ff848a892f1254249859d06be294c24d84a1093a4cf40b685e50aae223c44d85f70af512562f5849306be05140a494c714190b06250849d0581124e1af823d0b462932245cf45145512262f18513004e155a243c0d10a250e5e250849d072d0d7e2d68487074e25f42d184890b3a122c5448a8f0bf20d7a245c4890b3a0e9c53c887324a60e9c4eb8a8513f2566c2f286cd092a2442244c3a7093a127c36385a30b3a28c45398a7902e25364a1e44878b5a121c49183a912ba1b1c49c85ff0942127424f847506c61ec43d6856912a21b8439a85f702e2148ca1d8580890f0ea42d585ad093a17fc24484870d8e25c40f887b106c6122c8224487931e28f4536944508da2a5c2fb8486891316ac2d683a7091214cc4be87b103e24112244c5ab131e29b40f8808f07a612243e8448b88ea4bd499e84cd296250340a7934f21b9122607680f112be28121afc49d093e0d7a243c4a1093a127c21188752402226c29295c70af51216229921301c20774074824e88f3126c25083810e4e49d2160c2c1267110ae99e871b281a3cea211c49b093a023c26f4407a402223a1fac6e107d71ec426643e5a7ea58d447f43c788820f163778f9487870ee40f543bd82e216fa1dcc5eb08a6484c1d8c25903b90e9e22085e7074d0eb61a695c48753116c1b5d2a911160daa1d3c49b093e1b2c97f43a3a78e0e021cbc2c1113a15ea1c7d3d90da6241c43f851886f722741bac7410aad0dae2fd849d093e1bac29143658bfe17ac30f43618dd62a821afd0890dd641521a8c6cb28450cf673788a6863b02341ed81b686371124943431181e211640fb85f3141e3f5c8bb8415107e22ca0f7c13503dd0c36186913309b2451a186c4dd09b644a2181cbf10d9e2ed216fc63d0b6e279216ccf9112321f4c8ba42c1893e12843fa42bd8702208c48485bb112e1a2215cc441238a567a155c09525fa033a14ec15101290a6619282f4851f17fc10081ea850f10fc23d413d827a176213fc977194d09f609182b5019d09e6002816b01c22112132c0f9063909863d8863484bb235c46c918923164aaa08bc36511ce085a02dc1170f310006000805a84b70004510425980021d3a129c0011261093e000893e848700043d1421b8002086a11fc00111a108f600088ae812b000404a40158002005206cc00101b108ee00086648413000432542078002189a102c0010a3d080e000851c8403000427041d1800212fa0e2c00104a506ee00084a482f7000424b413580020f92099c00106f5) (ReplayFast.packedGroup 6 0x4d44f289fe87530cf41af84ff25de13a20a9c35f03e2054c4ab8603108e0ea44ff44bf89fe158c0f6807f085e033a1d4c4410a050dae1d48a5a82a70d7c1e99445146d036e1af8a93097e0f2424d849d01b626242cd8a8b09c2287c045815312ae52cc9fe953b0db602548129031098a575206dc35f0a3e12fc1e4835f08a2022c2cc80db12ae2a2c2f2836b14b6116c1e983dd2cf628dc4dc89e30eae0d3419980e7238214f4ac086bd000e093400d436b87920d7c9ff89ff08c20daa25fc35f0c0615740a284bf14b652f4233837b131207ac545816d0aca201c0d844bf88b615740a2835f088211f442b8741097e159624d84a10bca155a2aec35f0aaa296c2cc8a8b288a28dc22085e508f2579450f885708a2022c8c581d912ae1e440738a810da6278a2aac60309361274379846726ce03140f58209009a163480f43718b26165c1b8455181a24fa22a3c25903d5125e06e807e874f115c276438d88ea1d6ca874155804e0d7c1c683a702aa2a4c1908a5a82ab055452984898f66125a0aac7510bc253ec97a86e101da17cc0aa43a786be12241d38a9312ae11041af8475267a50e40ca84b1131228dc4ff83d324d6215c8c593f515010e9e1d38a790bc211d499e9439032a25f451885f303ea0f4c0ea44898a8e178424484410942127c50c88bf0fa611fc20e85f32639151e244835f1526022c28fca1f06be138425fc599151512261af81f703e22a4c2598988871b009c54b8a8506be2a741c6895d0bc2126c250849f097e0344289887d10f621fc44988b5120e2864530844d09122a3c2ab8555028a1c743938a2507fe0e2c1c4842d091e0b5c9ec89e8897f0e344ae835f153a12fc0a281d926ce114c53089e909eb07dca6f44bf86be2a742f0849b0942127c365851110fa21fc44989070aae2a3c244963314c10e361af8a9d0bc20e34530835f153a126c250860308ce1bcc1bd81eb296203b4547818f012a057c9b384bf110d0e361af8a9d288a28f42d0898f03ea0f4c1af838d1539122eae893d8871b17cc1c644898c060dea211c547031e055c924415f893a127c2f9852482ab127424f850d0a55009e0138155067a057c21184890be2122c4a284938936127c30491d1116a124c495448b8be20cf424d849f0916291c30491d1116a2734249c87b08a65054289448b8be2128424f844109e91226211835f15020e9c52d442382be0cf41af849b093e4d9c06884231502144c1af83731516126c250887910fa462444985550e3a1c9c3de8a1f153a19a44518a368847057c9b38373067a108c92a85c7093a127c26584670915108e2f880d10936128424e849f14e6144c43c889b0af60b060b684ca82bf0cf424d849f028a057c21182c101a212242f8851f092629ca28fc4890be212de19e851e89130d7c54584891501108e0ae815f06be108c0af815b028a0cf424d84a1093a127c2f88551129629340fb931d1b5e12dc6d945518be2147e24d84a10aae1d049d444238b022a2a160d1f30b8e119c35a4155804e0b042419427084e109407180dd02a90cf61af85e10bce2a020aac15509fe07440f342c1804e0b042ed85b30b7217848d8833c858315440a8815b028a126c25082c10aae223c44a889b10fe159407380dd01a20d7c27f81d1271a147c211855d150115960ae835f0aca16062708a1e8acb05440ad849d0aee05b42b1c4ff0e290b061af8a8b09fe140497a8a33151e1cf4160455186be128424e8551151629cc2f8851f03b20094229816d13b615ec8fa93d88aa30d7c2a88a810ac6038c06e855d0a12296a2b1c35f093612849fe81d9143e114c39389e30ac3155493993aa8abb0d7c24d849f01a2038c06e80e703a2278c4a086d313fe1464417942c891705b424581ec8aa317c4250849d0a3e4ff40ec84530aa222742bd816d0049154624d84a10e82462c2aa8727142a4f644e3451f8be2034407180dd01ce07444a0933d0a3e2a144eb89f905820aa437a873d01523cdc518451f893614744e189e9248639c47c8451d8936127c1c7450983a2132a25bc4e3096d108e24d849f139a108c523433d86be2a2c19e8a1e89ff03dc27f4501a882134c27fc0f5000913d60fb931d083a3f5a272c471026a079a270c5e508f10cf624d84a1093e1794393833c892b074499e402786be009c4c484950bbe25f224ac35f1312127425084950e6a50443e688b70145125624a898f267a05b423a835f131217c4250849d093e15ec45087cf0c0a53ec0f686e101da14aa26fc4d308da17b40f381ed031a174404a82ab0775134e07b9434892b0d7c4c485f106be262424e849f0dd6143429142c18be2128424e941105821f3420e941a890f105c427438d8bc207562208494804f15b41c685f103aa009c0b8848709be07d424d84a1093e1784220931d092a134c6d7819f0aca35ea26fc16d149a28ac23681e70bc2137c0f9893d26ba27348e88a4689bf126c250849d093e4c746d78db309c61a4a25cc3d92cb5129621e83d9092b128424f84ed083a4c72243c16d090e132a249c4950c11121e0b684a5092611340b88467271a07ac24385c701b247cc51984af823244da252c44d0092077c2338020892705b40b885f109264e3224ac6170a25124e24e849f01da121c06c894b03e61294308448782da006403c807700da121c0b5886d1465)))) (q (q (ReplayFast.packedGroup 6 0x2c4c58f86cb02c105e60bc87b5098a05e42258467074a503c55943a588ce12441e482910b4642fc57c8b2514262c1a0bccb2b02f20e943d98b2c874b138c5954179898a05e41938ae906622b14225846709220f242718b2d267a4bd426694a702da03b4370873507660e9458344e3898a05e41938ae90dda118458f84e18bea4fea262c17915b21314589833f0d9a058459584e109c61ec459644e395b213149ed8b1289c31b340bc95e909c105860b084e1a79e2cb2262c4c5047a2caa262cad9088e1b34262848916591316375820e84ab501c12a807b2719127e366933283131bd40134179831216b40bc418982f2062423a933d25ea0ee424f8a6f281a090c9599078893f05e43638188849f17ac0ba81dd00920e8a0c4c18916262cb40bc8ab30bd6093c57c83d9093e2b64229921303ba01241d18b07068e582c2d18b24893f062458983d908b61d2a127c189162605e455985eb08821144a63817502ca0e8c58383d30802038458f824f15d257449fa440188a205d42f594c702ca0e8ca908a4f242d0e8e236828f018a4b3a0c4c23d02f32cac1d18401162605860c481f5156618148d38b0702c22ba42f08441093e2b64154817915f2574c1e58b2524d6509c42b80d1163e47e4369942c893f18148d38b0702c24cf497a847508a6483c592849f15f21296393834707963d640a2955f03b1127e97793fd018a0742200c3a308d211348ad43a396562cb42008ae9093e2c4c1d18ad90bea129225fc6d3096f4f643eb9448894b474458f43a3831207d4559845b241e04cc59283a315f1127e2008ae9093e2caa250c45f2665127e5968b1f0bbe11942548b1f089a0ffc89b8af9160e1b2c22292c327c905e69fe80d102f22c7a24ec0ed09371bd47e54401965a118459585f5163e1b2c8c343ef88c60fbc25441898942127c589849d0b5a2acc23a84010b6617bc2f5849b267a4bd4a5880fb0772081c56c818915f1128620085fb1659127e11e849d880217cc5954493a8a62422200c401165617fc11e85eb1626124c23a85ad267a4bd4a588ab307722b64366849b01f6081c57c83d90902216c46d80b6893708f499e92f507720cfc24bc7b12015124e2008b2b047a2c4cabc8b2c88f304fc1b3440188022c4c22096a1163d10062008b2d0c0a1784303837b164a45dc45988b510f6462c58f85350a0e1b2c6db85110ad6499a200c5e1163e183c45991890e265a821b3c07b032d02de3d894e1016d070e19383ff2519058699e81c30c0a11048d38b0708ae08ec23c83670f1e241441e816111c218148d38b0704760f2c1e88af9158a1004356872b037654ca1b3c605234e2c1c11d871d06ce0f2c1e88af908022b121b3d33d088218148d38b0708ae08ec23c816d0f2a11ec012871d08ae253442a88571082462c3c886570d8a1b3456c90b915f20d1c4568721073e1a1c9744161828a05841b38af888f3179c58f42f9908220cc22b823505f1101e04a929e810b1a6404243a98be65a820c1c44b03050216905808500f247f21ccc4ff03d90e3e237875924710dc6a7d85410c0a0dc48fe436b88ce180c2a386f2867b1ecc13a41d58402079a0c4c3d902bf1b343c3415988ea096a0aac671097a5654399415387960ae206dc6030a8217b40f481ed0e9a01fc21893ae804f0aa40544025804e055406d833d02a600942d089230bc217d4a22897102b225d437980ed0c1222cc900815e82b3117c2fa84a1093a127c0fb931d101207546d983990b1a365a012c159004a06244b2835f88a648820c4c159004a56d44be4025831250e4a1f8025085a109407b81dd299602520acc5f5028a12dc1af85ed02b2059c30184ff03d2125c3a6435f9306056c0a884ff287d054e19e85e10bea126c250849d093e054c1af931d1b5e36cc27187ff0aa90d7e2fa81f306be180c23386f306f607ac4a5818f09c224d41b5814502ca159409a888f0e4624ba1b5c9450bc2124a1afc35f26ce038c1b5435f86be01241b5c0dd04110d7e8f985ed0b8e051424f944508ce1bcc25894b101da03d4101835f146627ec22f86f515410d7e270856513de1c8c4474153867a0d7c270815303ea07cc506893d0c0611442118a4706d6077c0ec85cb02ca12fa1b5c5e101a2039c28e89cc82a70d7c270854b0bc217d4250849f263a054c0a28731141a114424d849d1b5e36cc0ec84e325050d7e1b58a4d03ea0d7a1b5c59906790d7e2f084a1093e17d498e84170c1a22d48c5878f117e1f4c20e88090c5618a431284a522ea23b4394433d8bea29e419e8a1b09c2111454496a10bda0d7c4c281f312a215c48e889de86bf1784907835f284d0cf62fa8a79067a3c4454485e10936127c1b58609116a21ec3a085130aa215921b5c5e114a607d40fb898512a24ff4a59835f81a214744ef433d8bea29e42f084a1093e4c7420b96a082a7126c25085dd0d1a1a2206dc15506be0dac1af8155004e2a4c06d8153297a26220a9c35f0936127c0a98a5b067a278c30186f308ce0dec07681eb1516063c2f283a912ae101c9b380d1071e2a02203c5e506be126c24f81450aca2254540887f0da6035428c43a986be0dec54584672962127424f8847012a27fc9b385fb0dea051429584070ac90cf61af815314b60d7c30186f308ce0dec0f58a8b031e0ea44ab833d06be127c23c8a1f25de) (q (ReplayFast.packedGroup 6 0x3b424e8ab70f0a11d499e94b1094a2a9c030955f0be6141c0ec836f254e1b0cb1988ff2402149c3708012894b11d411f84a515611446a228aa908a6180c0f681e90cae10bc0c781931562198400280e925de07645538727028a0d1c1e58f58893b116424e8aae890f114ca22860315562bfc58785df0cca192458b878508ea4cf4a58823f1622196c578955f00c207641b785f30a0e4a9c30486c3116622d443d918b0a22499c3c8854d090d1926555866501da2b8ca228aff08ba1e543244665a88a2bfc30181ed03d2195c2178b110cc201fc977865b15e1198607080cf0b9645e232dc3cf142519562d081f303ee2d745c3865507662e3a32bd4b701b5195697a875101da53ec37085548ca70ecc5c3464b87962af2324cae3162e126c58746458dea46647c8416b803200340b5463788f20c62316c0e9000918ae37792d68b7702341ed81b48a3f17cc07885198dde47921e2d1df06ad089e23882af08a6194403284e5026a074411381ec80cb05fc0a8806485b31b3c385422daa3a244a0bcc44b0662473a099c1330b5a0b62099c2d9026611dc3168373045a058423286270c96191432485bb0836117c0bc422d82661ef416c41338a3e0f1411682d902c218ac68e845b0a321944099920f196a345c46283cb07ae33745fc8001288118ae0b0823b0ca2146628c8c488bfb13942e781512469147e28f83c502c207dc2a8c7b729fd147e16c822d02c20f140fb85fd0ca208ea1e2c22d0c6e0b62116c22d0c56323422083c51a2108b631582d902c2147c11681608a57116c2a8451f83ee55cc295422d8c0a469c11684590a3d194622992b0845b07dc220822c8c8b113432245bb8b764f2a325cc4b2ad6344a324d40b081657c231bc1610c6e30bcab58cee8c6f33ec2f98133241e328401f8cf48c5b18ac31b862c8c834b6c469462d85b232340b0862d18921ef4a1b8d1c8c5b323416c8d110c5a32d422287bd2726347231bc6370c8119168d3861f2881185e30b83568c830b643de86db0a6a1c040c085bb22ad18de16c81610c5a0dcc3de86371902342c6898cad136218fe8ea83808c6f060431b83b310d2315a31bcc8f01e21552316c55927fa0574284c0e10a1118ae67d8c7119de1b2c3238cfd25ea03b42bd4629864e1bc2313c44b064e493a312c5e10c1e47dc9ec42d5859a0b5421c461f8b8e548230bc63b0c821bfca7d45fd8db624742ddc6cb0d9a30fa2acc15b01d24d9a16cc2ff05b205842ac8b9a880310043e545598bd655ac5a9921308a6121407080e903ba2d8c121847507662ea2200c6e1283d0cf63d8823685b316ec16c833d05fe17f40b0840103e2156442b918b08824fd48be8d128ab312049da85588bfb1b1c2fe8861267a182e0cb8a4f027241e22e2c45b08ae337a2ddc2ff05b212162f584848b6716ac2994237abd2402a012c025046d166e01287ba8b2f009497444978562080216cc33d02c211dc17f82d90db60cfc0f88497088214ac42b918b27ea53e461f458b88a6093a2c0c0f10af71bbc2aa42d98bfe05842f58453049e077caaf8475030207c42208f951902334416c8d128ad730247c88c4a8acb119422582af26ae1f0a2aec6ed0aab1b2c7ca870b082a10448ca45178d96179c28b887910fe462448387c525510fbe19883ee87734a0c79f9078867b0bfc19e823d12be17fc23881eb077230bc07687cb25a61b84a0f8cfc8a8f1144127433d85fe08f46388161047a0cf4a848c2e867b08f42f5845322f2077467780d101c203a42f386cb048616f423a8cfc85ff058417f833d174e33ec0f8808b196a0f64220848110ae462ca9c435da31658cc93485b906b90cf617f8161067a2e2c22081f70be65a845cd452ba4664ed4647451f88ae319219ec52b02c20cf4274c1030a3e242219ec52b0a8e11040b081f30bc21cc42aa84e90be618447eb88bf08ae1f4c19e848101be15661ec8cb68aab05840f98547075230fc0b081f307521784220855503e612e465645558f0a1d144648cd0875311041d4454782c2151c1888c808a8f07cc2a385e10d961cc444f855188b2323a2a3c44103e61784365918f113e1b8422c845729f61d4c632452b85fe14aa29ec45d063d14ae0b081f30be6184445988b510f6462c29e8ca1088a14aa29ec5f30bc233bc36596a10a0e51243c58511082e034442794f30a9a33d2295d6a119dd147e44b8a1886231bbc188451daada1d140cb433d8c86337a181ca6f0ab10bfe0b08303067a0c0c5d381611a3a0bfc226828b17f2035c046851918920c9c29a8ed48a3355ac68842ff8606119c64684610dda0bfc68843b38fee222c7c8430389120ecc1818ba90dd603045a981c3173621a45b940c1888e0302181c3b30606144e452877f0f85140e07e809086070ecc0b0844d0516035c0f981610a6a1b6c752903d011a0c0a274c4c518950ece24483b289c3184407888b310660bf2148c7b305210ece1d98b631752118437684e117350ece1d9816089c71114b5044c58be65a521d9c1f30bc20ecc31e8c810d9659e21d9c1f31a261b2c0c0886286ab0c9c2a242d3a3920b9400e835505a505e66118c9919a2335c39391d682c313140b08b2b02f22cb41d2d33d07724bd20bcc161165605e42d68ab282f305e4589845b02c22cac22084c508a6093c58f8b0727ea0f4c8e1416182f2) (ReplayFast.packedGroup 6 0x22cc33593bc82230354088469d8dde0b6233dc63d19e5170e301959d235e1b8434e449b83262e1c2f9969509c62d2c5b584230065064e2e181f503ee511435f966d03262a945ad842316b20f2c462859916c1064e35f85c303ea51140fb8193155e2e7c5be84231f222dbc48889190796462c3e983810d7a2e649ae8b4e8327170ca2286bf2cda07d42f081f70cf6180c0c986b501ee03d404883bb084a038c176c07f03d5064e21194450c06126c07681ed03d21094217818f0326025431681d900fe013c36b86651f2224448c593d92c661b0c1768b4907962d1a36bc441091649ac40286d689371b7424d86648dbb122c24d86d797062ddc5d28b570e4e0d1c22980e727ce3d6235fc5c303ea511400992f50c96166437080ed08461b5c5b08b5f0d7e2d6236bd63916fa2e64ae98b6e8d7f0e7490e83808d7b10fc93545418c06150435a944f01ee046c1dd448b8882122a352c4471f291a6e34d8cc28b87181c2e1864b08461a9435987b68d6b17b430180db01c61d32359c423288a180c2f0801308ea4bd499e86e1296203b407a818f012a0eec3568cbd193e196c67646ad8be61436286839c8d4b2e1c3528b6b0be6004c97a84450dc203b49fa921d23c9170e05e86a503e6178433d80bd0b86166421185f50dba31bc01f8c508b8707cca228b171986108c652865b0b3233e2211c60308461ab407180dd09fe01fc0f441498e4e0f3c1a381490b851ab630184230cc2158c03f84ff0c591a96a228603170e2d745bc8b8f08ba141c2f986f50f3a279424d8911155603b48c581ed03d24f64212818f03262d2c04a859904f207645c4820307022daa34fd3a50f391a76076839c8d3733e432d8ca48cc311440b281d88c971984007864a8d0b2c8c3768ae48cc3003c34d81f303ee2d2c5c3941316b90b7e33082df0d091a6e00786070d330cfc2a2469196ae45d46134685980619d4636467b801e19ec0fa8b0f162e56d4568467b956e2a8cada8aae8ceb17cc312462d83da10bc316874c8cc331d432ecc33282633ca325c6070a6a0cfc32444ed888213b2324c6db12f243821b8c1950eb60dc22c9d2bf045d121e38c848684a313f4785421b864e1a8c128821a85cb289c172451b8cc65442159d33f05650b2e94c8550821b1844165810c85670acc37f44f989f23b8c13190a889f309b476343c581e228e20d2c1a51d09062e317930e81ff13e4174405d88ca112c28d86a300ba477c8ee927b0315017623282af2592146c00c83c4801f003c01980ff07fe017207fc0ff0c0e14d48228033001e070c19087010c0e14d4198859901fe168481f859f0ef619d405d951902e50b360708208819f00142a880ce84f30ac4330402d805a112c166886a801f00cc225860308ce52f40f594b10c8e063c9b38279009e003c1578a00801f003c019456d810e418a2a9c74515fd001e0c580068a631104b50451188ae2d6a023d02d2076135c26d9021008e3a92175c04723510ace15982ea8a171e1415789be89d713ac3258aba89d70f5c1e88aee89871b2cb19439d8be647921abc2eb05d2013c0de40698c5e18cc318835724ad00ce2cc803280af188432486fe806713ac3a8879508a603fc303856d0b3e01a42c680330a62411481687730ef61a14820903b0e221cfc47788f5115647fc43888cd00ae408479f928303b1015e26b969f0726130ca33825f1ec6015c9cb8ea4822f45548a98f892256154c32e8711022d01a62cf84eb0ea21e5407f86070ada01a498f80330a623fb48228f9d073a1dec3bf87432076404447b882525f101a62cf84eb01fe142c94186070b3e14c43a885111f3a408481680330ee61dec3bf8685208240ec808871109ae01a2285c6010ea219ec2c940cd8d7e0334285468d95fa1a1e1ec84808cff217444b94ba875b0fb41d6467b8b9245e220bc41712cd19e633c86108ceb530452446718ee61dfc1c4466f8ebe1dac1c442f3805a0bca32cceff0cb21c14890466b88c259c2323c0e10c8d199632a8b8307962dda32bc19d033e3c1488983f7017507be23881ee8cab0f4c1ec8c9c857b052415e464986ae554a186c30d1249191e074807e8c5b172c06742dd855e0c9422982dc8af710f4348455181c218b224ec5dd093915366768381193d1446b11904489d703fc3038550894b10bca5881bc8943180c23881ed03d6063c09a449d8bbe343a15cc3cb0e4e0ae21cfc235073d121e0de843886df17cc01f420fa402147a07fc603288a114c07f8471055e07b40f580fb00fe03a497781d922f2013c2e682ed087213ac06140ff890e03fc1b786f301da51141908b2316162bb422e86cb0be6141c3778a07041d0dbe301846703d652c4379837b0bc2114ca22849d2abe47cc9b385cd00c20dbc95386c30c8e1284570449d893a2b9c58e8af7088a4c1c4d8449d8bea00fc36e8ade81ff07cc243849d0949003ea5e860308ce07ac0c786f308ce52c422980ff2abe003c13c9366894b1bcc07694bd06422d9c2bd8b9e893b07cc24385f50c06119c0f5818f29621bcca5e8453288a127497781bd2abe47cc9b385cd08720dbc95386c3298612845ad449da97a12745b7896d16b1127637980ed297a5114222849d16b62d7c22f86cb14a91276301837b297a23a44b68b98890f19542d08453288a180c24381f5154a2abc55485df0a22))) (q (ReplayFast.packedGroup 6 0x462c9ec456b83ca17d42ef80330eb617d437e8c710dd603e416980c1185d07962fa85df0eb600cc2b5844d03ca1dae481877f27fd07962fa85df274a07923b3c46701ce15c419a93670b8e12a4a58923d03d515ae2fa85df0eb600cc35986dd0bea177c30488b3116a46248c593d90ad51b7619780f909d1101e36e828b080d1d8e2f885df0eb7182445988b5231248042b7c5070dd6474c95485230ade10743fa41e5a7ca07923acc1e9293204aa274c46d03da079c2e384e88dfb177c472450d81f254c44a044e989a6137c0c68095235604ac02181da83cb3e4463240338a1a0dc40198b870dfa003c5a784e9155d00ce286803303ea1bf40078441288a1d5c1e981e48eaf2c0c2748c1e8e7f0f741ec8bc68e070f64381403386e2143437e800f006612ec0f984b1161d1c0e1e98c968977131461543718a1a00cc1b88703001e2d3c30192bb01da030496986e109762e7a381c44d0a1a0dc40198465065e12a414583ff167a2dbc2038f170e7e2d3a1b8c7030a1a07cc37e8a1706e11d3e08187438be645ba39fc6db041a1b3483a47038a1a1c0c1908b9f0bea1bf40078729ad2a2d3a381c321006612c4007850d0e0613146214703806612c400786030a1a181c22692bb0a6a0a2c38180ed01ae3a9404692d317611c8e04683d503691c7e0468ea485070a0c5d8466ba3ee040a286c6030a1a1bf4335871f006611c40f680ed0e46181c29a800f0d9e1b6cad390e08e3f143437e866b0c0600cc23881ed01da1c8ca2285072ad62aa438f8ab68e47511400787051692141c1908b570e3f117c1b04705954607dc5a545c3aad62aaa286c70500661bf4007832109761b842e181f503e64bd4b3480ed0a19170e382803309761b8497a80ed0be6170ca5d47138bbe1b2cb3b47118bbe07d43214705806619ac0f986fd001e181c29a86db12f245743db828b089a035c78081ad0efe4432335c6fd0cd51c0e00786db0c0e25e448e46fd8c06211c01946e98be652ec37488bf08ae0f4ca734047888a011a378c20d2c891ba63128c26862f0abc41a42d388d6114c15780e706520b4c18b4407865e0abc20346e5889a57e494c80948dbb039c172404788be03b452a403380660c8402346858dde030214fc507053d1636b3986088a1b163447f4047808e00cc28686dd0d0a2d7c0f98ae50846180ca228c5506f6318432d8c7e8dbb14340238033173e07cc59184230c065114658837b19aa196c68746858a1a011c01986dd001e1a145579437169d1a1637980ed0bea07cc1b882a90d0a02a236ec0330de603b4a2284610bea143437a879d122a20dc36e86bf066e0bf496b8c1f046a2ec235fc4670d7e4c3236ec467066a527435fc77f0951143602380330d7e14345b381f315da108c301944518b60dec634865b1915143601986f301da17d42ef86eb0a191b5e3528b568dab1bbc28646a58dde1a9235fc0330de603b42f986ef23ca1f3c45c869b8be6177c304467b81da157231ec5f5274a1e5a203c44d01ce20d49269366808f19ec02380330c7a1a6a023c0470066181c29a8321080d1ace2258335226d18f633d863d0bc21bac4a386b28c7b17d401984610dea1e7448a87cf0c7a16dc37980ed0a4d1acea228c608d370c84642467b808e19ae00786db0c0e1b2cb11903c8ccb4adc0ec459fa7b22b72023c59f008d170e459858da4020e72231d3d91819011e01986070642119c30186f303d6063c413852f0e021dec2c684ff207e011c0b944078e021bbc81f40cf837a033a17cc3d105f10dfe008840680a709bc029429b87b20a6a165c45305950bce1bf82f28637118c18d428f88da0a3a2d2c00f0265016e036805a85330abc14c428388d60a0a172c7c3055e1194193844b05c90b2621f82c885c706e42d2417b85c605ea251c0ed0151126e22c845718c10eb622c845b15d90dc60078ad485c3116422d8c8485bf22cc8c4849a85734f6460d419387a6122a02bc5df0bba2e62019c2df0326015c15c8033190a17845af845b0bea183c45f87d3050a45d462a83ad18c100ce17085f300660a3445988bf23121f4c7c8864b188500ce2f984590066178430788b3117e46243e98f91050a108c65842e1973e178425142b980ae0b7c0c982b90bc22d7c2f9860f117e1f4c8ba8c6106e231fc15e83ad18a90ae616f819304b717cc088c5e10571015e16f819300ae170c088867b0bbe17cc30788bf0fa611043129175181a300422d82e1050a11f423681950e6a254c5ff411188b2096c08845c380ae064c16f86650cf6177c2f9860f116622fc90087d30b8618943354691887e56da33dc675168919960c982df0bbe17cc15cc60f117e1f4c919405783260b7c2ef803326ba108ca2280572cda096c15c9573050a45d462742b996c22d6415c8b5a84b7511421185df0be6128c3078665117e1f4c220847c80af00cc2b885cd08a6039c0ec9445084611d499e92f504b6004c0c7804f00a201a402b80ff0c72048436a88ea8cd745d4600411188b2177c2f984a30c1e22e445f87ef0fa60444142864b18320eb4348464b88b25662088cab702222d5a24dd08916cd0b7e2f081930c960b7c33d8c6c85bf192c34d85f30326126c16f862515a1126e32585e10936064c2cc866a8c97126c359864a8d37126c019935d0d66064c2f0866ba88a108c2f9860f0d36) (q (ReplayFast.packedGroup 6 0x17842fa82d3136214f418ec44725890b4e2f093a4805b178405080330c0e147421a88b32312228c01687b70a3e028421a88b3231222d48c589b1116e021c0818731185631b416980df01422c3c3038c9f0a9a14d40008bdd0b4e16ec32b831c805b00cc050851d086a22cc8c488a3116a462c01689b1020631842898c1e805b113405080330a3a10d445b8087116a462c45991890c0e26c4081853d0a8600b46028ad511e214d45d880d70e3d150e08186070a863014609853507e60a2c80883db1761150e22683ef03ca31545728bbb011a06de1ed81b68a7b1acc36e8c048a3f1cc465e451d826614743218cee8a3b131461f86b30ecd137e37688808993244c3e691b685e70bcc24cc2b50009125e226890287531144184801f0b22025427f81df0b8e18b21cfc1710e7a46da048c4d309be03d404883bb00be109c07180950402150a041c44f08da0fb41a6937506120e1caa9958105e6020c1cf40a1814207d41d444358be218321b3c4530869092e23a8785055e55b419480f90e8a47f41b383188143028412581f309321c4a1cec60508ea555c97a438b88a60e2a13dc1710a79092e01980a1049609ec24b85f125ea03b42ef8609116648041ce84998dc254ca24bc84b185d11a606883ba849702843c285df0066092c2348497026617c423a860525ea4cf4a5880ed0a3a1b54571449781424bbc22780e702b20762234c24b014200cc229846902662bc423a8605047e11f62538b1088d302842ef8033062e4bd4076875329f61b84356424b814200cc125844b08d21e1424c860525ea4cf4a588197027e142c030443581ce4cf497a8a6f00520762209c77f0d150e2e23a8605047d0c5e0738453267a4d74537866484f71224050424baac60282103c33509510606100933c8143060405080330202092c09940a1871606040fa85df0066028413d8435062e17c430688b3116e22fc44d80870fa6104c1038add0d222c2a103c47103ea03e40f381ed1e2205b4a0685c7040e531c037807b028a06c41e483dd07a62f6466d832d0aee1304a9e8ccc882717c40fa860d117e1f4cb36847d07a6104a23ecc270c9631a2209c5f103ea13b218bc16119be312c1e9843f062e17cc2094435850a07d4374431783ea171423e885d112e211c2f794ba850b10fc21e8c1884f7177c142827b03ea0c5c0998b0b0be20f4c276431788a607d407383170be2183445b88bf010e1f4c977857103b2171c0a2815709fe158c3ac816d066606c48ba83dd17b10c5e073845303ea337c1e992ef03b245d40a2815710b215b42b1428584f61954142427b88aa115cb368b0b055e0ca407c80e70a1a0c6418b827b02550a160fa85df050a17c4276428583ea058465b935d05363462050c38b030207d42ef803301420a1421a84970be2183445a918b08c6167a24bc16108c703e442384d31282171c2e8818d0556081a21ac0a103ea177c21a85f10c1a22d445f918b0fa607d49198462886b07d42ef8c4b0a5617cc21f8fd6850b00cc0c0838b014207d42ef84350be2183445f87d30d1a07d414280f909d20cb424083dd0bad0a160fa82850d0e316a142c4590c960a1460c4435814207d433a8c4a882710fc0fa85df0a563f5a16ec0e708a64bbc8bc81d909a617340ab81bd837a4892158c2dd026a0a62050c0a10497177c2f881f50c1a22d48c585df098502860fa816101ce17cc24b8435196e53cc68c8689117e1f4c20980e706660fa410c91c102960ac410180a104964df224bc52b05a703e4169443583ea19fc1424413a9922fea1cfc49726490e2e3888181806606041cf8133288615ac1c5420f841e22ca1c5c5df162e132445b8087116a462c459889b03e6181c3db91d12c0a1b2c6198ca50f161c742098cc302e216345f1821908060e2c0a28169035e33e48db808f0e6a33ac357878288270d341f68035247e2f8a1c2c34d07d2564c10092c080030b740008298806b11b41f6834d2b02113caa98083109206340c8816d248e097c04681af028a4dd41c2872f086a089401a9224873f0604303856b073e104c0f986db2a01104e1cf8add006604cc2f891d0873f00cc09985f10bbe0e7c0f98609116a22e48c588db0d96581457e81c329ca2bb21cfc033026617c42ef860d116648041cf8413038600b433c92930a3e2efa33cc5df0be2183445b8087116648042c6851f18d1104e2ef85f10c1a22dc04384130cf24a4c2eb4679811a16340db83db1939104e2f8841307de175e2718bca8827177c2f8860d11721fbc04694470cf203440768f2d23e50e7e2ef8033026617c430688b5231622cc420844d0bae2bf41ff81c308ce2bb4016848f27ea2c2c1988411082605c456483d5073d175e2f884e28b1b05c4391456b830200cc3b18132858322cc45a91892316228c9ec8ace836f0b040db402d889a44dc85f83f3069a00b42eb44b78e0219ca160c1b5028a0b0220bc44d226d07961939136830300cc0f28181288633f42ef8609116a141c20b91d11865105e8c5935d19f24fd429d8416830300cc226858d0ece06043b5856a83031d9c62586cf0302211c2e391f301a212da2c6c6b30dba06042b5c5f10bbe182445c88db116a462c23182d98d9653920c0c5df0302312c2f9858d05b107962ef80330bea07942b5875b197e25b463888470b8e4f942b88911185e) (ReplayFast.packedGroup 6 0x2eac5ce8b550d9e1bac2f38447231d0f0e1e181690f66125a215cb41280a2e021e1cb5516ca05a42448bab0d6e2e721c8c5fb298505a65ce83c3085605a455a839708e22e341588605267a4bd409f813508823e541c892ef0dc21c6491c416988562e345ce88e31756116c9548911231605a224fc5710b8e211a215cb8d16ca0f1c5ce43c3971a2e745aa86cf1e822d545ce83c307cf55ac55a43c391c62e345aa8b9d0d9e3d045c68b6508b22d545ce82a925ea03b437791950d390e9e5ad873d16c50c5618a83d1244d0c5659b83d716d10bd621482b52a450b4e22894c702ae0b3604a81de83ff0cb417a41afa7962d0a05fcb5d279e2d9a058c0b1035e2e7436582d303fe1b6c5aa844727b2241c41687b31756400c18a8ab501160354a098b75017e0b3218ac32f066e2d945a082e988c2137a166cb6506562d020ffc1af173a02c40ff8ab501162dd4222831517560b34193939316c90b360458b752c0a241441e88ff2312112c2f391371702228c5d382e901d20b32174c347088a112c0ec95f9028a2e8c39392fb06d20f2410586e3095107fe058844b035e2e74365833501ce101c0ec8b65062a2eac37681ff00b240120ffc2e903fe23cc828804f0812164a18ac0b10f660b4e0d78b9d0d96577c0d78275156a527405841af847a02c60d780b105a62e7418a839188820c5e7ca875329f90c562f386cb1702115c44f42d3835e0436363810c857b114c11f410d8f6213341b185eb02190ac6229850a8533114455340b1835e2e345c386cb0532494c36d80b085330a341d28b4a851b170c5c3428387864b3a0d7c1af17562e3c5cf844127ea242c3e9923316ce21cc2428ab729be2d5a0d7c1af2af22e345c385e70d96086411cc5eb090a45e4af38b5c8433170c5a541af835e2e345c3925316964f6448388db24a62d2c439869d16b906be38b8b9d24a648ec5a74169a9d62e32086c60508ea1e1421540358c0e00cc15882ff014200d40898239051a0a0c2f08435116a22fc8c587d322ea0a64050802d006a044c303803305620bfc11c8283051a05c42f08435116a462c45b8087117e1f4c8ba8b0f0b1a2f7415e840308a2086408691fd281a29bcad180051f8e01ec3f982a0821b2c3c5ee821905760a0c2f08435116e021c45a87410c0e03b4086814502d206bc676808f0a6a14ec2ab91f10005043610c84030bc210d445a918b0e8215cc38e872f24ce33b436196272422034408642bd880606d4b1f808119c61abc14c8219298a0a84192854e851b0a0c2f88cbd0bc20a3422088b5117e462c3e9963313ee23e4a6486c30e3a31845e884030eae0c9445442b1822600d40168033030311443c284750c0a0d9c99e94b125ea503453785670a72080c18a84cd0cde53ea089c03302a604cc2f88035014208e41418113192e327c2f084410301044e1418133056205c41e781132ae615ea089c283026617840898b0f086a22dc043963f0b4e338a158c283197a1c0cb2d428383ea07cc5874239891200b20c0c703074d054e01a802d0f0a028401984750c0a0c5c99e884725ea05b40a981f50912044c2f6871b019a54ca0a9c035005a1e5405080330912054c2f884bb0e06126c2f084ec82a729dc6688cad19de30fc64085e1079e1174a2b815314861b4436487210472165c2df4035805a1e14050803503ea07cc97a828308a20d34912824101962c3c0c083e705a50a0e016803503e607d430280a10066181c14182ff15ea2c3c253837b16390a0e016803503ea028401980912ac6044e6778c9f094e33b201ac033005a044c12081330142178421a88b5117e462c3e98035036e58cc3668282806b044c2f08033006a00b41208133086a22d48c580a1036e0a62120d33d09a64bd40c680950cc213fa0f7c50b06a60ac2089c035005a028401982bd0226178421a88b5117e462c3e981ef0a99044e30888b5117e462c3e9811303df07bc2f0963283df07bc240873f07b2000432641ef897248cc62a41138122184445b8087116a462c3a994fb0dc218141c88c9f0bc22c3c22282990f1e114ca5b8725022631b4285800106a62f740f7816d0b75044e45c88db0fde22cc90085f101e213843868959022614a40358240857b04cc6568091057a342a169d2c70cc10a0e91994c90ea60a0c6024299820630aa0dbc75329f61f7c34b834d08de1e144804035aac600b60508033005a344c01a8cf303ea17c430387b708820a3445a88bf23161f4c08195b7246653246218cd5190a2fd414c832501f2540a01ac0a1005a00cc68985f1006a07cc59181b70ece284462141b78d661b746218685190900d601980a1005a344c01a8cd502e2178421a88b5116e462c043810318861d9c591872325262fd201ac033014200b468985e1086a22d445b918b010e040c62186b316460fbc5fa8035011a06dc65841e58dd61c2a016c5f5014200cc01681f503e6079467785e1161e0b4c65e88a314ce05c439e8913193e1f3478891b719d90b4e2fa809119da129c3048c9f1166118c8c489b118d9079601681f3014217d401981e5093e0b4c58188a314ce05c439e891315ea1f3478891b716390b4e2f085f50ece0b4c45186b1183d127e0998cd10ece117c24f8c3e83cb0284016844d03e617d42f0851d0a3e182445a918b0206079456a451f8bc217d44728ae48a3b))))) (q (q (q (ReplayFast.packedGroup 6 0x4cf40fe833511c61b6ca9d92f504e2099c15f862320d509c65db8bf30d4a2ef2133c26704de5574317822a83fb10ac39b933d04e20ca430284750df2557401e84150fd209a4209933d08ea1e141db87a105aa07f2215c03d04e20ca420a8413267a10ac0c884a30e8e243ca7d44a3a67a09a4209803d04e20ca420a842b03220654206827308ea1e1475984f705aa0edca7d92f71326141424d442b865209a499e84750f0a153c75982d5027e0edc30b427382424bd2138c605108e0cea134c11d25e9099e251826704d209cc7654267a176099c783426f885609c4136826f1e0d09c67738271222910ae83e909304e63af2018cea91fba411c82980310cfa014a20ac415085504a6094800289474454773826b215910563658bf2881b128c2068be0856f105415b8ca289bf18841568732899f31cc15480b889770ccc36d44a387b60f74651449b98f634041e38ce888572f845e48bf3177a116422083d907cd0e7e1cf87e12c8d106e08c92f4882b0f4c1ec8c9a840b07442e485c703d607a421680f709fe08140a1439f8bf20e7a206c3d91791101e97088010255100620081ad03463a5a200cee903423ee21f0cc9119c208d45fe43d18eca33020eac46d03a90ade1e78cc084cb03e4196824503fe20ec13282b723c50e6e23d926b08b632421c7c0ed0c550d6e310838e82d30f4c17c410b887e05a2053c507016d01561068bd6807b011c02a8cf108820d6c01e8c83014e34543db86ed0216334c380908921de246419987d317e60f44935410b807a320c68a86ed0882469ca2085ef01da1c04a55864521de2464199811d0fa62fcc78a826724d5029e678835b007a320c22092f5267a556405380ed02da334c0858bf286b733c422086db2a760e6c47186bb043a34543db8d1119a643b417c832d06b50e6e6788c412a761b6c641839b1a2a1edc37683a58e0245b21cdc2a908b24bd499e955901ee05fc669809d195e02549fe435b87a22fca04ec44107960d74b304055808e015404e835b27ea23fc8c485fb266a31cc35d821d19f6228c660435b888a111c65194b31861027602a8047013a00f4b0e409d808e0274067c57108a6194407385cb03b2054407384ff0ac60614067409d80aa1e543db80470db654ec1d2905704be02ac789953b0db604040fd880f0fb6027426a93ec85fb056c0ed42f988b64faa14fc0ed035d089637690ee80ab011c02a8cff053e2f8411288e318e5089637794d90966556467d8cc10bee08d4112429f80aa011c14f83e119fd0a7e67f88e3186231cc15495591982117425992f5053e33ea02ac04706b61b2c02a410b85f20f44085422585fa1f9428c405580aa089401ec2af0652250410e847101f205fc0c2850d007a0e6a112c3c71921015647183e10882179c9fa890710fe5564a8d936d0e724bd499e80f701ea05fc0e8803d014a089402a85070ae90f9e2f3936c87c3238c053c40d014d0f0e2379612814f0ccc97a933d2ab2153c07b80f502fe029a1adc0470db654ec1e187b7189a11042f38e7321da0d6c648832d17fa087467095f707a24db21adc44127ea241c41688ff08b20aa424593e1147e2134068835b27fa32e21e1c8e32a761b6c1e190ed25ea04848ae43c38786546c023953b078e302c633843f0bce58cc48587d308f60f24b1d83d1177a02ac97a933d0a9e03d40e8877b23210f0eaac8046874b0cec87640a7814e00121cdc0ab065a04aa058c4cf1971011e058823d008d0bb63e6857e854b141c05b88fe8533141c2f386d301aa214c9e68883084220c430942398da608e49ec4283a4964f6211cd4dd120d02fea0188fe8163011c05880bf170e494c55785eb090a484c22981dd049e2d7c07080e909362df4121842d08ea2e7c22080f1211227943228911123216dc11a918b0fa61e3c59e847b0e3a0f241e5923f16dd02fe02380b1017e0e945c785e70d9608e205fc04701620f1c1d2828308e202fa141c5ff050508662ff933d08ea1b1c1b196a2835f141c1b040b78bee5092058c047016202dc10c8b86816f02dc5a786cd035e4f3c5cf41af969e1b3497a80ed035e10045af41af8db60bc41cd40b78d9602dc176844127ea241c46d882d0fde1b2c36d8299017e257c076870f0d420f0c06a88dd2b120b24087841b041609bc1e48081035e0a8418582a487874f3c55b40bf8d9602fa05bc6db08824fd448388db0d9602dc365839b867e0f0a14cc44127ea241c41686cb05e21164a09848b285a28fc19f80d11c1205d442882988163011c43980b1170e2d2c5ae844707364e4c5c7439b90e6101c5ae40b1808e21cc08080b108820f9c5a78b5f0d9a11641548415173e1bb41f0825d16fa1c241cd882910aa23fca168a3f0d7a1e3401b826f03f64f14914880c882b21cc5af8407a5ea03b4a6943e7808e1b2c1f382ed08824fd448388db0d9621cc34e80be87cf043402343e190e62d7ca22846d17364b3c2fc84a2853f03b42fb829e85db0bb45ab416982d24f821e1c7b121d90bb69e78b4a82d351e435e405d8c060bb2023cb9d02d20f0c22583e1156a09d4365858116ca0c9c0e1828b0f6644dc5ba805d1756011c5c041058bce1b2c2ae81050b790f860b483c3080e05a41e18b9d16ca1bbc23386cb066a3e5438584150822111446b8b7510660f84911842a87872e745aa83e70786) (q (ReplayFast.packedGroup 6 0x112c16f80f305b206e41618917112e178400780a302c10b660dc811301e6030c16c42df8f66592a061c60508ea1e14032c65108a601948d394b12b76129424381d9087253ec31080c285b306e4079800f0266178416a858119610b562f888e4858b156413c81d1271906e607981b90d0a2b320dcc1b9022603cc05487bd0d0a303a0dcc113058a03cc083c4670c0e113436d864d05aa171c92a91f32a4214d414a914d1eaa40f40dc81071e010b5623381eb0c0e14d4aaf903d1e6a4d9c08481b91e010b1607980a9194a50dc607411381e602a4103811309122daa161c9b115f9081e0798206858313cc15cd06d2719081e0168b6f12da2dda079c207040a03ca042c08525ee53ea079c2072aca03ca103c0f3040e108c0c0420781e6181423a92f5267a52c41ce96150066065c2288eb681e703cc10282068543259c45a4207815203cc103825b88ce50241fe91b1039a171c105c25b2575081e20281cd040e197458b42078b42510c20281cd0b4204cc0ae94c70b8e469c1038451090657d43044207916622d48c4918b11460ae465e40f381520b04079820b005a119c1ff8207054103ce0168b87171e03cc13bcb4b08c209da079cf112bea108c5c582dd01e62de2160c0a9058200d45c7865315550b0601a820b0c0e178416180a305810b0e45c88db05b22e7a160c37105fd0a863428b5684cf228c5bc415382062d2a054c0a904ce0a840a980cf18aa212c5ff415384ce0a84054815316b10ade3679332854302a413382a1056e4bd407683c7019e1bbc3e58c12856f02a41508267056e116406782bf8c9a4cca15bc5f31962033c8e88c188543099c08983c716dd09de2fa86ed0d9e2432139c0f71d55099e13380a9040a09cc0c0802d16be2d8c2ef85f105be1822139c5a10065099e0548267040a00cc0c0c2410301099e054820504ce07d4054820b0bc211042118ba9173e17c48b793f484cf11dc30387b70e022602105c5f50bc22392102d1b127fa038c06e820482bf4a7495941118e7a228c3f0949481e71cf4376863c815304440fb815f01522b7c20281cd15ca212c56540a9822207dc0af80a901e60f1c57a40f3880a0732054c459022207dc0af84770882099c56682a901522bf4aac92f501da2bd424593d901720f2427588ff041620cc96b86e129f61cdc19f881481530aa42fa845903321bd47c880a91226245448c80ed01e61f3441b87d3287e510417d847b02662bbc11a8395273252542d48af684cf04440fb815f080a099c9fe91b10bc2171caaf93fd01a210b423a924115ba2c8c38e957684cf057c202811103ee17842d0813302ba4ff48d880d10b8e469c13391b10b8e469c09982c10bea1822133c44115aa2c0c15488a3122247e48c582c32afe27da0ebc73d101104460af81d704ce16942f8827302222b7a139c5f106221104b508c5484cf057c0eb8267159a2b7c08187d50c95099e0af81d7062213145ff41d7880a073423b833f03ae101413341cd82ba4ff4a6380e901c2171c0e881e929260732137cb2911462c12133d00b25ea096e3b9824da6464ff20afc15f03ea07dc0ce8aa503ea07dc23b8f1115621774303824d0e0a003c17f8aaf0be245bc261424d88b2040c47f9189106626c455b838f25e908ae8be8b6682bf00d40af825b1549057e01a831116b21cc45b3815f168a16940db85112065057e3988b670bc259ecb4a815f08ae17c41e48b5b071a04ca108c5990265075e30384772a4906760fa81f7154d050e5c08bab0e7a2e9a094c0ab030e07340a8815b0a0102fe2268f1680b31e4c162403da67e18bc8f440098012016401e8335065e0cdc5db8bc917e62ef45fe8443272500f6004803d195e328c38b8cb8807b002401e8059017e0ca4196953b176e2f845f98bfd081a110c0eb40bf80121edc01e8059082a0ccc25d953b1ce604a41ec8c3119e231cc67f814308864f641548461017d04a6a9d8129188233c42208c8305c20e6c154819586ba215a094d53b088a179c0ce879111fe242c3e9839b186231cc1e88cfe80b300240948059066a0cbc60b8c4118163134222939280b3097c004803d081a01646578ca3197211042f386cb2cc5016612f803d081a04a40048059065254ec6208c4d186211140eb405984be0cec004819504be00f420687b704224474108825f007a10343db80592bfa447a108c25f007a10340cc840f088a067467893bf1a29067622285e70f2223fc48591890fa60e6c6398cff2b3658220cac25f007a1034aa8843d0736215c8c583810d964d74686412980120aec36d953b033a0cbc0ca8129195e316465c844705d24f62094c2bb2a761b6c1069099091a1dec094826e832b097c11592bf2bfa06520fed099091a41f20cec2bb2a761b6c12f803d0f6e0664206911d081e067484c820d195e328c65c92e703af179cb31419d84be0c3c15f88011f264594789819d04d63f341d790c0832b097c15f880104224584786826b2179050e61884cf19e100c6213814280131fcc13481fd066e00f4199953b09760cb42098273267a099c2a78277049a1d1c00494fb0a9e06340ca81990c0a1e141ad86ff0d8200ec04884df0a9251442d881d709aa09c401881a9035a3a2a138cee7202a069c7bf4267807a54ec30282a11eda443415b819503220f0c97b85050cb2126a0fec41304d2) (ReplayFast.packedGroup 6 0x39435d8133003a17840f281ff088a04a4116820b0be6181c30781f7048a091c451824b9222462cb024247aad63082122cc3d19da11348f38bef1e2e1bc2116c8b3116a46248c588a30f22333c3698c20841703940dd86bb02662b5c58e93d911fe4624094826e83ff2bdc60a956b195507965948c472ad6343a0ddc1bb0bea177401f81e48253469c0c383f90252171c0ad965503b507962fa801d0c1222e446d864d03c907162d081328063173c01841bb81ca06ec0e294bd0d7633cc58b8c33282631d20e2c0e5026617c401f801d1832212c65841bb81ca007414281bb026650e435d944508aa02840e281f7117a11fa0ddc0e50375071657695d3161506ee29d85f1007e007457e8c19053232c2094d1a7030e17f2072c1bb01ca04a4623896d187903960dd812913a60392094c129000a322c6038c7f18c6117c15b41bb800a06161b780a0830318fc4514129800a469c269846d07f2171c0948301084e0d4c1664005908e250407c85c70ba206140bf809505560bf400241558a0e182445992011136149cac5949481cb343c4258c4680970f2c17c401d803a17742ef804b006a3c445cc404b803a176c8d8401d803a055402580e5006a1c140c081f70519060600e81550096039401a85f30e0a4744557415586b202842318359009602842f988e301bf18240198035116a462c10f80de8097081400e80e527fa595c8d885c71e2210141ac80a108e200840f69323026a4c043958155009616bc3b996b90eee0c340c081c503760c2c8c841c597b607dc55f401d86b20284057801c803f08b4451401d852203941ac820b01420dc42f98133003a09140f9801f0c1222cc45a91892316228c0ff401f8d622b7200ec3ff08ca11241a6927b038a007c00e42458be6182410fc8b3116a46248c581030585028e5ab866b0145026e223809a84170ff48d885c727c6081410540e586b2039405041c388be06ba0ddc21f2c0506e63658c42830306041288eec83030604a579080830309b427e909481cb006c10280e4815725040c2817f108e174410e80f908e2029405581d104fa091209bc72b026d052e0e0933c81cb11c41ac801b27fa46c4a1c85c7004207b495993010096565420293230ee61ddc2d7902b1fca413c971814f26a240e206fcb9b27b22d4a057c3ff0ded006e788801a803b1124238834d277219a41c3830905e5006e00d803500660d6405085f3015e0ca4197818103061cc400e40af806a00cc2f9801b06b20284057844f01be070c2d285e10c1e22cc45f91890fa603943c282be826f1cb40dd40e584ce110439882d908fd02be01a80af0be604dc22885e10306183c45a88bf08821cc48c587d308fe1e4422b801d1d6e039200ec035003904de3038535006a00cc2f985e102661b6c30788b3231212246dc903d06360b0c13b88a301c902be019801b06b202843038429015e0cbc42381810b8e1edcb4081de815f17cc1ac80a100360ad41578035015e0cac2f0860f116a22fc8c587d3070a060c220879108fe115c072c6cb16f902be1ac80a100360c1415a82af08520d0c95d85c72a45007613b8b5680370d6405082a3003611c4157844f0cee03e41fd801d01ca037c019824b06321a5c37d87892aa655b423c84e480370d6405082a301f211c40578319006606e4201814b048e006c0f382a10751006e1ac80a1006603e409b847106321a5c396872b00361e2422881e704930a8421c41b986b2028415180af08e2118c28640af86b202842148433054600cc30381b9080602bc1c4818106b2028420186f701f2052c01984710c0e1edc0f383a9208a5264123953d0a5d02be201872d0e560e0c12480af0b6106e61ac80a10546238c15181b907fe181ca8a41b985f610a4219803305be55040c0835901421bdc01986070f6e118c0dc878285f70d64050871d05f60df442385c7298d0bee1ac80a10dee00d42f985e10c1e22d48c589f7030509de01a8625173d06ee13b81bb09990a8e30385448493092435482a285d347543ee414b865a052a16fc43308525724aa042778e5a1cac3af8276834b067c0d242d988ae2e0a161cb4911462d5a133c267171d07fe0818ace8297052c0ff424589324b220ffc3e92a55052e12281ff03220fa40c682b50296001215fc60508e207b4430933d01f60c1491283028297087c183814a854310cc31b4277837653ea042c07d0109081e10181d8837318cc317875c83075a545a54113970e09dc5c741078552190408140f3806a2e6a054c9792b61028605480f30142041c1028c510226040c0c18bfe822717843a1410781e602a4050811318a2041c06182c518aa316c076850706c21bac2088f94820f03cc05480a1022631440838ade8227096c20281cd1806559463a85f523a231b2050c0f3015206e4050811308ce11241ff8291091e00b419a8b670dd603045a241b981e606e4050cb59014231520dcc0f30c0e06e4019802d16c62d9c5af85f10bbe3c445b087010a6a1bac304853b0a0e395415041b9852203cc054811396ba028463640f3815203cc0dc82070226122497a80ed2ab212cc6508c93193e17c422e86ef23ca223441c862b019e303a103c1b901e60b0c10382bf0d0a060c60c42bf8586081c0dc80f30306118415f42c381e602a465285f50dfa327a0dcc0f30152044c0dc82d915e2))) (q (ReplayFast.packedGroup 6 0x556a5e83708183019401680c105320284032810380ae00cc5cf822909c50306050806500ae00cc09985f103fe138c687407d887a3faa032c0650f0a01f4060801d0c0a11d4050933d25ea2184471956d0e8a04d40078197080a04dc85c40c180ca030447180a0818301940608005033a019424480c1000a2bc40f98b6a81834bd4076933d02da019405084750c0a003c2298227006a04cc2f9823f04a22dbc0aa8b7080fb01f4060801d0036101409b823a818301f4471821100ca040c0604211818201f403285a50be200d4113853116dd040e01a8005168e2a9c27a8b6e818301f40328489006a2dac04dc227000901f6050806580ae08b4244860508ea019403e81f703ea17841b78ab1047e114c382810312161f4c1058aa9044a1b8404d407d845a12e406082110be2019403e84e30e510306032807d054204cc00986e101822d442498380854317c40ff969516a101f6032822d0b4a0a842f085f1087a183c45f87d311f201f42bd84e316fa120400083d716790a862f083d92cb210d214cd20f000902de283841d016d08b602b803305321224099860508ea0194150823f08a60a8c0f9822d0e090a8e2f0874f15a10a8609985f1054607cc15042a388fa2aaa150c03f17110a660198133091217c4146806588ea18141ac8785000a089c032428d806a138c5c340338066003c0024285800a00742628b46847742e411d426780362a9a114c5f10bea2ea20fcd2e1061e07820edc735063d053e970830f03b5044e90f814f00f2079a088c2ed111103ce03c812a81bf1c9c2b040bf8b8e077a051c5c10a45015e05182670146122413b8035014217cc02b825100fa183c45991891f22138c5cf40b983fe2e2203ec4e316bd015e01a810100ae028c23b832f014207e440691ff091209dc01a833504a20cbc05c807d173e1bd404d8b4e80fb09dc19a807d01bd02e65a2831d16cd01f619a801d066e02fc2a595f90dca0344093811902460aac001938d0956526c03e86590ef6262a051c0a311c6015c0518329003a09dc01980350c0e211c05c85ef056e0a8401a82c281730cb419480911282103c537816d04520adc14680b90dbe08343db908081732cfc5a18b3900962cda051c0a1014602e413b85f3054209dc159844504ee00cc18b826c8173028c02b92f5083603d407b83ba8147028402b80a304ee00cc01a80b901e62e6c5cc85f1007d03ce13b80df806a17cc16140b984ee0914019803506be039c2b88333028a0a1414c85c7057e03b438a81ed256e11b453740a38142015c13b935d02260cec01a8607012203cc05180df022259b43db84bb05521b4c24582391ce6214405c429997162e8429588c3167d0a165cc8b8705c2230c59e411196ae2d2c0258b4881bf2e7c5c3804b16f9028e01a828516cd015e15180a3091209dc01a80330be6113402b91370ece037a051c2a304ee028c471884701f225042e3816d09d215c400e82b5006600d45b88b7316ee04445b440a3854609dc01980a101464bd499e80f705320ace01a85f305860a8214cc35f04da04e414c8224854300d401f8b98853302541af84530566062c1ab42258c0a0f0a051c0a10c0e1edc13b8033006a1c040518b63044a2ea2051c277006a181c3db8701059a015c16c82a10146044c274867b05310b6613b8033006a0d7c0738571028a171c15f80ed09d21d62166cb5f044a2e7a161c03f23a22d4215fc865174a15745b042a385460afc133c2670efe125a15fc2a3006a09dc471894102da4d747888091056a0ade5a38b7727b62daa15ac6db0c0e1edc0198035299e0a32151c6bf05450aae2228514854709dc01982a30f0a4bd4302847501ea03dc2f6809107761c6c1f19532854709dc9ae80910543181c3db80350e020a845cf86d716cd0a861128285806a0a145af4113806a044c5ae4299a8422d12146cb5716a62d2c4cd8b48850b00cc01a8b5d168a0e9c17493d881e700cc01a8b6317162d4c079852b16fe0aa4369809c84fb33e4637855d19d909de0678004830b1b2c0c240e58dda0d1c072401f8e7a007a0e6d4b30399096e102825a84df178c3d341ef88a607ba136c0cf06cd07961fb81e481e700cc079405780ae011a133c44d27fd09462f08046848f028462c424586b20282016c199005900d60cc8034829311140a44099887a0262105c43d041508b62f88a108417115cab441ff8fce231a0f2c4730ea652b20ddc3cb1d8906161e5936c81cb0f341d040058b520012025c43d009500160dd80e5096600140c29559026617c42f0848903ca08b40ff820a845b091c58241ff888a115c1e581ff1fd62b5a0ffc6d326d9079658e8ccf103633b20ddc005030a00740ff400581ca11d430294b1267a05fc97a84ff02b602549b38185000a06ec1e381e48417212c61641e58d0a30b20ddc185000a1a1461e400581ca11d430294b1267a05fc97a84ff06fe10ec0ad809526ce001405085e1030a55646038c7f18c631bc36983cb08ae4db20c2c18501ca12cc47181330be21774303933d02da4bd424485350c1222cc44d94950e6a53ec18981bb267a05b42ee85f10c1222d48c592f501da00740aa854d03ee3ffa0ddc6070a6a1922072c1e503760394116820b180e55ac63f422d988e343ca098c8a84170ecca1b8c3c81cb07940dd80e515ae1a1457341e58376) (q (ReplayFast.packedGroup 6 0xd458a809b800a5784618403f8252006a01ac227003716b4002801b006a091c20291b11906171c2ed91a704b60734ab28c6718e6302c648873d2a36110436985f925861e6a01ac005003600d43de825b15f602e465c4035806a028420293fd039a46c406885c70bb65594060803f01361c74acb924081371104053809b0187492c3c7403f800a00fc67f40c1800a2c54590823915b502e600283b3195d0286002801b006a028465c8afb193611740028caf01e206ba050c00515f6030c6579413182d00d605080050036469caac80350b8e1cd48d88ca308b2001457d8cb90bf21bd43cf89150f9e1fdc65740b7a42e07ac025c4252a41006e2d68005003602dc63980b918ce03040258c908183001400d835915d64bd40618c0b018232240af94268183001439385e51906475c9d58421054902e600280b700362bacaac8396816f001400d837319121ef464880a10302319a050c44d01420532053c0051a2a55d46264055800a01546704035a34e171c1fc9441030e11b401a409b800a334ca098c2480cb0aa41e24035833a0f0496f8427256a077a00ec0050069006e002801b08ee00741cb8b2f2b3624448c585a900af0e04593401d88b2556499e92f502da03b400e80572ba6082c42a8833108222b439a94fb0dc24b5c2aa80051a1a483c620401d800a11642228b211612179c0c2401b800a1114032809b072e09d41b980a1003a029c2fc88a31222462c1c0801a814f001405395091899029e0028397058a3454afe80ed0aa900760028ce1003a3362050c40b089a493c0c380b72881026e0028b15165e566c1b989110fc62c9a032c0050f7a33c42c08b1480af00142c08cd280ab0ecc6694035806a33fa01fd437186100d600283b319e1003e002800e80671b343658c2a803b41cc1c0401b800a346c99a8d0c801f0154612400b855228e2002c057000a00cc0994005803611dc00581f5000a003c38281f700ca4f6c55b400f800a002c00d81f503ee0074553800f08e2019455b8453055e0dbc55894b70a0608fc0f382790ba605b4100843915520d140dd401d800a002c00d81f503ee019455b85f51e22578c3ad8aae801f006c00581f5000a07dc552801b001600140fb81f500ca2adc2fa86fd155d00160028227001e0284005801b03ee09dc0028065241e0dbc594400f84ee006c00581f700ca0eb4002800f02c217c490795e30dd61a7a00dc01b006a007401f402d80f61a8a00ec065005a015c0538513003a2d1c553809b16dd029e02b86070a6a0554226828b01ae11941ac844506de144c78b8003014e17b4afc837b05ea548ca9082950ba64e3421c940d07560ed427c832328022cf2053cb9915622d4404dc0d5097d00fe032802d00ae006c30380650f6e2e3c5c385350d96376c5984035803600d4032802d00ae0284222824506de026c01f8b5f16c257e40688516807f015c0aa81330be2002c05395f901a23e4448a87ef106e236c05c8107007e1bb45a7870d252603c45208b3d04d6043a05cc03f155d029e99a8b98813701945b38ab70b022e7a01fc105266a1114553403580ae006c01f80a1088a00d201fc00b00ca2c5c0f98b8e806b17d400d8035170e4cd45ae401b803609dc002800f026601949078651013605e416280a101da029c0a28865007e02e40608c7f17de343c0728cce818309dc002800f0266092c060800b1146041463140c180ca160464540b9800a0b1422586d9030e0fc40a680b7a34e171c8f9817d2861029e2849366807f01945948ae70aba2c7200dc005044e001401f801b241e09dc00781330142029c0788210807f00149078277001e04cc2f885e100ca2c5c588803f0c122bc445991b123121734a5588a30aa62b8a053c1010c0e14d403287012bea17d413e860905aa22cc63686eb1caa029a03ec42503d5006e00581f300ca2e3c002822718ea33cc107869a8017019401681030e620304081800b0bea006c0c18101016e01f4060801b00ca087c308401b80fa040c060801b001604042d280b916d2178422f81d68173002c08085a5020603042fa82510c1e22cc8c488a309c62df205bc155026501f608185f50182006c00582510c1e22d48c5807d0182094408185f50c1e22d48c581ff02a60fcc22681ff017217b40608251020617d400581010c1e22d44599201231200cc09980b708d6006c303837b0a6a0a2c17a952101ae079c2e9856f202207e401d88df167907fe060801b016e08a40ff8b6a845302dc06081030bea0a340ffc327082d02e60608251020617d400581010c1e22d48c580330266006c0ff80b900fb01f4a758b6e83ff03040058101006604cc1f981ff05420a120ffc7c3016d040e03280c10036040c5bb40b9803602e45b5400b80ae030400584c51545002e00580b70c0e0d52005c0c11556099c0328ab7155e177c00540c1813602de032802d018202dc0ff8b6302aa028406080b703fe2d7421e8065045507fe00282770b4902de02b80650c0e1c0405b85350ce502de05b80570be20304032860716ce0dcc645849d0a6a321429d88c0816f03040508065016e0a640ff8b6684230dbc63741ffac0e2d7205bc0b700ae181c29a8065096d02de2f880c10142019463a8c8b087a17744638fd7190a02dc459407d8bea116c03e40c18182118437a876f28a6245a0cec1872435) (ReplayFast.packedGroup 6 0x171ca58400f93560ffc00741bd873e0aaa007d30d13560f2402480670266006c11e848908121df49708191001e0934125875505e5003e007818504a207f4046820d1d69003e00782c3043e05c400f823306d9003e533820b001e47aa0c8c1ed05da09ac533819c81b307dc1d9821080e354240c3404980e24e3423381eb0b8e47cc06284cb0092019c099801b089a011ca9083ef2a8e030c09a82af01f9030e11e8535267a1c04180903f1e0606847e2407180ce04cc00d844d032201c495d85c70ba647cc92a80490402031c91292b70186169c84e40c3832201c495d85c723e606342a886db031a064411e80712576171c8f9855105fa113423380670266006c0c880712576174c2e391f324aa012410080c708720eac11e81330036011c29a965105822472038c0670266006c0c68191008e08f403893670aa24c041f982fd0db6020e13880831d5206a47454083835606b47b3407187e611342338491091e09640ef85cd0322036407680670266006c11e848903aa15941f79379043606f495b804f01060b4401d80708107113412c81d5037a08f4033818d032203b40ef85cd0aca12241f7821b0266006c9bc80c301b2011c04180a1041e1d241ed8275048e157412841bd83be17340c8818d0cc206f2107c047011a022c9228e9f11d60f6c13a40a18d960b32041c0670266006c0c8844d08ce124424780c3028a0364023823d041e023415587730a76020c05041d58186019c099801b008e08f417e86db03aa0a04160c1ad22190a0611e80670266064406c844d0186119c24886db05fa123c00d820f889a3c0492d804305024adc3b489ba83ab1b6c17e903c8187019c11e853480cf113403381d50582077c2e392bb024244da033c067061a4e32033c30901ba038c3b3823d03a20c3495d92f50b8e495409c9499032e01ec187812713564c34204877d07fe101c17e86db00ce089c061820e861f04bc197870106020bf436d9156861b0c2408c86be8613119c22681d903be171c95d81eb01ea00540ad8a6e8583119c11e844d09a607540ec81df0b8e4aec0f580f50052080c02180090261075622680e301ba12bc0ea402183b2077c91e802080ab0154176424988ce4aec00a81ea8393040407084670392495210dc1fd042215740fb40fd88ce113407e92bb03d604fc00a84390b9a495207ec467089a171c2e987c924a9017608080a701c2119c074805d0266006c023844d0aa252c42e385d30c0a495429a830905820c34246830f055e03f410d824909c90c3e380830121c50c363e187010602443a160c46700ba0f240d687c30e020c041608f028613040429a830d07921f0c184430d820214d40539011091a3ffa184c701060240fa183c785069a564c228933d25ea0804065922486070bf436d90e0828711049b6413d8bfe17ac09e83e320f100160028142816300140584301800a57f217fc00507c100260028008808f0014023427f800a09fa17ec0052a750bee00295f685f30014ad6408b800a022a17ac0052a350bce0028b5485db001458442e9800a2baa170c00518150b7e0028b6485b3001458a42d5800a29f2166c00516410b1e0028d16858b001463342c3800a326a15fc00519a50ade0028cca856b001466042b3800a3382155c005164d0a960028d0c8547001466c42a1800a33da14cc00519110a360028d1a8517001467d41fb800a07ea142c005171909f60028cf084f300146744277800a305a13ac005195d09ae0028afa84cf00145ba425b800a328a128c005197109360028b80849700145d54245800a2e5211dc00515b508e60028c24845b0014620422b800a30c2114c0051889089e0028bf8843f00145e44211800a2ef2107c005176d082e0028bd683ff00145f041fd800a2ff20fcc00517ed07de0028bf283eb001456341f3800a2faa0f6c0051569075e0028c82839b001463941c5800a33fa0ddc0051a2906760028b2e830f00146484185800a31320c1c0051a1106060028d0082fb001458c4179800a329a0afc00518f505560028c3882a7187428240a38bee1e7c48989150f9a1f3c0518578829b17fc967944f048504dea4283d515fd04a62d6810c821f11cc2b4410780e61342081c5f70a76219a02ac00500aa319a078c10100ad03962f594c681ab0014afe95fe80f301e497b404b803604cca1f804b2871030600283968173001460b88c5188902860028afb10462c9a02bc01b038900fe002805715f5006e00d803f006a11948d8862907fa57bca044035800a00fca0e801b080a00d405091b10b8e11c40f6824d026e0e5a050c005006a00fc202941d00362b6c9fe847123622c8406885c70a0e07b4126871d0b0501662f2967a807f16b401f801b000a2bec1138c172ad632ba01fc03f0036028422691e708ca0dcc05c8f1708161ef425480590182001436d953b01860834ad981fd079a334a061c00517ae2ff41418bf2818300142228c25188a313439385e5018502e600d862701410166002844d164e2b1c56d820d08861c9c2f283810d9a01644828907083e20f4416836927e60b1a053c00504e9028601f80a1014e00141cb801b044e4bd436d953b0a6a03b405c956b19a60f2c3e5910d0dc2547a05cc0052a7611146128c410796115c1f340a7807e02840028b090796111459084570bce1b2c9b640a1800a)))) (q (q (ReplayFast.packedGroup 6 0x238c9f2818280ab1b34223845700a9014e02982b708ba001413c806102aa0aa4366809d02f2081412281930301018600282790882014c15b845d0ae2033c2ed8181048a1b2c02ac3d326d9014ea22806704f20f1c0c040398042001402985fb0072338c36594c28073008400280531f2224643e98055198a110423d83d3007101561e3802080a733ac1e38d028093094c2ff85eb053a056c27f874c80430014024802110e6168c645859d190e17e463786eb2112244c48a87cd0f9e014c2d58c7880a713044ac852301da17044f692168093168c99e816d25ea03b42ce802110e6321c2fb8c7f0a0e014c3d88049294e149439a81108043015401081290b3a16b44398c8f16c614ac9298c090e960f4c1ec8c650a8e315a010c53b00aa21cc2fb802100c201c429685070bc653ac365835111fe241c20e918910fe4aa41378c7c80e3008403085070bc617dc29d805524a61b2c1a886db1ca100861fa8055267a05b497a80ed0bee01942d592f501da21cc0104065820650ec4ac402198ee00848f240618bfe019403081ea80cb21cc2368039190a1bac1cf8c6080c305b44398c8500aa21cc84489130f9a040c2d58c7680bb0f643a5405590e617fc02e846d288a07ac9678c7102da03b43638c750e021bac636853b0bee178c28391e5287a221c26080550fe901762d6887316ba3174030933d00b901864398c5d0b5a2d7402e887300c231b4a53850725ea03b4439816d0b1e31c4a1e85ab098231aa030c7b110e631742d68b5d00bb31d42ce914918e10156635852d1ca9014e43985ab0b4631e2024c4c1190d00e62d68046805b50740864021a9da221a00fcfc12216067c7c4400f8046003c4c88e8c801f06ac7ae8f5a80171b340dc4005800a08f4005842300121afa005c00b047a001437982cd288a0bb4076848903860672005c005064208f4007844d08ce001430181eb0c8e077c2e681d900160404a5e804706f652c4379944505660a3432d82512446008492d81fd011a0b9412a8213030d003e226800502021bcca9085cd0016119c30181eb29625114a5e823d001e0bc400f951705fa1b6c29a955f253a018485a83031e6a076402a80b3016a04ec27d829305120a5c26a9159225a4434001914f00721a04029401f8376504c0c2400f803e001411e86f3009208240078101297a011c17e86db0a6a40f47c581a71e01007e002823d0de60124104800f06d60bf436d80548017040423380050c060deca5886f3297a08f4226800b003e496c0078209018a076495c83310091007e00294bd008e08f400f86bf005a0bf436d808306d6015608085351e0240f40848f34809303ec0eb956b05c100b624680a68043080c0658376803f040400284670c0607ac11e8647003e14d472e401f8016001437980ed288a08f419382c50386075a007c04300824d9a005c2f10f2a040400286f301da119c30181eb06f65114a5e823d089a17ec37a929d2abe076495b80550c8a009c1d98235045a488c06c400588ce08f4033813300360124007801f00165034a89860500420b7c0f6824b000a01941794021801e01240338133047a008401682ed05d21cf437a9647073e244c15588431e2209ec135402d8042119c00780670266006c024800b281a544c2f7816d047a00b405f82c4805b008400f804900ce04cc11e86f5286e08e4533839f04ee3c4406b4021847a119c00780670266006c024800b281a544c302801f030a01c40ce400b803e003c02480670266006c233823d271a07ac99e85c723e64ad415c80770042002c4d5805d01860acc0b884090059030e11e80670266006c007801f267a008402e8049018603f202ec2df049650dc179400ba71a03b499e801f001e01240338133003608f409a805d05be092c002800b05e504d6010801f267a003c024823d056603f6162943704710176233800f00ce07ac2e391f305724cf4099823d02e201742468701060210047d040c38186019c09981710042119c0f585ef003e08f439e8a671146244c3e691b701ae3c44a1b827681af50dc11440c380ce04cc0b8846703d617bc99e800f047a061c05fc73d14ce228c12389131e221f348db829880bb008411e80a6805b0bfc0fe808d1d1d008699e80d6803f012403381330036119c226801f14de03a405f81ea803f019c099801b008e003c0248467047a1134010848f06620954016940d22d201740b682ed05d207d41ea8213046a007c7f4819d034e4bd400a8f7080bb08f422680c30272092402e80be818707249b3402d80ce04cc00d8047001e4e34aa380c28043019c099801b008e003c0248467089a008401682b9018500b622684670092008407080670266006c023800f047a00b412c807524aa07242a882cb0bb60bb417480fd05561174153814907fe09aa016c44d08ce012401080670266006c023800f047a4aec97a85c724aa04e402a805d001e01240338133003608f41748191033a1bd478881bc801f0124233844d001e1f0c157802101d2038407e84e50aa204d4016400f801e012403381330036119c2268a6f271a187c0f5400f801e11340338133003601240ea92bb271a171ca06952283ab03ec18280fd0269035e024823d00ce0bb4099801b03da06440ce8f110dd606f2007c04900ce04cc00d8467089a26ac010800f0812035a010c1df0042) (q (ReplayFast.packedGroup 6 0x2c3200bd2f30c7618e490f801700321d82007c023001e068c0d240fd87aa324a07ccbcb07b22f8a06cc0d907ba0f6c12d40d983fe0f6410f40078d82001a06bd25300ad035601c80d5000a32ea06ac2b701aa035c3d885ad046e086206bd5791999035658081f100ae2dea067c45708b63332062c873001102e60b78349028e14fc3e040b188ae001416c40ada67a01d497a409d94ce0ad2026c04d0456002416c80c1006a0ac4302933d10c245e409f8550806b171c16c80350bda015c142809b00d309f416c80c104b601a4222846f0139026e13e809b25de160425081cc806b0b6414580ad04b6030405385c7006a114423a933d013652c40db8197069e055c33840ad80ae0a1425385ed0541027616c80c10ea2541c7ca40978d9a1b2c5d840858db60bf4886407783e21f42038c3d307b20b0a034c25b0542196c15a406187b22314b0282a480ab09140bc83d904f1013e00480c105b1013615d802f8012026c16c4027803604ca004c0ab00aa0014027822b0d9a01340e6800925ea0e440e24009800a013402a81cd0dde013c11580ed005e0a2c00485f7004e0712004d33d01ee03d4004804f08a209041038a6f0232199c181405580123c4402a85e50bce0a9202ac009040a011c027806908b201840388055078e0afa038c4410472081402382fd045a0f4c1f340618012013c026800504820bf436d806080d30024027804d000a0b84366820505be1b6c0eb85e700aa0b1412080618f6e0c041d2402f88460026002804d009e0024017807100ee0bcc170822b04ee11641ec80b90d6a03d407b82fd0db601a402f80611eed01de002808504b601dc0178009009e511415a865b05421504181408580ee1b34017804d288a021416180550bce09d2042d44505ea111c1ec806b26da179c0eb40778d9a01c4002802f009a0a1416f8267288a1164154809d049901c60178009009a0014259806880d7116415481950d7900be0048005009e0bf436d802f0f6e43b2017c04f05fa1b6c0178009200601847bb815900863b640d690ed0efe4322030c009200606a420990c8805f013c36d82fd001200140268101008e00c4056900309aa3b640fd880f0fb601a423a86052ab2018499e8085296223547bb90db214600bc0358096809f013c014804d000a01a61808070809f00a43c2847500ee4cf4136845301ce013c0c7842301fe01a4009407780ee09cc014933d06be114c073818d06ad013e027835e80ef08940c5804d267d01c63808070809b01dc02688e3093e06148448911231653ac1164077809a001424f822a809b001447180f9096201340e2828b016201dc06282b480ef001403b40b1a8820ad403bc28304f9013647186cd088e0aec07c804d019e1e4448587d300ee510410282fb016211ea03bc00511c6031403b40cf8bce06ea062c0f908c60024274404d928205b442385ef11c6013425880050f6e116c366844721121bac3a589111226097438483c923161f3435092690f221c742da85e50f061cd42d3857d058d00a6014925300124bd407b80f5089e106c1034029a4a60cd419483010e021edc73d8009089e02ac19982bb02024bbc2b880e706be055c21182dd0ac6171c01484a505f200ec7e395a5223e430c0968f1522960df41bc852f22e6426c26a865f04c60882061c4f1240502ce18a86df16d502be05783dd07aa32f2057cbdd07a62f42055c5af0061029637586ef18e9028e27f9216807700ec9f74095a5e6425c34a82608107047c97a404f809e0562029c73d01450136002804d00121edc06a87b7093e014a026c04d0dc20c0429b80af0f6e014a03bc24b030a071402a82b2809b00143db804d0e0214bc8af4065a7ca0ad2026c03109623c442d84031840a01942d68009009a02ac05281c1038e072c180870100e2119c9c6848f03d600c427f404d8b5a0024032804d00ee020c380407780ca16b403b8301010703e4297812e80ef01942d680718f6e43ba026c5ad0012019401c8467297a044c2978131025e03e4180870122823c0c26c84db225e4544026927080cb16b43028475267a052ca58817f00ca002404a939a80cb4bd407a8495267a05b4076860508ea53440a588e32ab2153c25980390b5a0a442d495330fe61b848c880711d86089c03281f880e34bd407a849511c6106c19d95d52cd5018697a80f502b61252029c2fd0db64fb201cc07100a600e40cc810c807302fc02980210dda020c01c816d00c201dc5bd859d0b462e4c5c896470e7a17e4264407780ee02fc029802108b21104ade80b300ee110405f80530042020c1e983d9192a307436685a3198e17943c888ff08464624acd8cc8817f014c9298c3b0106333403b8d0300c2179c02a8b968107014c010807708b221cc23692cf02e603b404180b318764b5c41b885b22362e5c35e83d90a8e32a2059d25300a5020e029846d259e03b401084590bf606bc0c49253186901de0028ceb00ee014c23692cf01da001401084612552245441b821524a630a203bc0530042001467586ed197601845c2807719ce0e7c2d18ce48073014c2ff81eb08da115401c40778b3a014a038c04700c316b4029c05302be018424f815480c30184033c00504f10186029815f11c6060c22d805302be018415b821d048a1d2c1ee826503e501860c0844700a6057c9fa88ff2312) (ReplayFast.packedGroup 6 0x1497a933d006a0ec2053c007008e07c4002804c80af002402b4093820a024c24280af0c5e494c2428005014e114c12780d7008e031c90980e101d217ac0ee8243085e17fc08e818b05ce16249a1822f1d9e433c2c88f1100ba131c25e86a702a5024e082921301c203a422985eb03ba090c23a9253000a035c2ff811d008e12140f8808d014e024a082d21301c203a422985eb03ba090c23a800501ae011c242807f03e22f745dc83b317c501fe06b804724a6114c1278abd2426038407485eb03ba090c23a8ac915821154082816100fe0a7c90b410594ce452455d8f11158502be90980e101d2114c2f581dd048611d41278257000a035c92980a7015e494c06b92130bfe114c2f581dd023a011c12781211d9e16ac02e40af808e0f5405783dd018e330c0828c5c8243001420783790f020db208ec05b09ce07a2089c52d0011044602381ad03523be47c280432d1903f609e91308157187409f4095a1ee3b8c011910a80cf17ac169405380a60f2c32640538d961b3460f40298012031408880950246050c0628701015604448af8029022200242ff877f0c3603f2014c009024204448af802108b200a42ce85ab0ef617eca54805308da4b3c089811d00cd014e3668b5300a62d22091c143018a1c040888029029503f688780fd023a048c3a6414b8db6002c8ab41438dde008207ed03f035a3c0a04ac269267a0fac2d580690d8e02543f985ad055a29bc07e4121822200241b2859d0b5a1dfc01480090db60484023903d221a068c0d681a91f863c047c5811d027201aa090c005005200ca085c1211d4900e604781b4806f1b3422b828710b6236c341843f10ae462c3c691f9028616e42db8855021600e41548a3f046a00dc426865f0696085c408859b0dce1ae20a4d10b21ee0354880405980b204b41424147a1ae437406f8edc827f40b481080d5207504f678280df228504ee0048006826f02346988e9d05ae0b6c16783df0fd904d600381f1006a45e2096c059056a0f3c12d41278efe0d9207ec03f0b464dc2059c0b301fa2f341e78bc281fb1b7c07e4121a076008c810411982323a8475380d51d45046608c902301be40ba08cc1030046407a006c00d26e1044600485eb0bfe049c090874c80cf3c0c8a881032281014e033805282131ff43fc92e280471374011410389b6008a06fc4d90045035626b8022819f178c06f40cb82ce0532063c25f026d025603480948093054402440218042002205fc3dd017b0f641e98bc081670c540598b388163066c0d48fb6813717ac83c8043235501a61b180690012001c05e8475013650e4a228059008e14d40f8877f2021000602380d900b20f6400092e700e33e5413a40698012026c300832100ae0a142cc806880b301c402c409b86c60c8404d80b1000e022ca63803503e2015c02340858a5e021204dc15d06c60c8402380b1000e022c0f8809a81630d8c00440a7867600a41a040a1814e001a04ec08b000d02662d186190c2a161a047c08f0045024e38080a51db501ae8438fc680cf1304011405d8126008a02cc24d0796099a02ac25b051602740e2403f8a0a1964011401b81fe0732009c4ad0045001e009803f08a2015475b89a50fbe01ec00382030c0a032c063862c800f00fc00983ed00aa1d4c2288eb7069a4dd4ae1872b000e53ea009c01300360582009c05500260c8416c844100b1006e01f800500363c44155401b803607b42f282ed01620b6422083d301424db202ac005033a0b6422083e5059900fe00282d904d6015c0f683d9087a00fc0ce845b08f600fc0ce80052c6e0b6201fc05d00aa215c8c5803e80ab001416c826b00ae07b41ec843d00aa49ac1744055800a0174155805508a60b64135805703da0f6428583452c15017600282d904d601740ce90891222462cb0282cc80bb0e2c02ac23b000a0b6402a819d08b609ac02b805d03d9015603381f500aa08ec135805700d61c9c155860508e607ac97a80ad047e03ec2cc842707760794527406b8d9a001416c826b00ae07b41ec925924d2106404c82c92c160514068936b0555019e002825f068608ec135820d05b2015c0f683d90d9a019c20794b880cf09ac00282d9087a089402cc6e11f2a0b3202ac23b05d2001416c826b00ae07b41ec80398d9a01aa011c02300aa019a011c0390f6a0154671805918d6160402a802280b30154671805500461214ab58c28807300e408140558072042402a80590e0231f437780d50a6640fa02ac05500b216b410c40598222042406a8055023202fc2ca94451a0a033c02c411180aa21cc088848515a5046602a80d50679044602a88730212035402b8485169a30ec40b895f005a03b407d8c1107b20a6c3f88469186d04361a0848506850426abc80d5807201542ce802701aa03fe0f8804681ab009c02a80ff017e116c0998aad088205a406a824f0a8e114c579805d15a5040e299836481ff01543c2933d015a1b1c3d883eb0b5a354409e8f3280ab00e402a805701fd015623b803902fa022c02b805504fe120442b918b2c0a060207fc24503e205f205fc1830b4603fc5cb8d071a0a02fc2538ca8817f341c07f8b97017e001467581830a8e114422081830bd603540b883d303ba05140d8808710b2579205fc0ff172e02fc0028cea817f07c405f8b1a81ff16b40c140238072))) (q (q (ReplayFast.packedGroup 6 0x40401d813300aa120442a88592312021caad8001007a0aca00ac199006a022c002800100b200ec0b68a6f256e005402a848110b2021c2d38038802b00ec000819914de503400a92f4806b00140f8802f820200bc2298035009d00f684480648077001400e402d84ee196c114400980020afa003d0dd01aa435a000c03b0c0a1eac004803b000e013400981ef1e2200b430283c307ee169c37080010109001e01d92f500760024302846d057a002401d8091253a001c7888013005a1814236802f067e0f0c02383f7055a00f40f882312abe073c7fc83d904ed01060eb959b037500ee00480910075002600480a1000a1edc0098009000e01041fb9445026600b4002804703e20c1c024404180120014020809d005a011c0348133044a1b84024804b07b21104038404b800a002404e802d0082011c03481330092120442b918b00960146a75827480970024002809d005a01040238069026601242408857231653ac25382a480930a84253825a8083002401dc0050f6e0282016c009288a009a00ec0690181006e84486eb23b1004e009801b01ae17fc2f5804b009241e40ee80e301ba074403e401b80ae004e009801b003a002404e401b80260394016815702ca006c0148067084613fc051806b025e0314380807b0052008430e89b28037004c2a3845102ea011c02d803b003601040298e9d00ba01b2020c01b00b6004c07281650a8e11440ba85eb012603ac5278dab0192161200dc01301ca05942a3845102ea17ac00d80932a4203ac52792cf019210c42c2403b8b66049a009c013008e014401d804100bb16ac047405b800a0432020c10100a6001474e80410b160d0a020c40f1d3e02fc059403b808e001406c8051002600ec20786aa8077011c00280d900a2040401d801300823fe402d8e9f011a017a02dc05b286a1e62020c46d00a2040401d8013008e010402e805f000a04041a18781026d017e002810103fe087c21e807500be03a41a1405f8402017a03ac00501c20d0a02fc00503fe4cf48be81fc8083016c02081bf03cd0176028810100261512028c03b0026011c02f800901ce4b8407180c50052001402e83a30102103c0288ff880bf00ec009800500ea03a402f4075800e014c2f5803b0026011c00283a3081e01b414a80932566182c96880db256e0772036c007000a01fc24280c702120b5c7fc405d81ce4b8407180c5000a17ac1d18075081e3a7c028c109017a02ca01dc05d00a2484c01d8013000a017e1a180a880bb0144909803b00a6004c023800506861b6c74e9003011a025a028c03b0026011c00280d9000e030497a80ad00d203b40998051094e01742f683bb22f203ec34c405181b2087c028825a80bb07e41508051811a1f4201dc0090052004c02392530bfe17ac0ba90790e9a053c21280f701ea090c02f804300a204c429686db039e3a747fd805d0195004e009806d007501d602d92d1242e0b8c0ee406d82520072009c01d0252004c2d5801c8027006c00e809300f201d403685eb2a42074c029804700261e0400e801b000a029c9c4877b06c901e600d801d012617ac2ff92d10e9a093c0ee9523052a595c0cb85952c51004e00d801d012605b402985eb008e001403a952100da074cb18801300f202942079445026602dc0d3805d0b46033a05bc3431da1029676f81a71ef5004e00d801d012601d403692b30bd6548421381e3014a014c0a78047000a06a42d18012814b006c00e809300a6011c002807b00da02940d6859d0b46293c47e83b908da02bc07892ce812717ac2ff80b680f3007401d8053095601e404940a581f25114207937f27de0294185895e81f3293c47e846d075e4b3c05280f186160ce2049c3650efe025203cc03b0a6501b601d801b000a01b4049834300f1033e078853b019e2b040f88bdc819f178c2ab8899101606cc0478ab9019e2aea009c04702da0f2421b859d01f204cc53785f9077e1cd4078853b236e03fc44e80130bc60dd207fc73f17b903c65ef81f11585032e5d88013176501e600e85ab20f204e40ba842500f200ec0298eb9028d02be7688ed301aa3b5a052d0c51d9e040c86340938c3a007203cd2450abe032a036c01d20f204e42ff85eb0e9a00ec029801b000a0d94111806d00f21dec01f4079a88a13bc03c8343255e51749d6406d8b3a065a029c05300de139c3cc907880a717fc90b81eb00da109492d403b803a17ac049824f02ea077401d805b05c6485a01dc005003a024c127840f008e17ac0ee8175005200ec097825900a63b3c0d08fae80a706b40d18e908077007401485eb012607740ba80dd01c6090c218842f000a093c2078047018a006c08d92170076029402980c50e0200a484f8f4f21960bdc01040a58e02103c05980a52195024e0628029003a17ac00d814f000a1094968816301e2103ca0380af012602cc08f811b13ba1b6c7978bac81e34b4407a842502c600a4a228091051e0634071809b20f204c4922852d0d2618740a340af805217ac0a7840f280e011c049811f0db6014c4ee80972191014e36d81ad00a63b62049c0470052024c09881d3014f029c0d681a91d0d029e76781a71ee5024e02d82e320f10076004801d000e03c407f4035800a00d405781de803b0014017801b800a114c0498009000e015c023813503e2029c00d801d015f) (ReplayFast.packedGroup 5 0x2e873870721dd0016015801900521a8428d8031000a002a018c6630037010401490ec801700cc00d800a805754cc06282ac8043031404187008027006408980128013006408980088033013401e81130032034c31c8021005e4bca011c02b228e44a40118efc8043010401040198032044c020802f0d1e00860148045024a044c0a340198086175402281250226008408c81770031008601780410062010c08d80370282031497a80550e0211b40cb807b005226cc010403780a600c402380290226049402280af006e06847d840538086044c00cd2f3243e18ec00c80350a91012e02b805b0c4100ae01580d502063bda007c035005e175402e8f4d001d01160899361250618c402580d3009a156c021c0270bb100c6089803080573c2c06f9132803f00a48724011a932010c236818d0731000e0328f888003019c36d818b00a601a417582bb007200d4017877f0ef61da43b980470176097c083800100c24e1c05a801f002200ac022805f0006045c3d788192456018c7be911121ee0e4c8804063808e06a4031811080c300640bd806080d3062c0208039006a1dfc3bd80470cda00fc08580952cce06b40d18e9480cf14cc029c0530db5007e00f80b100cb3e14031c0d51f010006055800080c3026c000405f80d6000202ec0990001016e087800080b30d9400040578c6a000202ad2cf0001014e929800080a3485c000404fa0f20002026c6150001012e2f48000809317fc00040418c3a000201ec619000100ee2f58000807316b400040378d4202bc081802321a100d62d18000805f1674000402d8b560002013c0010b56018a012c03f0ef603f200ec5b3000100567dd8fbf01aa3f02009c69500134864014807301e5000609d8005005e00040808477003a009c0234001820200ec09980050012000415a8171006a022c02a804d039a117412d844504fa58147ca88ff0dc221040ed94fa8013001401a808b0202028401e848110b6236c02480090f6e0a6c00985a709022164043808f0072559c03b40138202028400287b7000200d4045803b02660a8c1de80130e6a00b4a7d86cd29c1002601a808b000a00f424088572316040401d8133002a05c4a758008802b00d40458005007a120442b8101007604cc02480b9231621548c480150096002416a804103ae115c1de8a430e6a1ceca7d86e100c200dc2f6822d08a60784068848110b6236c3f7870b0e1a1fc408a86c50c9e03bc0448024809700d40458005007a1204a768856809300d40458005007a120442b918b00a1004e009803502020c942a2403d833200040964015802a4cf40cc8035011600140008059028a)) (q (ReplayFast.packedGroup 4 0x30c00a819b0005003e00680010f0200fc00c802d005e003a00cc001001a1e0401f802d2d71005e000800d0efe4112005c017003200d4016800a803300343bf8781005a008a00bc00d0efe1e0401687ff00450046006802d007200d405d84030021004e006802d005e00e405d83f7013d00460b59386801f1a4c028400d8076009c016802f001a00d40248016801b00343bd800100b10036000800d005a04fc016800d000205240078039008e068c00a400f800200e4016800f00de0044287909d009d0046007802f002601240084013801a00b400c801302910066006802d0032004c09f40198072011c006802d0352000c009c77b0009003e0168025001b00b43ff803500174a0c027400180020072004d21f25e618bc006400789f61f62002c01f000300d401c8005008e000400c8029000e04ac066803d009a01043c0876d0086003c02591de800f0084002c041000e00a40898005096a051c87790dd023e14847a940078002006401482ef276e04aa000c041000200a487340018226001425a8029000e00040c58030800f002408980290082004c00340098052006c020800a800b00a401591dd00820014005862f022600cc8b391650cda00240119147023e14847ab4033805200ac8ee8041000a002c317811321da19b4018c009000d) (ReplayFast.packedGroup 1 0x3000200b401780350012002a001c001006a001a000c017000200343c0802d005e00e400780050022004c0018046800b00343bf80048007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42876 : (runProg 6 (evenMask 217) (s42876,get4 s42876 0) p42876).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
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
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h40 h56 h62 h64 h78 h79 h80 h102 h103 h108 h120 h124 h126
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s42876 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3424,(R (R Z7428 u24 24) u80 80),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4404,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1453,Z5419,Z1453,Z1453⟩,⟨(R u109 Z2420 109),(R Z6456 u24 24),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z141,Z3677,(R Z7521 u64 64),Z141⟩,⟨Z1021,(R Z4603 u102 102),Z1021,Z1021⟩,⟨(R (R Z1631 u24 24) u64 64),(R Z5553 u102 102),(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u49 Z2579 49),(R Z6712 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z353,Z3874,(R Z7697 u40 40),Z353⟩,⟨(R Z1173 u24 24),Z4839,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1863,(R Z5756 u102 102),Z1863,Z1863⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z6858 u40 40),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z541,Z4094,Z541,Z541⟩,⟨Z1351,Z4997,Z1351,Z1351⟩,⟨Z2215,(R Z6188 u24 24),Z2215,Z2215⟩,⟨(R u124 (R u108 Z3098 108) 124),(R Z7249 u40 40),(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3503,(R (R Z7445 u40 40) u80 80),(R u65 Z29 65)⟩,⟨Z924,Z4452,Z924,Z924⟩,⟨(R u29 Z1480 29),Z5447,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u49 Z2490 49),Z6516,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z173,Z3721,(R Z7572 u24 24),Z173⟩,⟨Z1039,Z4735,Z1039,Z1039⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5602,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2628,(R Z6783 u80 80),Z2628,Z2628⟩⟩,⟨⟨Z389,Z3974,(R Z7733 u40 40),Z389⟩,⟨Z1199,(R Z4871 u102 102),Z1199,Z1199⟩,⟨(R u39 Z1996 39),Z5886,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u62 Z2953 62),(R Z6937 u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z570,Z4270,Z570,Z570⟩,⟨Z1382,Z5036,Z1382,Z1382⟩,⟨(R u124 (R u108 Z2278 108) 124),Z6288,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨Z3242,(R Z7303 u80 80),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3572,(R (R Z7465 u40 40) u80 80),(R u65 Z62 65)⟩,⟨Z960,Z4514,Z960,Z960⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5476 u102 102),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2515 113),(R Z6572 u40 40),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3765,(R Z7626 u64 64),(R u1 Z195 1)⟩,⟨Z1114,(R Z4790 u102 102),Z1114,Z1114⟩,⟨(R u39 Z1770 39),Z5658,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2720 113),(R Z6805 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4012,(R Z7772 u40 40),(R u65 Z447 65)⟩,⟨(R Z1252 u120 120),Z4947,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u109 Z2110 109),Z5996,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z3021 u60 60),(R (R Z7070 u24 24) u80 80),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u108 Z600 108),Z4314,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1409,Z5340,Z1409,Z1409⟩,⟨(R u45 Z2306 45),(R Z6332 u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3323,(R Z7371 u40 40),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3620,(R (R Z7488 u64 64) u80 80),(R u1 Z99 1)⟩,⟨Z991,Z4551,Z991,Z991⟩,⟨(R u29 Z1568 29),(R Z5523 u102 102),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2532 49),Z6656,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u78 Z281 78),Z3837,(R (R Z7662 u24 24) u40 40),(R u78 Z281 78)⟩,⟨Z1139,Z4814,Z1139,Z1139⟩,⟨Z1845,Z5701,Z1845,Z1845⟩,⟨Z2787,Z6830,Z2787,Z2787⟩⟩,⟨⟨Z499,Z4058,Z7833,Z499⟩,⟨Z1322,Z4972,Z1322,Z1322⟩,⟨(R u108 Z2173 108),(R Z6072 u40 40),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u124 Z3080 124),(R Z7193 u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4350,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R Z1437 u60 60),Z5368,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6388,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3359,(R Z7408 u80 80),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3434,(R (R Z7432 u24 24) u80 80),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4422,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u124 Z1457 124),Z5425,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),(R Z6473 u24 24),(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩⟩,⟨⟨Z152,Z3683,(R Z7541 u40 40),Z152⟩,⟨Z1027,Z4651,Z1027,Z1027⟩,⟨Z1643,Z5567,Z1643,Z1643⟩,⟨(R u49 Z2591 49),Z6753,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z364,Z3878,(R Z7704 u64 64),Z364⟩,⟨Z1179,Z4844,Z1179,Z1179⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5782,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),Z6871,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u79 Z545 79),Z4103,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1356,Z5005,Z1356,Z1356⟩,⟨(R u108 Z2222 108),(R Z6204 u40 40),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7266 u40 40),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3527,(R Z7451 u80 80),(R u65 Z34 65)⟩,⟨Z930,Z4470,Z930,Z930⟩,⟨(R u93 Z1486 93),Z5454,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2497 49),(R Z6532 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z183,Z3737,(R Z7580 u40 40),Z183⟩,⟨(R u29 Z1044 29),Z4739,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5616,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u124 Z2663 124),(R Z6788 u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z398,Z3990,(R Z7740 u64 64),Z398⟩,⟨Z1230,Z4888,Z1230,Z1230⟩,⟨(R (R u39 Z2002 39) u40 40),Z5956,(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,⟨(R Z2970 u60 60),(R Z6943 u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z577,Z4275,Z577,Z577⟩,⟨Z1388,Z5046,Z1388,Z1388⟩,⟨(R u124 (R u108 Z2284 108) 124),(R (R Z6301 u24 24) u80 80),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨Z3259,(R Z7319 u64 64),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3582,(R Z7475 u80 80),(R u65 Z66 65)⟩,⟨Z969,(R Z4520 u102 102),Z969,Z969⟩,⟨(R u93 Z1527 93),Z5494,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2519 113),Z6592,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3793,(R Z7638 u24 24),(R u65 Z227 65)⟩,⟨(R Z1119 u24 24),Z4798,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1811,Z5666,Z1811,Z1811⟩,⟨(R u62 Z2743 62),Z6812,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z475,Z4022,Z7789,Z475⟩,⟨(R u29 Z1260 29),Z4954,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2133,Z6016,Z2133,Z2133⟩,⟨(R u124 Z3026 124),(R Z7078 u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u108 Z607 108),Z4322,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1413,Z5347,Z1413,Z1413⟩,⟨(R u109 Z2314 109),(R Z6344 u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3328,(R Z7387 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3639,Z7495,(R u1 Z103 1)⟩,⟨Z998,Z4571,Z998,Z998⟩,⟨(R u93 Z1583 93),Z5531,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2552 113),(R Z6672 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u78 Z290 78),Z3848,(R Z7679 u24 24),(R u78 Z290 78)⟩,⟨Z1144,Z4820,Z1144,Z1144⟩,⟨(R u108 Z1849 108),Z5712,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u56 (R u39 Z2793 39) 56),Z6835,(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨(R u78 Z504 78),Z4066,(R Z7842 u64 64),(R u78 Z504 78)⟩,⟨Z1332,Z4979,Z1332,Z1332⟩,⟨Z2182,(R Z6112 u80 80),Z2182,Z2182⟩,⟨(R u124 (R u108 Z3084 108) 124),(R Z7199 u80 80),(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z4367,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨Z1441,Z5376,Z1441,Z1441⟩,⟨(R u109 Z2356 109),(R Z6404 u24 24),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3380,(R Z7412 u80 80),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3488,(R (R Z7436 u40 40) u80 80),(R u65 Z21 65)⟩,⟨Z904,Z4432,Z904,Z904⟩,⟨(R u29 Z1468 29),Z5433,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R (R Z2460 u40 40) u44 44) u64 64),(R Z6484 u24 24),(R (R (R Z2460 u40 40) u44 44) u64 64),(R (R (R Z2460 u40 40) u44 44) u64 64)⟩⟩,⟨⟨Z160,Z3708,(R (R Z7545 u40 40) u64 64),Z160⟩,⟨Z1031,Z4672,Z1031,Z1031⟩,⟨(R Z1655 u80 80),Z5580,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2605 113),(R Z6767 u24 24),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3882,(R Z7709 u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1183,Z4852,Z1183,Z1183⟩,⟨(R Z1945 u40 40),(R Z5802 u102 102),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u49 Z2895 49),Z6876,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u79 Z555 79),Z4120,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1360,Z5014,Z1360,Z1360⟩,⟨Z2235,Z6224,Z2235,Z2235⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7285,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3534,(R Z7456 u80 80),(R u1 Z38 1)⟩,⟨Z934,(R Z4479 u102 102),Z934,Z934⟩,⟨(R u93 Z1492 93),Z5459,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2507 113),(R Z6540 u40 40),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z187,Z3756,(R Z7587 u64 64),Z187⟩,⟨(R u93 Z1076 93),Z4744,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1736,(R Z5624 u102 102),Z1736,Z1736⟩,⟨(R Z2677 u120 120),(R (R Z6792 u64 64) u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R Z405 u80 80),Z3996,(R (R Z7747 u40 40) u64 64),(R Z405 u80 80)⟩,⟨Z1238,Z4937,Z1238,Z1238⟩,⟨(R (R Z2078 u102 102) u103 103),(R Z5972 u80 80),(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨Z2992,(R (R Z6974 u24 24) u40 40),Z2992,Z2992⟩⟩,⟨⟨(R Z588 u44 44),(R Z4280 u102 102),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1395,(R Z5318 u102 102),Z1395,Z1395⟩,⟨(R u108 Z2290 108),(R Z6312 u80 80),(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨(R u124 Z3296 124),(R Z7337 u24 24),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3596,(R Z7479 u80 80),(R u65 Z70 65)⟩,⟨Z979,Z4530,Z979,Z979⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5510,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u49 Z2524 49),(R Z6609 u40 40),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z247,Z3800,(R Z7643 u24 24),Z247⟩,⟨Z1125,Z4802,Z1125,Z1125⟩,⟨Z1815,(R Z5674 u102 102),Z1815,Z1815⟩,⟨(R u62 Z2752 62),(R Z6819 u24 24),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R u78 Z486 78),Z4027,(R Z7804 u40 40),(R u78 Z486 78)⟩,⟨(R u93 Z1287 93),Z4959,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2154,Z6032,Z2154,Z2154⟩,⟨(R u124 Z3031 124),(R Z7116 u24 24),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4330,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1418,(R Z5354 u102 102),Z1418,Z1418⟩,⟨(R u109 Z2319 109),(R Z6356 u24 24),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3337,(R Z7398 u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3649,(R (R Z7504 u24 24) u40 40),(R u65 Z117 65)⟩,⟨Z1005,(R Z4594 u102 102),Z1005,Z1005⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5536,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2556 113),Z6684,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u39 Z310 39),Z3854,(R (R Z7686 u24 24) u64 64),(R u39 Z310 39)⟩,⟨Z1148,Z4827,Z1148,Z1148⟩,⟨(R u108 Z1853 108),(R Z5720 u102 102),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u39 Z2801 39),(R Z6840 u40 40),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z522,Z4075,(R Z7848 u64 64),Z522⟩,⟨Z1342,Z4984,Z1342,Z1342⟩,⟨Z2204,Z6132,Z2204,Z2204⟩,⟨(R u124 Z3089 124),Z7216,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z794,Z4374,Z794,Z794⟩,⟨Z1445,(R Z5384 u102 102),Z1445,Z1445⟩,⟨(R u45 Z2383 45),(R Z6420 u40 40),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3397,(R Z7418 u80 80),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,(R Z7441 u80 80),(R u65 Z25 65)⟩,⟨Z920,Z4444,Z920,Z920⟩,⟨(R u29 Z1473 29),Z5442,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u108 Z2472 108),Z6496,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z164,Z3715,(R Z7560 u64 64),Z164⟩,⟨Z1035,Z4692,Z1035,Z1035⟩,⟨Z1659,Z5592,Z1659,Z1659⟩,⟨(R u113 Z2615 113),(R Z6779 u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z382,Z3886,Z7723,Z382⟩,⟨Z1195,Z4863,Z1195,Z1195⟩,⟨Z1949,Z5842,Z1949,Z1949⟩,⟨(R u113 Z2934 113),(R Z6932 u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z565,Z4258,Z565,Z565⟩,⟨Z1370,(R Z5022 u102 102),Z1370,Z1370⟩,⟨(R u124 (R u108 Z2271 108) 124),(R Z6248 u24 24),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7296 u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3543,(R (R Z7460 u64 64) u80 80),(R u1 Z42 1)⟩,⟨Z954,Z4496,Z954,Z954⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5468,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u113 Z2511 113),Z6560,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z191,Z3761,(R (R Z7611 u40 40) u64 64),Z191⟩,⟨Z1091,Z4784,Z1091,Z1091⟩,⟨(R Z1761 u102 102),Z5646,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2705 u61 61),(R Z6798 u40 40),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R u65 Z434 65),Z4003,(R Z7762 u64 64),(R u65 Z434 65)⟩,⟨Z1248,Z4941,Z1248,Z1248⟩,⟨(R (R Z2082 u102 102) u120 120),Z5988,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨Z3012,Z7029,Z3012,Z3012⟩⟩,⟨⟨Z593,Z4295,Z593,Z593⟩,⟨Z1403,Z5329,Z1403,Z1403⟩,⟨(R u45 Z2301 45),(R (R Z6320 u40 40) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3317,Z7349,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3616,(R Z7484 u80 80),(R u1 Z89 1)⟩,⟨Z985,Z4534,Z985,Z985⟩,⟨(R u29 Z1555 29),Z5516,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2528 49),(R Z6620 u40 40),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z270,Z3827,(R Z7654 u24 24),Z270⟩,⟨Z1134,Z4807,Z1134,Z1134⟩,⟨Z1822,Z5688,Z1822,Z1822⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z6824 u24 24),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R u78 Z492 78),Z4032,(R Z7809 u40 40),(R u78 Z492 78)⟩,⟨Z1307,Z4966,Z1307,Z1307⟩,⟨(R Z2159 u44 44),(R Z6056 u24 24),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3038,Z7165,Z3038,Z3038⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R Z4336 u102 102),(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨Z1425,Z5362,Z1425,Z1425⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6369 u40 40),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3352,(R (R Z7403 u40 40) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3671,(R Z7514 u40 40),(R u65 Z127 65)⟩,⟨Z1017,(R Z4599 u102 102),Z1017,Z1017⟩,⟨(R Z1627 u24 24),Z5544,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2575,Z6696,Z2575,Z2575⟩⟩,⟨⟨(R u79 Z334 79),Z3861,Z7691,(R u79 Z334 79)⟩,⟨(R Z1169 u24 24),Z4832,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u108 Z1858 108),Z5737,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2831,(R Z6848 u40 40),Z2831,Z2831⟩⟩,⟨⟨Z536,Z4084,Z536,Z536⟩,⟨Z1347,Z4991,Z1347,Z1347⟩,⟨(R Z2210 u44 44),(R Z6168 u64 64),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 (R u108 Z3094 108) 124),(R (R Z7237 u24 24) u64 64),(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨(R (R Z798 u14 14) u15 15),(R Z4387 u102 102),(R (R Z798 u14 14) u15 15),(R (R Z798 u14 14) u15 15)⟩,⟨(R u124 Z1449 124),Z5403,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2394 45),Z6440,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3413,(R (R Z7423 u24 24) u80 80),Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3427,(R (R Z7429 u24 24) u80 80),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4418,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u124 Z1454 124),Z5420,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u109 (R u79 Z2421 79) 109),(R Z6460 u24 24),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩⟩,⟨⟨Z146,Z3679,(R Z7523 u40 40),Z146⟩,⟨Z1022,(R Z4604 u102 102),Z1022,Z1022⟩,⟨(R (R Z1632 u24 24) u64 64),(R Z5554 u102 102),(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u49 Z2588 49),Z6748,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z354,Z3875,Z7699,Z354⟩,⟨Z1175,(R Z4840 u102 102),Z1175,Z1175⟩,⟨(R u108 Z1864 108),(R Z5760 u102 102),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z6859 u40 40),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z542,Z4095,Z542,Z542⟩,⟨Z1353,Z5001,Z1353,Z1353⟩,⟨(R u108 Z2217 108),Z6192,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u124 Z3100 124),Z7252,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3505,(R Z7447 u80 80),(R u65 Z30 65)⟩,⟨Z925,Z4466,Z925,Z925⟩,⟨(R (R u29 Z1483 29) u61 61),Z5448,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u49 Z2492 49),Z6520,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z175,Z3722,(R Z7573 u24 24),Z175⟩,⟨Z1040,Z4736,Z1040,Z1040⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5603,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u56 Z2647 56),(R Z6784 u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z391,Z3975,Z7735,Z391⟩,⟨Z1200,(R Z4875 u102 102),Z1200,Z1200⟩,⟨(R (R u39 Z1998 39) u40 40),Z5902,(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,⟨(R u62 Z2963 62),(R (R Z6938 u40 40) u80 80),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z571,Z4272,Z571,Z571⟩,⟨Z1383,Z5037,Z1383,Z1383⟩,⟨(R u124 (R u108 Z2280 108) 124),(R Z6292 u64 64),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3245,(R Z7304 u80 80),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3575,(R (R Z7466 u40 40) u80 80),(R u65 Z63 65)⟩,⟨Z962,Z4516,Z962,Z962⟩,⟨(R u29 Z1505 29),(R Z5480 u102 102),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2516 113),Z6580,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z218,Z3767,(R Z7629 u64 64),Z218⟩,⟨(R Z1116 u24 24),Z4792,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1789,Z5662,Z1789,Z1789⟩,⟨Z2734,(R Z6806 u24 24),Z2734,Z2734⟩⟩,⟨⟨(R Z455 u77 77),(R Z4014 u102 102),(R (R Z7775 u40 40) u64 64),(R Z455 u77 77)⟩,⟨(R Z1253 u120 120),Z4951,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u109 Z2116 109),(R Z6000 u40 40),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z3022 u60 60),(R Z7073 u80 80),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u108 Z601 108),Z4315,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1410,Z5341,Z1410,Z1410⟩,⟨(R u45 Z2308 45),(R Z6333 u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3324,(R Z7372 u40 40),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3632,(R Z7489 u24 24),(R u1 Z100 1)⟩,⟨Z992,Z4552,Z992,Z992⟩,⟨(R u93 Z1580 93),Z5525,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2549 113),Z6660,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u78 Z284 78),Z3842,(R (R Z7663 u24 24) u40 40),(R u78 Z284 78)⟩,⟨Z1140,Z4815,Z1140,Z1140⟩,⟨(R u108 Z1846 108),(R Z5708 u102 102),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u56 Z2789 56),(R Z6831 u40 40),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z501,Z4062,Z7835,Z501⟩,⟨Z1323,Z4973,Z1323,Z1323⟩,⟨(R u108 Z2176 108),Z6080,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u124 (R u108 Z3081 108) 124),(R (R Z7194 u40 40) u80 80),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨(R u79 Z767 79),Z4351,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R Z1438 u60 60),Z5372,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u45 Z2334 45),Z6392,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3363,(R Z7409 u80 80),Z3363,Z3363⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3439,(R (R (R Z7433 u24 24) u64 64) u80 80),(R u1 Z18 1)⟩,⟨Z883,Z4426,Z883,Z883⟩,⟨(R u124 Z1458 124),Z5426,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R (R Z2457 u40 40) u44 44),(R Z6476 u24 24),(R (R Z2457 u40 40) u44 44),(R (R Z2457 u40 40) u44 44)⟩⟩,⟨⟨Z154,Z3684,(R Z7542 u40 40),Z154⟩,⟨Z1028,Z4655,Z1028,Z1028⟩,⟨Z1647,Z5571,Z1647,Z1647⟩,⟨(R u113 Z2602 113),Z6759,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z374 u24 24),Z3879,(R Z7706 u40 40),(R Z374 u24 24)⟩,⟨Z1180,Z4848,Z1180,Z1180⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z5796 u102 102),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R Z6873 u64 64),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨Z548,Z4104,Z548,Z548⟩,⟨Z1357,Z5006,Z1357,Z1357⟩,⟨(R u108 Z2223 108),Z6212,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z7267 u40 40),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3528,(R (R Z7452 u64 64) u80 80),Z35⟩,⟨Z931,Z4471,Z931,Z931⟩,⟨(R u93 Z1488 93),(R Z5455 u102 102),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2502 49),Z6533,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z184,Z3738,Z7582,Z184⟩,⟨(R u29 Z1051 29),Z4740,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1712,(R Z5618 u102 102),Z1712,Z1712⟩,⟨(R u124 Z2668 124),(R Z6789 u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z400 u80 80),Z3991,(R Z7742 u40 40),(R Z400 u80 80)⟩,⟨Z1232,Z4889,Z1232,Z1232⟩,⟨(R u39 Z2003 39),Z5960,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u124 Z2976 124),(R Z6944 u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z579,Z4276,Z579,Z579⟩,⟨Z1389,Z5050,Z1389,Z1389⟩,⟨(R u124 (R u108 Z2285 108) 124),(R (R Z6304 u24 24) u80 80),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨Z3260,(R Z7320 u24 24),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3585,(R Z7476 u80 80),(R u65 Z67 65)⟩,⟨Z970,Z4526,Z970,Z970⟩,⟨(R u93 Z1528 93),Z5498,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2521 113),Z6596,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3794,(R Z7639 u24 24),(R u65 Z232 65)⟩,⟨(R Z1121 u24 24),Z4799,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1812 u103 103),Z5667,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u62 (R u56 Z2748 56) 62),Z6813,(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨(R Z480 u14 14),Z4023,(R Z7793 u64 64),(R Z480 u14 14)⟩,⟨(R u29 Z1267 29),Z4955,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2136,Z6020,Z2136,Z2136⟩,⟨(R u124 Z3028 124),(R Z7080 u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u108 Z611 108),Z4326,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1414,Z5351,Z1414,Z1414⟩,⟨(R u109 Z2315 109),(R (R Z6348 u64 64) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3331,Z7390,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3642,Z7496,(R u1 Z104 1)⟩,⟨Z999,Z4572,Z999,Z999⟩,⟨(R u93 Z1590 93),Z5532,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2553 113),Z6676,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3849,(R Z7680 u24 24),(R Z296 u102 102)⟩,⟨Z1145,Z4821,Z1145,Z1145⟩,⟨Z1850,Z5716,Z1850,Z1850⟩,⟨(R u56 (R u39 Z2795 39) 56),Z6836,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z509,Z4068,Z7844,Z509⟩,⟨Z1335,Z4980,Z1335,Z1335⟩,⟨Z2187,Z6120,Z2187,Z2187⟩,⟨(R u124 Z3085 124),(R Z7200 u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4368,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨Z1442,Z5377,Z1442,Z1442⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6408,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3393,(R Z7414 u80 80),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3489,(R Z7438 u80 80),(R u65 Z22 65)⟩,⟨Z905,(R Z4434 u102 102),Z905,Z905⟩,⟨(R u29 Z1469 29),(R Z5434 u102 102),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R (R Z2461 u40 40) u44 44) u64 64),(R Z6485 u24 24),(R (R (R Z2461 u40 40) u44 44) u64 64),(R (R (R Z2461 u40 40) u44 44) u64 64)⟩⟩,⟨⟨Z161,Z3710,Z7552,Z161⟩,⟨Z1032,Z4675,Z1032,Z1032⟩,⟨(R Z1656 u80 80),Z5587,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2612 113),Z6768,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3883,(R (R Z7711 u40 40) u64 64),(R (R Z378 u24 24) u40 40)⟩,⟨Z1184,Z4853,Z1184,Z1184⟩,⟨(R Z1946 u40 40),(R Z5806 u102 102),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R Z2916 u61 61),(R Z6877 u64 64),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R u79 Z556 79),Z4253,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1362,Z5015,Z1362,Z1362⟩,⟨Z2241,Z6228,Z2241,Z2241⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7286 u64 64),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3536,(R Z7457 u80 80),(R u1 Z39 1)⟩,⟨Z936,Z4487,Z936,Z936⟩,⟨(R u93 Z1493 93),Z5463,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2508 113),Z6548,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z188,Z3758,(R Z7597 u40 40),Z188⟩,⟨(R u93 Z1077 93),Z4745,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1752,Z5633,Z1752,Z1752⟩,⟨Z2681,Z6793,Z2681,Z2681⟩⟩,⟨⟨Z406,Z3998,(R Z7758 u64 64),Z406⟩,⟨Z1239,Z4938,Z1239,Z1239⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),Z5976,(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,⟨(R Z2997 u126 126),(R Z6984 u40 40),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z589 u44 44),Z4288,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1396,Z5320,Z1396,Z1396⟩,⟨(R u45 Z2297 45),(R Z6313 u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3297 124),(R Z7341 u24 24),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3613,(R Z7480 u80 80),(R u65 Z71 65)⟩,⟨Z980,Z4531,Z980,Z980⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5511,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u49 Z2525 49),(R Z6612 u40 40),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z251,Z3806,(R Z7646 u24 24),Z251⟩,⟨Z1128,Z4803,Z1128,Z1128⟩,⟨(R Z1817 u103 103),(R Z5675 u102 102),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u62 Z2754 62),(R Z6820 u24 24),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z488,Z4028,(R Z7805 u40 40),Z488⟩,⟨(R u93 Z1292 93),Z4960,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2156,Z6036,Z2156,Z2156⟩,⟨(R u124 Z3032 124),(R (R Z7117 u24 24) u64 64),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u78 Z714 78),Z4332,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1419,Z5356,Z1419,Z1419⟩,⟨(R u109 Z2320 109),Z6360,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3339,(R (R Z7399 u24 24) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3651,(R Z7506 u24 24),(R u65 Z118 65)⟩,⟨Z1009,(R Z4595 u102 102),Z1009,Z1009⟩,⟨(R u93 Z1594 93),Z5537,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2557 113),(R Z6685 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u39 Z319 39),Z3855,(R (R Z7687 u24 24) u64 64),(R u39 Z319 39)⟩,⟨Z1160,Z4828,Z1160,Z1160⟩,⟨Z1854,(R Z5724 u102 102),Z1854,Z1854⟩,⟨(R u39 Z2803 39),Z6842,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z528,Z4078,(R Z7850 u64 64),Z528⟩,⟨Z1343,Z4985,Z1343,Z1343⟩,⟨Z2206,Z6136,Z2206,Z2206⟩,⟨(R u124 (R u108 Z3090 108) 124),(R Z7227 u24 24),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨Z795,Z4378,Z795,Z795⟩,⟨(R u124 Z1446 124),(R Z5385 u102 102),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6428,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3399,(R Z7419 u80 80),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3496,(R Z7442 u80 80),(R u65 Z26 65)⟩,⟨Z921,Z4447,Z921,Z921⟩,⟨(R u29 Z1474 29),Z5443,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u108 Z2473 108),Z6500,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨Z165,Z3716,(R Z7563 u64 64),Z165⟩,⟨Z1036,Z4706,Z1036,Z1036⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5593,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2616 113),(R Z6780 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z383,Z3899,Z7725,Z383⟩,⟨Z1196,Z4867,Z1196,Z1196⟩,⟨(R Z1950 u40 40),Z5846,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2942,(R Z6933 u80 80),Z2942,Z2942⟩⟩,⟨⟨Z566,Z4260,Z566,Z566⟩,⟨Z1375,(R Z5023 u102 102),Z1375,Z1375⟩,⟨(R u108 Z2272 108),(R Z6264 u40 40),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7298 u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3563,(R (R Z7462 u40 40) u80 80),(R u1 Z43 1)⟩,⟨Z957,Z4510,Z957,Z957⟩,⟨Z1500,Z5472,Z1500,Z1500⟩,⟨(R u113 Z2512 113),Z6564,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z192,Z3762,Z7618,Z192⟩,⟨Z1095,Z4786,Z1095,Z1095⟩,⟨Z1762,Z5653,Z1762,Z1762⟩,⟨(R u113 Z2708 113),Z6800,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4006,Z7766,(R u65 Z440 65)⟩,⟨(R Z1249 u120 120),Z4942,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u45 Z2084 45),Z5989,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3015,(R Z7053 u80 80),Z3015,Z3015⟩⟩,⟨⟨Z594,Z4296,Z594,Z594⟩,⟨Z1406,(R Z5331 u102 102),Z1406,Z1406⟩,⟨(R u45 Z2302 45),(R Z6325 u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3318,(R Z7354 u40 40),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3617,(R (R Z7485 u64 64) u80 80),(R u1 Z90 1)⟩,⟨Z986,Z4535,Z986,Z986⟩,⟨(R u29 Z1557 29),Z5520,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2529 49),(R Z6624 u40 40),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z272 u14 14),Z3829,(R Z7655 u24 24),(R Z272 u14 14)⟩,⟨Z1135,Z4808,Z1135,Z1135⟩,⟨Z1828,Z5692,Z1828,Z1828⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R Z6825 u24 24),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u78 Z496 78),Z4046,(R Z7810 u40 40),(R u78 Z496 78)⟩,⟨Z1309,Z4967,Z1309,Z1309⟩,⟨(R u108 Z2164 108),Z6060,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3044,(R Z7173 u80 80),Z3044,Z3044⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),Z4343,(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨Z1427,Z5363,Z1427,Z1427⟩,⟨Z2329,(R Z6372 u40 40),Z2329,Z2329⟩,⟨Z3353,(R Z7405 u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3672,Z7516,(R u65 Z128 65)⟩,⟨Z1018,(R Z4600 u102 102),Z1018,Z1018⟩,⟨(R (R Z1628 u24 24) u64 64),Z5546,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2576 49),(R Z6700 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3866,Z7692,(R u79 Z340 79)⟩,⟨(R Z1170 u24 24),Z4833,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u108 Z1859 108),Z5738,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6850,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R Z537 u15 15),(R Z4086 u102 102),(R Z537 u15 15),(R Z537 u15 15)⟩,⟨Z1348,Z4992,Z1348,Z1348⟩,⟨(R Z2211 u44 44),(R Z6173 u80 80),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 (R u108 Z3095 108) 124),Z7238,(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩,⟨⟨(R (R Z799 u14 14) u15 15),Z4395,(R (R Z799 u14 14) u15 15),(R (R Z799 u14 14) u15 15)⟩,⟨Z1450,Z5407,Z1450,Z1450⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6444,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3417,(R (R Z7424 u24 24) u80 80),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3430,(R (R Z7430 u24 24) u80 80),(R u1 Z10 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4419,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u124 Z1455 124),(R Z5422 u102 102),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 (R u79 Z2424 79) 109),(R (R Z6464 u24 24) u40 40),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩⟩,⟨⟨Z147,Z3680,(R Z7531 u40 40),Z147⟩,⟨Z1025,(R Z4619 u102 102),Z1025,Z1025⟩,⟨Z1637,(R Z5558 u102 102),Z1637,Z1637⟩,⟨(R u49 Z2589 49),(R Z6749 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z355,Z3876,Z7700,Z355⟩,⟨Z1177,Z4842,Z1177,Z1177⟩,⟨Z1867,Z5773,Z1867,Z1867⟩,⟨(R Z2839 u103 103),(R (R Z6862 u40 40) u64 64),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u79 Z543 79),Z4099,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1354,Z5002,Z1354,Z1354⟩,⟨(R u108 Z2219 108),Z6196,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7257 u40 40),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3506,(R Z7448 u80 80),(R u65 Z31 65)⟩,⟨Z926,Z4467,Z926,Z926⟩,⟨(R u93 Z1484 93),Z5449,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2493 49),Z6524,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z178,Z3733,(R Z7576 u24 24),Z178⟩,⟨Z1041,Z4737,Z1041,Z1041⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5607,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2652 u60 60),(R (R Z6785 u40 40) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z392,Z3976,Z7736,Z392⟩,⟨Z1228,Z4883,Z1228,Z1228⟩,⟨(R (R u39 Z1999 39) u40 40),Z5942,(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,⟨(R u62 Z2964 62),(R Z6940 u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z573,Z4273,Z573,Z573⟩,⟨Z1384,Z5041,Z1384,Z1384⟩,⟨(R u108 Z2281 108),(R Z6296 u80 80),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3246,(R Z7305 u80 80),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3577,(R (R (R Z7467 u40 40) u64 64) u80 80),(R u65 Z64 65)⟩,⟨Z967,(R Z4518 u102 102),Z967,Z967⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5489,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2517 113),Z6584,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3773,(R Z7634 u24 24),(R u65 Z221 65)⟩,⟨(R Z1117 u24 24),Z4793,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1800,(R Z5663 u102 102),Z1800,Z1800⟩,⟨(R u62 (R u56 Z2736 56) 62),Z6807,(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z459,(R Z4015 u102 102),Z7784,Z459⟩,⟨Z1254,Z4952,Z1254,Z1254⟩,⟨(R u109 Z2121 109),Z6008,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3023 u60 60),(R (R Z7074 u40 40) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z605,Z4318,Z605,Z605⟩,⟨Z1411,Z5342,Z1411,Z1411⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6336 u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3325,(R Z7373 u40 40),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3633,Z7490,(R u1 Z101 1)⟩,⟨Z993,(R Z4556 u102 102),Z993,Z993⟩,⟨(R u93 Z1581 93),Z5526,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2550 113),Z6664,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z285,Z3843,(R (R (R Z7666 u24 24) u40 40) u64 64),Z285⟩,⟨Z1142,(R Z4817 u102 102),Z1142,Z1142⟩,⟨Z1847,Z5710,Z1847,Z1847⟩,⟨(R u56 (R u39 Z2790 39) 56),Z6833,(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R u78 Z502 78),Z4063,(R Z7836 u64 64),(R u78 Z502 78)⟩,⟨Z1327,Z4974,Z1327,Z1327⟩,⟨(R u108 Z2177 108),(R Z6100 u64 64),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u124 Z3082 124),(R Z7196 u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u79 Z768 79),Z4352,(R u79 Z768 79),(R u79 Z768 79)⟩,⟨(R Z1439 u60 60),(R Z5373 u102 102),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6400 u64 64),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3373,(R (R Z7410 u64 64) u80 80),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3470,(R Z7434 u80 80),(R u65 Z19 65)⟩,⟨Z894,Z4427,Z894,Z894⟩,⟨(R u124 Z1459 124),Z5430,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R (R Z2458 u44 44) u64 64),(R Z6480 u24 24),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩⟩,⟨⟨Z158,Z3688,(R Z7543 u40 40),Z158⟩,⟨Z1029,Z4656,Z1029,Z1029⟩,⟨Z1650,Z5572,Z1650,Z1650⟩,⟨(R u113 Z2603 113),(R Z6764 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z375 u40 40),Z3880,(R Z7707 u40 40),(R Z375 u40 40)⟩,⟨Z1181,Z4849,Z1181,Z1181⟩,⟨Z1931,(R Z5797 u102 102),Z1931,Z1931⟩,⟨(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),Z6874,(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨(R u79 Z550 79),Z4118,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1358,Z5007,Z1358,Z1358⟩,⟨(R u108 Z2224 108),Z6216,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z7278,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3531,(R (R Z7453 u40 40) u80 80),(R u1 Z36 1)⟩,⟨Z932,Z4472,Z932,Z932⟩,⟨(R u93 Z1489 93),Z5457,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2505 49),Z6536,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z185,Z3739,Z7583,Z185⟩,⟨(R u29 Z1056 29),Z4741,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1723,(R Z5619 u102 102),Z1723,Z1723⟩,⟨(R u124 Z2669 124),(R Z6790 u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R Z401 u80 80),Z3994,(R Z7743 u40 40),(R Z401 u80 80)⟩,⟨Z1233,Z4893,Z1233,Z1233⟩,⟨Z2074,Z5964,Z2074,Z2074⟩,⟨(R u124 Z2987 124),(R Z6951 u40 40),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z582,(R Z4277 u102 102),Z582,Z582⟩,⟨Z1391,Z5316,Z1391,Z1391⟩,⟨(R u124 (R u108 Z2287 108) 124),(R Z6308 u80 80),(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨Z3261,(R Z7331 u64 64),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3589,(R Z7477 u80 80),(R u65 Z68 65)⟩,⟨Z971,Z4527,Z971,Z971⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5502,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨Z2522,(R Z6600 u64 64),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z233 65),Z3797,(R Z7641 u24 24),(R u65 Z233 65)⟩,⟨Z1122,Z4800,Z1122,Z1122⟩,⟨(R Z1813 u103 103),Z5671,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u62 (R u56 Z2749 56) 62),(R Z6817 u64 64),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z483,Z4025,(R Z7796 u64 64),Z483⟩,⟨(R u93 Z1281 93),Z4956,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2144,Z6024,Z2144,Z2144⟩,⟨(R u124 Z3029 124),(R Z7087 u40 40),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R Z612 u80 80),Z4327,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1415,Z5352,Z1415,Z1415⟩,⟨(R u109 Z2316 109),Z6352,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3333,(R Z7391 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3644,(R Z7500 u64 64),(R u65 Z115 65)⟩,⟨Z1003,Z4587,Z1003,Z1003⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z5533 u102 102),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2554 113),Z6680,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z300,Z3850,(R (R Z7681 u24 24) u64 64),Z300⟩,⟨Z1146,Z4825,Z1146,Z1146⟩,⟨Z1851,(R Z5718 u102 102),Z1851,Z1851⟩,⟨(R u56 Z2796 56),(R Z6838 u64 64),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z512,Z4070,(R Z7845 u64 64),Z512⟩,⟨Z1336,Z4981,Z1336,Z1336⟩,⟨Z2189,(R Z6124 u24 24),Z2189,Z2189⟩,⟨(R u124 (R u108 Z3086 108) 124),(R Z7207 u40 40),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z4370,(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R u124 Z1443 124),Z5381,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6412,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3394,(R (R Z7415 u40 40) u80 80),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3491,(R Z7439 u80 80),(R u65 Z23 65)⟩,⟨Z906,(R Z4435 u102 102),Z906,Z906⟩,⟨(R u29 Z1470 29),Z5436,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u108 Z2466 108),(R Z6488 u24 24),(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z162,Z3712,(R Z7556 u64 64),Z162⟩,⟨Z1033,Z4676,Z1033,Z1033⟩,⟨(R Z1657 u80 80),Z5588,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2613 113),(R Z6771 u40 40),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3884,Z7718,(R (R Z379 u24 24) u40 40)⟩,⟨Z1190,Z4854,Z1190,Z1190⟩,⟨(R Z1947 u40 40),(R Z5810 u102 102),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2928 113),(R Z6880 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u79 Z557 79),Z4254,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1368,Z5016,Z1368,Z1368⟩,⟨(R u108 Z2269 108),(R Z6232 u64 64),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3211,(R Z7294 u80 80),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3538,(R Z7458 u80 80),(R u1 Z40 1)⟩,⟨Z941,Z4494,Z941,Z941⟩,⟨(R u93 Z1495 93),(R Z5464 u102 102),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2509 113),Z6552,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z189,Z3759,(R Z7607 u40 40),Z189⟩,⟨(R u93 Z1082 93),Z4746,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1759 u102 102),Z5638,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2682 49),(R Z6794 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3999,Z7759,(R u1 Z408 1)⟩,⟨Z1241,Z4939,Z1241,Z1241⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),Z5980,(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,⟨Z2999,(R Z7011 u40 40),Z2999,Z2999⟩⟩,⟨⟨(R Z590 u44 44),Z4290,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1400,Z5321,Z1400,Z1400⟩,⟨(R u45 Z2298 45),(R Z6316 u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3309 124),(R (R Z7342 u24 24) u64 64),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨Z87,Z3614,(R Z7481 u80 80),Z87⟩,⟨Z983,Z4532,Z983,Z983⟩,⟨Z1553,(R Z5512 u102 102),Z1553,Z1553⟩,⟨(R u49 Z2526 49),(R Z6613 u40 40),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z263,Z3823,(R Z7647 u24 24),Z263⟩,⟨Z1132,(R Z4804 u102 102),Z1132,Z1132⟩,⟨Z1818,(R Z5679 u102 102),Z1818,Z1818⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R Z6821 u24 24) u40 40),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z489,Z4030,(R Z7806 u40 40),Z489⟩,⟨(R u93 Z1293 93),Z4961,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2157 u44 44),(R Z6044 u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 Z3034 124),(R Z7147 u40 40),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u78 Z715 78),(R Z4334 u102 102),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1421,Z5357,Z1421,Z1421⟩,⟨(R u109 Z2323 109),Z6364,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3341,(R Z7400 u80 80),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3652,(R Z7507 u24 24),(R u65 Z125 65)⟩,⟨(R Z1014 u24 24),(R Z4596 u102 102),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5541,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u113 Z2558 113),(R Z6688 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3856,Z7688,(R u79 Z328 79)⟩,⟨Z1165,(R Z4829 u102 102),Z1165,Z1165⟩,⟨(R u108 Z1855 108),Z5732,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u39 Z2807 39),Z6843,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R Z533 u15 15),Z4079,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨Z1344,Z4986,Z1344,Z1344⟩,⟨Z2207,(R Z6140 u40 40),Z2207,Z2207⟩,⟨(R u124 Z3091 124),(R Z7228 u24 24),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z796,Z4380,Z796,Z796⟩,⟨Z1447,(R Z5389 u102 102),Z1447,Z1447⟩,⟨(R u45 Z2385 45),Z6432,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3403,(R Z7421 u80 80),Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3498,(R (R Z7443 u64 64) u80 80),(R u65 Z27 65)⟩,⟨Z922,Z4450,Z922,Z922⟩,⟨(R u29 Z1475 29),Z5444,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u108 Z2478 108),(R Z6504 u40 40),(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨Z166,Z3718,(R Z7566 u64 64),Z166⟩,⟨Z1037,Z4707,Z1037,Z1037⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5597,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2617 113),(R (R Z6781 u24 24) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z385,(R Z3938 u102 102),(R Z7726 u64 64),Z385⟩,⟨Z1197,(R Z4869 u102 102),Z1197,Z1197⟩,⟨(R u39 Z1989 39),Z5856,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2946,(R (R Z6934 u24 24) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z567,Z4262,Z567,Z567⟩,⟨Z1380,(R Z5024 u102 102),Z1380,Z1380⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6272,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7299 u40 40) u80 80),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3566,(R (R Z7463 u40 40) u80 80),(R u1 Z44 1)⟩,⟨Z958,Z4511,Z958,Z958⟩,⟨(R u29 Z1501 29),(R Z5474 u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2513 113),(R Z6568 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z193,Z3763,Z7623,Z193⟩,⟨Z1101,Z4787,Z1101,Z1101⟩,⟨(R Z1763 u102 102),(R Z5654 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2714 113),Z6801,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4007,(R Z7770 u40 40),(R u65 Z441 65)⟩,⟨(R Z1250 u120 120),(R Z4943 u102 102),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u45 Z2095 45),Z5992,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z3018,(R Z7068 u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u108 Z595 108),Z4310,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1407,Z5335,Z1407,Z1407⟩,⟨(R u45 Z2303 45),(R Z6328 u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3319,Z7359,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3618,(R Z7486 u80 80),(R u1 Z91 1)⟩,⟨Z988,Z4536,Z988,Z988⟩,⟨(R u29 Z1564 29),Z5521,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2530 49),(R (R Z6625 u40 40) u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u78 Z275 78),Z3830,(R (R Z7659 u24 24) u64 64),(R u78 Z275 78)⟩,⟨Z1137,Z4812,Z1137,Z1137⟩,⟨Z1834,Z5693,Z1834,Z1834⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z6828 u24 24) u64 64),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u78 Z497 78),Z4047,(R (R Z7811 u40 40) u64 64),(R u78 Z497 78)⟩,⟨Z1316,Z4968,Z1316,Z1316⟩,⟨(R u108 Z2166 108),Z6064,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3051,Z7177,Z3051,Z3051⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z4346,(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨Z1430,(R Z5364 u102 102),Z1430,Z1430⟩,⟨(R u45 Z2330 45),Z6380,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3355,(R Z7406 u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3674,Z7517,(R u65 Z129 65)⟩,⟨Z1019,(R Z4601 u102 102),Z1019,Z1019⟩,⟨(R Z1629 u64 64),Z5550,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2577 49),Z6704,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3868,Z7694,(R u79 Z343 79)⟩,⟨(R Z1171 u24 24),Z4837,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u108 Z1861 108),Z5742,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R Z2835 u120 120),(R Z6855 u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z538 u15 15),(R Z4087 u102 102),(R Z538 u15 15),(R Z538 u15 15)⟩,⟨Z1349,(R Z4993 u102 102),Z1349,Z1349⟩,⟨(R Z2212 u44 44),Z6180,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z3096 124),(R Z7240 u40 40),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z830,Z4402,Z830,Z830⟩,⟨Z1451,Z5411,Z1451,Z1451⟩,⟨(R u109 Z2411 109),(R Z6448 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3418,(R (R Z7425 u24 24) u80 80),Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3433,(R (R Z7431 u24 24) u80 80),(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4420,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1456,Z5424,Z1456,Z1456⟩,⟨Z2435,(R Z6472 u24 24),Z2435,Z2435⟩⟩,⟨⟨Z148,Z3682,(R Z7540 u40 40),Z148⟩,⟨Z1026,(R Z4620 u102 102),Z1026,Z1026⟩,⟨Z1641,Z5566,Z1641,Z1641⟩,⟨(R u49 Z2590 49),(R Z6752 u24 24),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z358,Z3877,Z7702,Z358⟩,⟨Z1178,Z4843,Z1178,Z1178⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5778,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u56 Z2841 56),Z6869,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u79 Z544 79),Z4102,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1355,(R Z5003 u102 102),Z1355,Z1355⟩,⟨(R u108 Z2220 108),Z6200,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7260,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3512,(R Z7450 u80 80),(R u65 Z32 65)⟩,⟨Z927,Z4468,Z927,Z927⟩,⟨(R u93 Z1485 93),Z5453,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2496 49),Z6528,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z181,Z3735,(R (R Z7577 u24 24) u64 64),Z181⟩,⟨Z1042,Z4738,Z1042,Z1042⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5612,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u124 Z2662 124),(R Z6787 u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z395,Z3986,Z7738,Z395⟩,⟨Z1229,Z4884,Z1229,Z1229⟩,⟨(R (R u39 Z2001 39) u40 40),Z5946,(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,⟨(R u62 Z2965 62),(R Z6941 u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z576,Z4274,Z576,Z576⟩,⟨Z1385,Z5042,Z1385,Z1385⟩,⟨(R u124 (R u108 Z2282 108) 124),(R Z6300 u80 80),(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨Z3258,(R Z7312 u40 40),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3581,(R Z7474 u80 80),(R u65 Z65 65)⟩,⟨Z968,(R Z4519 u102 102),Z968,Z968⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5493,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2518 113),Z6588,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3774,(R Z7637 u24 24),(R u65 Z226 65)⟩,⟨(R Z1118 u24 24),Z4794,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1801,Z5665,Z1801,Z1801⟩,⟨(R u62 Z2742 62),(R Z6810 u40 40),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z462,(R Z4016 u102 102),(R Z7786 u64 64),Z462⟩,⟨(R u29 Z1255 29),Z4953,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2122 109),Z6012,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3024 u60 60),(R Z7077 u80 80),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u108 Z606 108),Z4319,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1412,(R Z5343 u102 102),Z1412,Z1412⟩,⟨(R u109 Z2313 109),(R Z6340 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3326,(R (R Z7376 u40 40) u64 64),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3635,(R Z7493 u40 40),(R u1 Z102 1)⟩,⟨Z997,Z4568,Z997,Z997⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5527,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u113 Z2551 113),Z6668,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u78 Z287 78),Z3847,(R (R Z7677 u24 24) u64 64),(R u78 Z287 78)⟩,⟨Z1143,Z4819,Z1143,Z1143⟩,⟨Z1848,Z5711,Z1848,Z1848⟩,⟨(R u56 Z2791 56),Z6834,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u78 Z503 78),Z4064,(R Z7839 u64 64),(R u78 Z503 78)⟩,⟨Z1330,Z4978,Z1330,Z1330⟩,⟨(R u108 Z2178 108),Z6104,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u124 Z3083 124),(R Z7197 u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4366,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨Z1440,Z5375,Z1440,Z1440⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6401 u24 24),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3375,(R (R Z7411 u24 24) u80 80),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3471,(R Z7435 u80 80),(R u65 Z20 65)⟩,⟨Z900,Z4428,Z900,Z900⟩,⟨Z1460,Z5432,Z1460,Z1460⟩,⟨(R (R Z2459 u40 40) u64 64),(R Z6481 u24 24),(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩⟩,⟨⟨Z159,Z3707,(R Z7544 u40 40),Z159⟩,⟨Z1030,Z4671,Z1030,Z1030⟩,⟨(R Z1653 u80 80),Z5576,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2604 113),Z6766,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3881,(R Z7708 u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1182,(R Z4850 u102 102),Z1182,Z1182⟩,⟨Z1943,(R Z5801 u102 102),Z1943,Z1943⟩,⟨(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),Z6875,(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨(R u79 Z551 79),Z4119,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1359,Z5011,Z1359,Z1359⟩,⟨(R u108 Z2225 108),Z6220,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7284,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3533,(R Z7455 u80 80),(R u1 Z37 1)⟩,⟨Z933,Z4476,Z933,Z933⟩,⟨(R u93 Z1490 93),Z5458,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2506 113),(R Z6537 u40 40),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z186,Z3741,Z7584,Z186⟩,⟨(R u93 Z1070 93),(R Z4742 u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1735,(R Z5620 u102 102),Z1735,Z1735⟩,⟨(R u124 Z2674 124),(R Z6791 u80 80),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R Z404 u80 80),Z3995,(R Z7744 u40 40),(R Z404 u80 80)⟩,⟨Z1235,Z4897,Z1235,Z1235⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),Z5968,(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨(R u124 Z2988 124),(R Z6971 u24 24),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4278 u102 102),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1394,Z5317,Z1394,Z1394⟩,⟨(R u124 (R u108 Z2288 108) 124),(R Z6309 u80 80),(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨Z3263,(R Z7332 u24 24),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3591,(R (R Z7478 u64 64) u80 80),(R u65 Z69 65)⟩,⟨Z972,Z4528,Z972,Z972⟩,⟨(R u93 Z1531 93),Z5509,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2523 49),(R Z6608 u40 40),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z244 u77 77),Z3799,(R (R Z7642 u24 24) u64 64),(R Z244 u77 77)⟩,⟨Z1124,Z4801,Z1124,Z1124⟩,⟨(R Z1814 u103 103),(R Z5673 u102 102),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u56 Z2750 56),(R Z6818 u24 24),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z485 u14 14),Z4026,(R Z7803 u40 40),(R Z485 u14 14)⟩,⟨(R u93 Z1286 93),(R Z4957 u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2145,(R Z6028 u64 64),Z2145,Z2145⟩,⟨(R u124 Z3030 124),(R Z7107 u24 24),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4328,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1416,Z5353,Z1416,Z1416⟩,⟨(R u109 Z2318 109),(R Z6353 u24 24),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3335,(R Z7397 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3647,(R Z7501 u24 24),(R u65 Z116 65)⟩,⟨Z1004,Z4588,Z1004,Z1004⟩,⟨(R u93 Z1592 93),Z5535,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2555 113),Z6681,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z303,Z3852,(R (R Z7684 u24 24) u64 64),Z303⟩,⟨Z1147,Z4826,Z1147,Z1147⟩,⟨(R u108 Z1852 108),(R Z5719 u102 102),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6839,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z516,Z4074,Z7846,Z516⟩,⟨Z1341,(R Z4982 u102 102),Z1341,Z1341⟩,⟨Z2203,Z6128,Z2203,Z2203⟩,⟨(R u124 (R u108 Z3088 108) 124),Z7210,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4371,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨Z1444,(R Z5383 u102 102),Z1444,Z1444⟩,⟨Z2382,Z6416,Z2382,Z2382⟩,⟨Z3395,(R Z7417 u80 80),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3493,(R Z7440 u80 80),(R u65 Z24 65)⟩,⟨Z907,(R Z4436 u102 102),Z907,Z907⟩,⟨(R u29 Z1471 29),Z5438,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u108 Z2467 108),(R (R Z6492 u24 24) u64 64),(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z163,Z3713,Z7559,Z163⟩,⟨Z1034,Z4691,Z1034,Z1034⟩,⟨(R Z1658 u80 80),(R Z5589 u102 102),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2614 113),Z6775,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z380,Z3885,(R Z7722 u64 64),Z380⟩,⟨Z1193,Z4858,Z1193,Z1193⟩,⟨(R Z1948 u40 40),Z5838,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2933 113),(R Z6883 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z562,Z4256,Z562,Z562⟩,⟨Z1369,Z5020,Z1369,Z1369⟩,⟨(R u108 Z2270 108),(R Z6233 u80 80),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7295 u24 24) u80 80),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3540,(R Z7459 u80 80),(R u1 Z41 1)⟩,⟨Z953,Z4495,Z953,Z953⟩,⟨(R u93 Z1497 93),Z5466,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2510 113),Z6556,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z190,Z3760,(R Z7608 u40 40),Z190⟩,⟨(R u93 Z1083 93),Z4750,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1760 u102 102),Z5642,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2687 49),Z6795,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z429,Z4002,Z7761,Z429⟩,⟨Z1244,Z4940,Z1244,Z1244⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z5984 u24 24),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z3011,(R (R Z7015 u40 40) u64 64),Z3011,Z3011⟩⟩,⟨⟨(R Z591 u44 44),Z4294,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1402,Z5322,Z1402,Z1402⟩,⟨(R u45 Z2299 45),(R (R Z6317 u40 40) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3314 u120 120) u126 126),(R Z7345 u40 40),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨Z88,Z3615,(R (R Z7482 u64 64) u80 80),Z88⟩,⟨Z984,Z4533,Z984,Z984⟩,⟨(R u29 Z1554 29),Z5515,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2527 49),(R Z6616 u40 40),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z268 u14 14),Z3826,(R (R Z7651 u24 24) u64 64),(R Z268 u14 14)⟩,⟨Z1133,Z4806,Z1133,Z1133⟩,⟨Z1821,Z5687,Z1821,Z1821⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z6823 u24 24),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u78 Z491 78),Z4031,(R Z7808 u40 40),(R u78 Z491 78)⟩,⟨Z1304,Z4965,Z1304,Z1304⟩,⟨(R Z2158 u44 44),Z6052,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 Z3035 124),(R Z7162 u64 64),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u78 Z716 78),(R Z4335 u102 102),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1424,Z5358,Z1424,Z1424⟩,⟨(R u109 Z2325 109),Z6368,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3351,(R Z7402 u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3656,(R (R Z7511 u24 24) u64 64),(R u65 Z126 65)⟩,⟨Z1016,(R Z4597 u102 102),Z1016,Z1016⟩,⟨Z1606,(R Z5542 u102 102),Z1606,Z1606⟩,⟨Z2574,Z6692,Z2574,Z2574⟩⟩,⟨⟨(R u79 Z331 79),Z3857,(R Z7689 u40 40),(R u79 Z331 79)⟩,⟨Z1167,Z4831,Z1167,Z1167⟩,⟨Z1857,Z5733,Z1857,Z1857⟩,⟨Z2828,(R Z6847 u64 64),Z2828,Z2828⟩⟩,⟨⟨(R Z534 u15 15),Z4080,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨Z1345,Z4990,Z1345,Z1345⟩,⟨Z2209,Z6148,Z2209,Z2209⟩,⟨(R u124 (R u108 Z3092 108) 124),(R Z7233 u24 24),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨Z797,Z4384,Z797,Z797⟩,⟨(R u124 Z1448 124),Z5398,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6436,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3410,(R (R Z7422 u64 64) u80 80),Z3410,Z3410⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3500,(R Z7444 u80 80),(R u65 Z28 65)⟩,⟨Z923,Z4451,Z923,Z923⟩,⟨(R u29 Z1477 29),(R Z5445 u102 102),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2485 u80 80),Z6512,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z167,Z3719,(R Z7567 u24 24),Z167⟩,⟨Z1038,Z4708,Z1038,Z1038⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5599 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2626,(R Z6782 u80 80),Z2626,Z2626⟩⟩,⟨⟨Z386,Z3955,(R Z7729 u64 64),Z386⟩,⟨Z1198,(R Z4870 u102 102),Z1198,Z1198⟩,⟨(R u39 Z1994 39),Z5874,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u62 Z2952 62),(R Z6935 u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z568,Z4266,Z568,Z568⟩,⟨Z1381,(R Z5028 u102 102),Z1381,Z1381⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6280,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨(R Z3237 u61 61),(R Z7302 u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3569,(R (R Z7464 u40 40) u80 80),(R u1 Z45 1)⟩,⟨Z959,Z4512,Z959,Z959⟩,⟨(R u29 Z1502 29),(R Z5475 u102 102),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2514 113),(R Z6569 u40 40),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z194,Z3764,Z7625,Z194⟩,⟨Z1112,Z4789,Z1112,Z1112⟩,⟨Z1765,Z5657,Z1765,Z1765⟩,⟨(R u113 Z2719 113),Z6802,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4008,(R Z7771 u40 40),(R u65 Z446 65)⟩,⟨(R Z1251 u120 120),Z4946,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u45 Z2096 45),Z5993,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R Z3020 u60 60),(R Z7069 u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z599,Z4312,Z599,Z599⟩,⟨Z1408,Z5339,Z1408,Z1408⟩,⟨(R u45 Z2305 45),(R Z6329 u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3320,(R Z7362 u40 40),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3619,(R (R Z7487 u64 64) u80 80),(R u1 Z92 1)⟩,⟨Z989,Z4550,Z989,Z989⟩,⟨(R u29 Z1566 29),Z5522,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2531 49),(R (R Z6628 u40 40) u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z276,Z3832,(R (R Z7661 u24 24) u40 40),Z276⟩,⟨Z1138,Z4813,Z1138,Z1138⟩,⟨(R (R Z1840 u40 40) u44 44),Z5697,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),Z6829,(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u78 Z498 78),Z4048,(R (R Z7814 u40 40) u64 64),(R u78 Z498 78)⟩,⟨Z1321,(R Z4970 u102 102),Z1321,Z1321⟩,⟨Z2171,Z6068,Z2171,Z2171⟩,⟨(R u124 Z3079 124),(R Z7191 u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z4347,(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R Z1435 u60 60),Z5366,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u45 Z2331 45),Z6384,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3357,(R Z7407 u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3675,Z7518,(R u65 Z130 65)⟩,⟨Z1020,(R Z4602 u102 102),Z1020,Z1020⟩,⟨(R (R Z1630 u24 24) u64 64),(R Z5552 u102 102),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u49 Z2578 49),(R Z6708 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z349 u103 103),Z3873,(R Z7696 u64 64),(R Z349 u103 103)⟩,⟨(R Z1172 u24 24),Z4838,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u108 Z1862 108),Z5746,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6857 u40 40),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4088 u102 102),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1350,Z4996,Z1350,Z1350⟩,⟨(R Z2214 u44 44),Z6184,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u124 (R u108 Z3097 108) 124),Z7243,(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4403,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u124 Z1452 124),Z5418,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 (R u79 Z2412 79) 109),(R Z6452 u24 24),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3422,(R (R (R Z7426 u24 24) u40 40) u80 80),Z3422,Z3422⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42876 ok42876)
