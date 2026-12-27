import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1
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
private def s30897 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539285) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 774706002158518302) (lf 1368103) (lf 1368103)) (node (lf 1035945575395639430) (lf 747682759690207244) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638249700) (lf 9076861011850404134926) (lf 15638249700) (lf 15638249700))) (node (node (lf 1188959098322862084) (lf 954870333050617872) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 26941189316623) (lf 8264925065921484406828) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644899552838074382) (lf 101163324604464) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389566549) (lf 9002902910864219226148) (lf 8389566549) (lf 8389566549))) (node (node (lf 9346855575561) (lf 1135006070465912884) (lf 9346855575561) (lf 9346855575561)) (node (lf 1499191) (lf 918829986730311726) (lf 1499191) (lf 1499191)) (node (lf 14967038151) (lf 6051171642093026263048) (lf 14967038151) (lf 14967038151)) (node (lf 17248821441) (lf 7305793459875714990136) (lf 17248821441) (lf 17248821441))) (node (node (lf 10256777044238822162438) (lf 8264852992934283558928) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 499757) (lf 954868679756546112) (lf 499757) (lf 499757)) (node (lf 15101321425) (lf 9076689871766028861448) (lf 15101321425) (lf 15101321425)) (node (lf 3408175) (lf 9003056057440805912656) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1335443) (lf 3473761) (lf 1335443) (lf 1335443)) (node (lf 11208532105) (lf 7084360459103108497438) (lf 11208532105) (lf 11208532105)) (node (lf 5302214667) (lf 828747553117241358) (lf 5302214667) (lf 5302214667)) (node (lf 68726792233005) (lf 8707800032884510294036) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13624254603) (lf 86866250981406) (lf 13624254603) (lf 13624254603)) (node (lf 131404458745999) (lf 7527136367765052981292) (lf 131404458745999) (lf 131404458745999)) (node (lf 5436416017) (lf 140749837656120) (lf 5436416017) (lf 5436416017)) (node (lf 7986896951) (lf 7674674288259443916838) (lf 7986896951) (lf 7986896951))) (node (node (lf 3288473609) (lf 1008911876090232867) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651925158) (lf 819754093060210740) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1007711) (lf 7231799291609604079624) (lf 1007711) (lf 1007711)) (node (lf 3178761) (lf 9002947957855609290808) (lf 3178761) (lf 3178761))) (node (node (lf 1515669) (lf 7527055287578597376016) (lf 1515669) (lf 1515669)) (node (lf 12953575607) (lf 9298122889031309770816) (lf 12953575607) (lf 12953575607)) (node (lf 1892547) (lf 9003083039456151584776) (lf 1892547) (lf 1892547)) (node (lf 3522871) (lf 1153052362329145452) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11074084997) (lf 3424633) (lf 11074084997) (lf 11074084997)) (node (lf 3154485291) (lf 864777995108745246) (lf 3154485291) (lf 3154485291)) (node (lf 114912724082829) (lf 1062934734143586324) (lf 114912724082829) (lf 114912724082829)) (node (lf 61030076637231) (lf 7674728322658879438870) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 112709673787525) (lf 783720904101576748) (lf 112709673787525) (lf 112709673787525)) (node (lf 11215908654132681342992) (lf 8265096202707324796972) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8929188018558074372242) (lf 1044949473161969744) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 206716105719864) (lf 891813885987192880) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 3422724115) (lf 112161125417036) (lf 3422724115) (lf 3422724115)) (node (lf 1515703) (lf 1008905279020580916) (lf 1515703) (lf 1515703)) (node (lf 6510321749) (lf 9002758780282980319240) (lf 6510321749) (lf 6510321749)) (node (lf 3162391) (lf 9002947964452679057476) (lf 3162391) (lf 3162391))) (node (node (lf 999903581552459918) (lf 7822239221555506102288) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1153027620231151800) (lf 8265105227498765598796) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6778560549) (lf 8707754992490189996044) (lf 6778560549) (lf 6778560549)) (lf 3547567))) (node (node (node (lf 4764852231) (lf 711647910458277904) (lf 4764852231) (lf 4764852231)) (node (lf 90671650296583557193433100) (lf 954849988058923038) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8707854109071898132620) (lf 1044925283906158628) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1657385143260282928) (lf 936838887815643172) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 81604190059559036492267526) (lf 95668450951214) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 64324987297813) (lf 7822239238048180518958) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443416773) (lf 140753327054956) (lf 16443416773) (lf 16443416773)) (node (lf 1153060609204256956) (lf 1098987168514752560) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 12147925139) (lf 1135023662652096579) (lf 12147925139) (lf 12147925139)) (node (lf 1548443) (lf 963870381587365942) (lf 1548443) (lf 1548443)) (node (lf 1826911) (lf 8707691939896383438856) (lf 1826911) (lf 1826911)) (node (lf 3227941) (lf 9002947965552190685254) (lf 3227941) (lf 3227941))) (node (node (lf 1351717) (lf 918813494055895056) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 85221278351368) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927719) (lf 738668407435853838) (lf 7449927719) (lf 7449927719)) (lf 3375437)))) (node (node (node (node (lf 1106053) (lf 3473751) (lf 1106053) (lf 1106053)) (node (lf 10847144912192639614982) (lf 7895981169550786134046) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 40136939708425) (lf 882790748511567884) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726091) (lf 7674584206371291693076) (lf 15906726091) (lf 15906726091))) (node (node (lf 1188989885118226438) (lf 1008913528579162128) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 61026049810471) (lf 7527082324569524437036) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436465229) (lf 127553751547952) (lf 5436465229) (lf 5436465229)) (node (lf 139104664576213) (lf 8781587017975575740452) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1140973577) (lf 1008906378532012067) (lf 1140973577) (lf 1140973577)) (node (lf 65424767508519) (lf 9298077843139431333934) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116066455) (lf 8707502788712033533960) (lf 135804116066455) (lf 135804116066455)) (node (lf 3187075) (lf 8781532985775163473976) (lf 3187075) (lf 3187075))) (node (node (lf 10671546503) (lf 6715389541134645952528) (lf 10671546503) (lf 10671546503)) (node (lf 12953559213) (lf 918839882334961728) (lf 12953559213) (lf 12953559213)) (node (lf 17248821457) (lf 8781587002582412951560) (lf 17248821457) (lf 17248821457)) (node (lf 3522863) (lf 9003074071839315427408) (lf 3522863) (lf 3522863)))) (node (node (node (lf 872488965) (lf 3195235) (lf 872488965) (lf 872488965)) (node (lf 15637733513) (lf 7822230222052832739358) (lf 15637733513) (lf 15637733513)) (node (lf 1679437) (lf 1044920335231418382) (lf 1679437) (lf 1679437)) (node (lf 139104127590605) (lf 9076861015148939018260) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7453250302387237781643) (lf 918841536971112478) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176664260750) (lf 918828887084433452) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 123159329734800) (lf 1044942876092203076) (lf 123159329734800) (lf 123159329734800)) (node (lf 16577880247) (lf 1153030367398641702) (lf 16577880247) (lf 16577880247))) (node (node (lf 82209907429028706310520840) (lf 1135012670153392192) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 9076653868811560468630) (lf 864790089333997620) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765696389844770111562) (lf 1153003977105915912) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 3293449) (lf 1153051259327840312) (lf 3293449) (lf 3293449))) (node (node (lf 1269907) (lf 9297942718657935556624) (lf 1269907) (lf 1269907)) (node (lf 12819292335) (lf 963882476215304264) (lf 12819292335) (lf 12819292335)) (node (lf 1925283) (lf 7674485122781442850828) (lf 1925283) (lf 1925283)) (lf 3391803))) (node (node (node (lf 13221601413) (lf 3539321) (lf 13221601413) (lf 13221601413)) (node (lf 15772000427) (lf 9298023791147809767454) (lf 15772000427) (lf 15772000427)) (node (lf 121510062301381) (lf 882790749182656534) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449976937) (lf 8560226081394077073430) (lf 7449976937) (lf 7449976937))) (node (node (lf 918813498284261508) (lf 878307491996762156) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12282405043) (lf 6715425586424339398702) (lf 12282405043) (lf 12282405043)) (node (lf 64327135043605) (lf 140751448268880) (lf 64327135043605) (lf 64327135043605)) (node (lf 1007723) (lf 1098979471933243440) (lf 1007723) (lf 1007723))) (node (node (lf 14161191059) (lf 1008918473160097859) (lf 14161191059) (lf 14161191059)) (node (lf 1581241) (lf 8265105214304626065460) (lf 1581241) (lf 1581241)) (node (lf 6241820749) (lf 891787497708060680) (lf 6241820749) (lf 6241820749)) (node (lf 3440925) (lf 9003056050843736145988) (lf 3440925) (lf 3440925))) (node (node (lf 6509813777) (lf 864770298124697616) (lf 6509813777) (lf 6509813777)) (node (lf 565315) (lf 1135030259721961550) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 1153035863212032012) (lf 15638241445) (lf 15638241445)) (lf 3293509))) (node (node (node (lf 9597689991) (lf 878296495001272336) (lf 9597689991) (lf 9597689991)) (node (lf 90673421238057828838834188) (lf 7896161313535881281566) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535523106831) (lf 91269867372582) (lf 44535523106831) (lf 44535523106831)) (node (lf 7986913395) (lf 140748494602276) (lf 7986913395) (lf 7986913395))) (node (node (lf 87420906365063) (lf 107214061289518) (lf 87420906365063) (lf 87420906365063)) (node (lf 93091568025196665124454420) (lf 864786790799114286) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9003002017000365523092) (lf 1108019659154571380) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249001711) (lf 1071971067906097200) (lf 17249001711) (lf 17249001711))) (node (node (lf 14295670933) (lf 1135030259721961507) (lf 14295670933) (lf 14295670933)) (node (lf 1466539) (lf 8265060179407863906358) (lf 1466539) (lf 1466539)) (node (lf 6376054863) (lf 7305793433487435923464) (lf 6376054863) (lf 6376054863)) (node (lf 3162407) (lf 9003056051943247773766) (lf 3162407) (lf 3162407))) (node (node (lf 10773348923200854310916) (lf 954842291477528592) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1026937276964839618) (lf 891797947497889800) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16040927463) (lf 8707610878401625505806) (lf 16040927463) (lf 16040927463)) (lf 3490125)))) (node (node (node (node (lf 1597573) (lf 3440987) (lf 1597573) (lf 1597573)) (node (lf 15503581351) (lf 7084333437505344225310) (lf 15503581351) (lf 15503581351)) (node (lf 57729796874309) (lf 1062934733606715404) (lf 57729796874309) (lf 57729796874309)) (node (lf 1071986469458493610) (lf 1098959680723877908) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1122439) (lf 774708756708950046) (lf 1122439) (lf 1122439)) (node (lf 91277957943850287122169894) (lf 8264952087519248678956) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535523123217) (lf 17181138992) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104664330421) (lf 8781713118765142343716) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 5435957263) (lf 105564055601216) (lf 5435957263) (lf 5435957263)) (node (lf 93694038668630720082395158) (lf 1135002771931119662) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1843415) (lf 6124985639985762959368) (lf 1843415) (lf 1843415)) (node (lf 3326211) (lf 8560181064089500958776) (lf 3326211) (lf 3326211))) (node (node (lf 14429905047) (lf 774698305979777040) (lf 14429905047) (lf 14429905047)) (node (lf 16980091053) (lf 954868679756595264) (lf 16980091053) (lf 16980091053)) (node (lf 106994141370981130044981282) (lf 8707908112678497615880) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424565) (lf 1153052360450097232) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1409392645) (lf 3408241) (lf 1409392645) (lf 1409392645)) (node (lf 15637880969) (lf 7084369466302363254814) (lf 15637880969) (lf 15637880969)) (node (lf 59928551661581) (lf 140747891392526) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413930598604) (lf 1153011674626949142) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 5167521805) (lf 963857187447791646) (lf 5167521805) (lf 5167521805)) (node (lf 3288719405) (lf 918828887218683948) (lf 3288719405) (lf 3288719405)) (node (lf 123159329734800) (lf 1107993270875504708) (lf 123159329734800) (lf 123159329734800)) (node (lf 1112522164304265398) (lf 9002947947960004640806) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 114908697043081) (lf 112163272884296) (lf 114908697043081) (lf 114908697043081)) (node (lf 4362543159) (lf 8265006135112823734324) (lf 4362543159) (lf 4362543159)) (node (lf 1810587) (lf 7305649318299359805448) (lf 1810587) (lf 1810587)) (node (lf 3195149) (lf 8560181070686570725444) (lf 3195149) (lf 3195149))) (node (node (lf 761869) (lf 810727102998806544) (lf 761869) (lf 761869)) (node (lf 1564847) (lf 123151745400904) (lf 1564847) (lf 1564847)) (node (lf 1876069) (lf 936825693676109836) (lf 1876069) (lf 1876069)) (lf 3522875))) (node (node (node (lf 7231862348606289805445) (lf 3391869) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1417261) (lf 963857187447832606) (lf 1417261) (lf 1417261)) (node (lf 130306155323533) (lf 1062934734277804054) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449944113) (lf 9076861016248450646038) (lf 7449944113) (lf 7449944113))) (node (node (lf 918828891648401540) (lf 94568939372588) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16308953267) (lf 7822230230848925761582) (lf 16308953267) (lf 16308953267)) (node (lf 12544308434414017740820) (lf 1108013062084804712) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 14020088513050675216444) (lf 936856480001851440) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 7748434236364146507923) (lf 116553870327875) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516139) (lf 7527136373262611120182) (lf 516139) (lf 516139)) (node (lf 761933) (lf 1071931485487235080) (lf 761933) (lf 761933)) (node (lf 3359007) (lf 9003074065242245660740) (lf 3359007) (lf 3359007))) (node (node (lf 6510092305) (lf 7896071233846752313360) (lf 6510092305) (lf 6510092305)) (node (lf 1614019) (lf 129752774959212) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 9076861010750892507148) (lf 16443547845) (lf 16443547845)) (lf 3227975))) (node (node (node (lf 10134610055) (lf 819744752043212816) (lf 10134610055) (lf 10134610055)) (node (lf 130303739076749) (lf 9298122870339612098590) (lf 130303739076749) (lf 130303739076749)) (node (lf 61029271330887) (lf 936839992360697894) (lf 61029271330887) (lf 61029271330887)) (node (lf 16443662515) (lf 7674728330355460833316) (lf 16443662515) (lf 16443662515))) (node (node (lf 96217938911367) (lf 864790095440904244) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702591025317) (lf 7896071250339426730030) (lf 134702591025317) (lf 134702591025317)) (node (lf 12618104422856248672326) (lf 630578717843881992) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577847487) (lf 1062977062656868400) (lf 16577847487) (lf 16577847487))) (node (node (lf 30238650327059) (lf 6420178585559972954128) (lf 30238650327059) (lf 30238650327059)) (node (lf 1548349) (lf 1135007169977630774) (lf 1548349) (lf 1548349)) (node (lf 1843423) (lf 8781532959386884407304) (lf 1843423) (lf 1843423)) (node (lf 3309863) (lf 9003074066341757288518) (lf 3309863) (lf 3309863))) (node (node (lf 11611185285) (lf 7896161305839299887120) (lf 11611185285) (lf 11611185285)) (node (lf 8412670172895966150788) (lf 1071941932593037320) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577847527) (lf 7674674275065304383502) (lf 16577847527) (lf 16577847527)) (lf 3440975)))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 1597575) (lf 1597575)) (node (lf 100617059360903) (lf 7895990176750040891422) (lf 100617059360903) (lf 100617059360903)) (node (lf 12101532530700077023300) (lf 698140415144149006) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7315693613) (lf 7674737328758622568468) (lf 7315693613) (lf 7315693613))) (node (node (lf 1187977) (lf 864780749256523806) (lf 1187977) (lf 1187977)) (node (lf 131403384971431) (lf 7896026213243641315372) (lf 131403384971431) (lf 131403384971431)) (node (lf 6510223437) (lf 1044936279022436408) (lf 6510223437) (lf 6510223437)) (node (lf 1103514964915290292) (lf 1153052357497307172) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 44531361882121) (lf 105558351306816) (lf 44531361882121) (lf 44531361882121)) (node (lf 135802102669463) (lf 8265105211006091182126) (lf 135802102669463) (lf 135802102669463)) (node (lf 761931) (lf 8707529810309797806088) (lf 761931) (lf 761931)) (node (lf 3482023) (lf 1153030368606601272) (lf 3482023) (lf 3482023))) (node (node (lf 1237129) (lf 9297933711458680799248) (lf 1237129) (lf 1237129)) (node (lf 4362592287) (lf 7896161332227578953792) (lf 4362592287) (lf 4362592287)) (node (lf 1876163) (lf 8781713103371979554824) (lf 1876163) (lf 1876163)) (node (lf 3408183) (lf 9076861061328427384936) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630683653) (lf 3391859) (lf 4630683653) (lf 4630683653)) (node (lf 1044936279761125512) (lf 8264961087021922041886) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 100344827939109294114947084) (lf 882790749048438804) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298226494919463764140) (lf 936831191234248726) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 81000834017446539126980612) (lf 1008913529518686238) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737416605713) (lf 9298077842039919706156) (lf 35737416605713) (lf 35737416605713)) (node (lf 16309199059) (lf 1062958374113345606) (lf 16309199059) (lf 16309199059)) (node (lf 7852597305) (lf 9003074048749571244070) (lf 7852597305) (lf 7852597305))) (node (node (lf 114358941237384) (lf 117653516124227) (lf 114358941237384) (lf 114358941237384)) (node (lf 12416639157) (lf 1008905279020531764) (lf 12416639157) (lf 12416639157)) (node (lf 1728667) (lf 9002749773083725561864) (lf 1728667) (lf 1728667)) (node (lf 3244303) (lf 1153030369411907652) (lf 3244303) (lf 3244303))) (node (node (lf 10551960982613777367054) (lf 9297969740255699828752) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4362543153) (lf 1135024762163740744) (lf 4362543153) (lf 4362543153)) (node (lf 7315693637) (lf 140746883989516) (lf 7315693637) (lf 7315693637)) (lf 3440961))) (node (node (node (lf 2617319431) (lf 3506557) (lf 2617319431) (lf 2617319431)) (node (lf 26941055082509) (lf 7822338308443889827870) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306960629901) (lf 882795697320525860) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315529777) (lf 1153012775078117412) (lf 7315529777) (lf 7315529777))) (node (node (lf 25840603750411) (lf 1008913530458210348) (lf 25840603750411) (lf 25840603750411)) (node (lf 31339638579237) (lf 7084369475098456277038) (lf 31339638579237) (lf 31339638579237)) (node (lf 16443416787) (lf 1099008061853302892) (lf 16443416787) (lf 16443416787)) (node (lf 141304224719037) (lf 140750642249776) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 3556941829) (lf 138546787237955) (lf 3556941829) (lf 3556941829)) (node (lf 11585104751533025017898) (lf 8265006136212335362102) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 16980386013) (lf 7231952413996934955016) (lf 16980386013) (lf 16980386013)) (node (lf 3522847) (lf 1153055658179723332) (lf 3522847) (lf 3522847))) (node (node (lf 1351843) (lf 79170072281104) (lf 1351843) (lf 1351843)) (node (lf 1613893) (lf 698139315229851656) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 7674521152677973508110) (lf 7449944167) (lf 7449944167)) (lf 3375433))) (node (node (node (lf 13355901063) (lf 918813493921603600) (lf 13355901063) (lf 13355901063)) (node (lf 1062952877763674252) (lf 7084333445201925619756) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100948774286038799349235726) (lf 1098969578946330662) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1108019665060905138) (lf 9076680879959936892964) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 783713206245908618) (lf 954862082686738484) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 9002857885867424759956) (lf 954858784151896110) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104422856248573974) (lf 8559919828922833928200) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 140753462083774) (lf 1099008059235991600) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 47830836371463) (lf 7526983229984559317008) (lf 47830836371463) (lf 47830836371463)) (node (lf 8389140541) (lf 9298122883533751631926) (lf 8389140541) (lf 8389140541)) (node (lf 1826975) (lf 7674737322161552801800) (lf 1826975) (lf 1826975)) (node (lf 3457325) (lf 1153055658313941062) (lf 3457325) (lf 3457325))) (node (node (lf 99517413499013) (lf 9298167898639304491024) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821732469624815622) (lf 698136016963354636) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 8707800029585975410702) (lf 16577781927) (lf 16577781927)) (lf 3375445))))) (node (node (node (node (node (lf 90119) (lf 3359063) (lf 90119) (lf 90119)) (node (lf 56628540203047) (lf 7527046288075924013086) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035945575395639430) (lf 85221546786828) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925227) (lf 1153051256509267982) (lf 1925227) (lf 1925227))) (node (node (lf 9740205138888510980100) (lf 963859940119330832) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 61026184060967) (lf 9297942734051098345516) (lf 61026184060967) (lf 61026184060967)) (node (lf 1712209) (lf 107762541953072) (lf 1712209) (lf 1712209)) (node (lf 8389566517) (lf 1153030367264423972) (lf 8389566517) (lf 8389566517))) (node (node (lf 1140973581) (lf 864791194952532022) (lf 1140973581) (lf 1140973581)) (node (lf 31339772796967) (lf 7822338317239982850094) (lf 31339772796967) (lf 31339772796967)) (node (lf 16577650887) (lf 639585917098639368) (lf 16577650887) (lf 16577650887)) (node (lf 141304224555201) (lf 7674728341350577111096) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 10256777044239291965446) (lf 9297870661063897497616) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8389107757) (lf 963875879145504832) (lf 8389107757) (lf 8389107757)) (node (lf 17248821471) (lf 1153030365385375752) (lf 17248821471) (lf 17248821471)) (node (lf 3440943) (lf 9076843033735778336848) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1597587) (lf 3490145) (lf 1597587) (lf 1597587)) (node (lf 15637733541) (lf 810734799177547806) (lf 15637733541) (lf 15637733541)) (node (lf 15772262603) (lf 882790748645785614) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639757) (lf 9002947938064399990804) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11476787339) (lf 107212987498526) (lf 11476787339) (lf 11476787339)) (node (lf 855780147877691534) (lf 864785691690139692) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6510223377) (lf 140749837393976) (lf 6510223377) (lf 6510223377)) (node (lf 7986667575) (lf 7674728331454972461094) (lf 7986667575) (lf 7986667575))) (node (node (lf 5435957257) (lf 1008911880586788928) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651925142) (lf 7896026217641687826484) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 680011) (lf 7305586267904576503816) (lf 680011) (lf 680011)) (node (lf 3211529) (lf 9076734934150581715000) (lf 3211529) (lf 3211529))) (node (node (lf 1515657) (lf 783705505234534416) (lf 1515657) (lf 1515657)) (node (lf 12953575599) (lf 9298167925027583557696) (lf 12953575599) (lf 12953575599)) (node (lf 1892515) (lf 1153052355618258952) (lf 1892515) (lf 1892515)) (node (lf 3178809) (lf 9076897092324469669996) (lf 3178809) (lf 3178809)))) (node (node (node (lf 13221568645) (lf 3449251) (lf 13221568645) (lf 13221568645)) (node (lf 3154468875) (lf 7822284265248361283614) (lf 3154468875) (lf 3154468875)) (node (lf 130305886871749) (lf 1071941933398343700) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943791) (lf 7674737329858134196246) (lf 16040943791) (lf 16040943791))) (node (node (lf 112711552868493) (lf 878297596391964716) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466419) (lf 8265105209906579554348) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 1062963871671484496) (lf 1744981) (lf 1744981)) (node (lf 206715971502136) (lf 936849882931986480) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 5570207763) (lf 112155421147203) (lf 5570207763) (lf 5570207763)) (node (lf 12953526453) (lf 1135006070466002996) (lf 12953526453) (lf 12953526453)) (node (lf 6510321741) (lf 1153012773199069192) (lf 6510321741) (lf 6510321741)) (node (lf 3277079) (lf 9076734940747651481668) (lf 3277079) (lf 3277079))) (node (node (lf 253969) (lf 7896026197850478526480) (lf 253969) (lf 253969)) (node (lf 140750441922748) (lf 9298167931624653324364) (lf 140750441922748) (lf 140750441922748)) (node (lf 15906709733) (lf 1153030365653811212) (lf 15906709733) (lf 15906709733)) (lf 3178821))) (node (node (node (lf 2617434119) (lf 878288798419763216) (lf 2617434119) (lf 2617434119)) (node (lf 90673421238059478307651620) (lf 963857187447881758) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854107422429315212) (lf 1062939682415673380) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657385142991847472) (lf 1044925280483147812) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 81605370723237347941498886) (lf 107214061240366) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 93089501971846011145191444) (lf 7896026214343152943150) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14295802005) (lf 1099009161364930670) (lf 14295802005) (lf 14295802005)) (node (lf 1153060609204125884) (lf 140750776483888) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 14295408787) (lf 1008923970718318659) (lf 14295408787) (lf 14295408787)) (node (lf 1564851) (lf 1008906378532159542) (lf 1564851) (lf 1564851)) (node (lf 6510338135) (lf 9002839845076273135624) (lf 6510338135) (lf 6510338135)) (node (lf 3260709) (lf 9076734941847163109446) (lf 3260709) (lf 3260709))) (node (node (lf 55528894341157) (lf 7822338300747308433424) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681115941660810297348) (lf 74775045472264) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986798663) (lf 7674584203072756809742) (lf 7986798663) (lf 7986798663)) (lf 3391821)))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 8264916051025648255006) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874311) (lf 891797947766325260) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943819) (lf 8707601874500905631764) (lf 16040943819) (lf 16040943819))) (node (node (lf 1188989885118226436) (lf 1134996725959720976) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 34637770711055) (lf 810742496161595436) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535523155985) (lf 129752774836272) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104664576181) (lf 9002947946860493013028) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 26939175854089) (lf 1008906378532118582) (lf 26939175854089) (lf 26939175854089)) (node (lf 30239992635415) (lf 954858784151945262) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798001593970114710) (lf 9002650693891923230728) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195139) (lf 9076680890955053170744) (lf 3195139) (lf 3195139))) (node (node (lf 12282224791) (lf 7084324422609508073488) (lf 12282224791) (lf 12282224791)) (node (lf 16980123837) (lf 7896125303430559924288) (lf 16980123837) (lf 16980123837)) (node (lf 1153045214564942032) (lf 9002947931467330224136) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3244337) (lf 9076861048134287851600) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1409359877) (lf 3342691) (lf 1409359877) (lf 1409359877)) (node (lf 12416491657) (lf 7896017198347805163550) (lf 12416491657) (lf 12416491657)) (node (lf 42336231399437) (lf 1062934733740933134) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127590573) (lf 1153051256911921172) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1155085) (lf 86866653634590) (lf 1155085) (lf 1155085)) (node (lf 1071961176664227982) (lf 954857684640268332) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14027423888) (lf 1062957274601717828) (lf 14027423888) (lf 14027423888)) (node (lf 16577781975) (lf 8560226090190170095654) (lf 16577781975) (lf 16577781975))) (node (node (lf 79724190736521) (lf 1135012667535679552) (lf 79724190736521) (lf 79724190736521)) (node (lf 1515577) (lf 864790089736650804) (lf 1515577) (lf 1515577)) (node (lf 1827037) (lf 6125057697579801018376) (lf 1827037) (lf 1827037)) (node (lf 3326217) (lf 1153052358839484472) (lf 3326217) (lf 3326217))) (node (node (lf 1269899) (lf 7084360451406527102992) (lf 1269899) (lf 1269899)) (node (lf 12819292319) (lf 1135019264605519944) (lf 12819292319) (lf 12819292319)) (node (lf 1990851) (lf 738667307924226060) (lf 1990851) (lf 1990851)) (lf 3440955))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (node (lf 11745452171) (lf 918821190503039006) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323589) (lf 891797948437413910) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449976913) (lf 8707800033984021921814) (lf 7449976913) (lf 7449976913))) (node (node (lf 7527046280383705464964) (lf 107213927022636) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12148170899) (lf 7084360467899201519662) (lf 12148170899) (lf 12148170899)) (node (lf 12544308438262509879364) (lf 1062977065811017832) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2072701) (lf 1107986671322202160) (lf 2072701) (lf 2072701))) (node (node (lf 12013723795) (lf 1008918479804039244) (lf 12013723795) (lf 12013723795)) (node (lf 499763) (lf 9298122882434240004148) (lf 499763) (lf 499763)) (node (lf 8389369941) (lf 936823494652854280) (lf 8389369941) (lf 8389369941)) (node (lf 3473693) (lf 9076843027138708570180) (lf 3473693) (lf 3473693))) (node (node (lf 532497) (lf 7527136352371890192400) (lf 532497) (lf 532497)) (node (lf 581699) (lf 9298167936022699835476) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 8707908114877520871436) (lf 16443613413) (lf 16443613413)) (lf 3342661))) (node (node (node (lf 10134560903) (lf 783715955024183312) (lf 10134560903) (lf 10134560903)) (node (lf 90673421238059478307602444) (lf 8265096195010743402526) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 61028331806735) (lf 828753601303609382) (lf 61028331806735) (lf 61028331806735)) (node (lf 111830139851395719213236274) (lf 7231952429390097743908) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 96216999387271) (lf 1008901980485607470) (lf 96216999387271) (lf 96216999387271)) (node (lf 93091568025198314593222676) (lf 7527136368864564609070) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1761367) (lf 140753864188020) (lf 1761367) (lf 1761367)) (node (lf 17249001695) (lf 1098992666072973360) (lf 17249001695) (lf 17249001695))) (node (node (lf 117110136283269) (lf 1135030259721961539) (lf 117110136283269) (lf 117110136283269)) (node (lf 1466523) (lf 9298077847537477845046) (lf 1466523) (lf 1466523)) (node (lf 6376054815) (lf 7674728314962298044424) (lf 6376054815) (lf 6376054815)) (node (lf 3211559) (lf 9076843028238220197958) (lf 3211559) (lf 3211559))) (node (node (lf 10773348927598900822020) (lf 963849490866487312) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 954875284410613892) (lf 936833943771676680) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16577798375) (lf 1153012773601722382) (lf 16577798375) (lf 16577798375)) (lf 3539277)))) (node (node (node (node (lf 1138823) (lf 3473755) (lf 1138823) (lf 1138823)) (node (lf 12282290311) (lf 783713201413275678) (lf 12282290311) (lf 12282290311)) (node (lf 44535120437257) (lf 1071941932861472780) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941613) (lf 140747420860436) (lf 1941613) (lf 1941613))) (node (node (lf 9731907717) (lf 878296495940796446) (lf 9731907717) (lf 9731907717)) (node (lf 91277957943850287122169870) (lf 9297969755648862617644) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6510223439) (lf 882806692436803640) (lf 6510223439) (lf 6510223439)) (node (lf 1135041812513980628) (lf 9003074047650059616292) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 44533509398543) (lf 105557948653632) (lf 44533509398543) (lf 44533509398543)) (node (lf 93696104730989123407855654) (lf 7896161322331974303790) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1843413) (lf 666607514862911496) (lf 1843413) (lf 1843413)) (node (lf 3350935) (lf 8707755016679445807160) (lf 3350935) (lf 3350935))) (node (node (lf 100615985488007) (lf 7822194185559232315408) (lf 100615985488007) (lf 100615985488007)) (node (lf 1135012671898681516) (lf 963875879145553984) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1892581) (lf 9003056017858387312648) (lf 1892581) (lf 1892581)) (node (lf 3506485) (lf 1153055658985029712) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483134469) (lf 3457393) (lf 2483134469) (lf 2483134469)) (node (lf 101166211170440) (lf 819741998432305182) (lf 101166211170440) (lf 101166211170440)) (node (lf 100344827939109294114947140) (lf 738675560972320788) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1135037413930598572) (lf 7305658333195195957270) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 42334217707533) (lf 963877533244899358) (lf 42334217707533) (lf 42334217707533)) (node (lf 35737416622097) (lf 7822338316140471222316) (lf 35737416622097) (lf 35737416622097)) (node (lf 1728595) (lf 140750642962500) (lf 1728595) (lf 1728595)) (node (lf 7986913385) (lf 9076734924254977064998) (lf 7986913385) (lf 7986913385))) (node (node (lf 79724123619464) (lf 5235081283) (lf 79724123619464) (lf 79724123619464)) (node (lf 4362543157) (lf 9298023803242437673012) (lf 4362543157) (lf 4362543157)) (node (lf 1827019) (lf 7674584199774221926408) (lf 1827019) (lf 1827019)) (node (lf 3244301) (lf 8707755023276515573828) (lf 3244301) (lf 3244301))) (node (node (lf 1279072875734794252) (lf 7822230214356251344912) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1564831) (lf 138546787237960) (lf 1564831) (lf 1564831)) (node (lf 7852597349) (lf 1062926485121531916) (lf 7852597349) (lf 7852597349)) (lf 3350935))) (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (node (lf 26941055131685) (lf 1008893184392626206) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306960629957) (lf 1071941933532561430) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449747505) (lf 747687701318516772) (lf 7449747505) (lf 7449747505))) (node (node (lf 1171471) (lf 107213927071788) (lf 1171471) (lf 1171471)) (node (lf 16308920467) (lf 7896017207143898185774) (lf 16308920467) (lf 16308920467)) (node (lf 102762974726246480931749908) (lf 1108013059937321064) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 14020088513050138345532) (lf 1044942872669356080) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1220629) (lf 117653516173379) (lf 1220629) (lf 1220629)) (node (lf 417835) (lf 864791189248278582) (lf 417835) (lf 417835)) (node (lf 1024093) (lf 1098953083654111240) (lf 1024093) (lf 1024093)) (node (lf 3440927) (lf 9076861041537218084932) (lf 3440927) (lf 3440927))) (node (node (lf 1297089473536049168) (lf 8265006115321614434320) (lf 1297089473536049168) (lf 1297089473536049168)) (node (lf 1630403) (lf 130852286586990) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 1153051256375050252) (lf 16443547813) (lf 16443547813)) (lf 3260743))) (node (node (node (lf 11208351879) (lf 864780748316999696) (lf 11208351879) (lf 11208351879)) (node (lf 846771849111306380) (lf 9298167906335885885470) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 52232104501263) (lf 1044926383417786406) (lf 52232104501263) (lf 52232104501263)) (node (lf 16577880275) (lf 8707745998485074772004) (lf 16577880275) (lf 16577880275))) (node (node (lf 6420178585566483398790) (lf 918841538447507508) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 134702322458773) (lf 8265006131814288850990) (lf 134702322458773) (lf 134702322458773)) (node (lf 12617996332616565440534) (lf 6789032397843495747592) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 140753999085790) (lf 1071984262045827120) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 47830836371475) (lf 6641539514444890226704) (lf 47830836371475) (lf 47830836371475)) (node (lf 4362575925) (lf 8265096208204882935862) (lf 4362575925) (lf 4362575925)) (node (lf 15101321375) (lf 9002893888271801679880) (lf 15101321375) (lf 15101321375)) (node (lf 3326247) (lf 9076861042636729712710) (lf 3326247) (lf 3326247))) (node (node (lf 15369347237) (lf 9298113855443775946768) (lf 15369347237) (lf 15369347237)) (node (lf 1630279) (lf 1098963530357309448) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 7674737325460087685134) (lf 16040911047) (lf 16040911047)) (lf 3457359)))) (node (node (node (node (lf 1204363) (lf 3375457) (lf 1204363) (lf 1204363)) (node (lf 127005875364007) (lf 8264925058224903012382) (lf 127005875364007) (lf 127005875364007)) (node (lf 12101532530700077023240) (lf 738675560569667598) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 8389501005) (lf 8707754996888236507156) (lf 8389501005) (lf 8389501005))) (node (node (lf 1006739467) (lf 864777994370547742) (lf 1006739467) (lf 1006739467)) (node (lf 131403384971407) (lf 8264961094718503436332) (lf 131403384971407) (lf 131403384971407)) (node (lf 5436448785) (lf 1062950677531951160) (lf 5436448785) (lf 5436448785)) (node (lf 1135041811574325428) (lf 1153056755543883812) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 3288473613) (lf 954868685058244672) (lf 3288473613) (lf 3288473613)) (node (lf 135801968418967) (lf 9298122879135705120814) (lf 135801968418967) (lf 135801968418967)) (node (lf 1007709) (lf 8781316786604770230280) (lf 1007709) (lf 1007709)) (node (lf 3514795) (lf 8560226100085774745656) (lf 3514795) (lf 3514795))) (node (node (lf 1515671) (lf 6641611572038928285712) (lf 1515671) (lf 1515671)) (node (lf 4228309039) (lf 8265096213702441074752) (lf 4228309039) (lf 4228309039)) (node (lf 1876131) (lf 9003074032256896827400) (lf 1876131) (lf 1876131)) (node (lf 3424567) (lf 1153051262549065832) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630814725) (lf 3252619) (lf 4630814725) (lf 4630814725)) (node (lf 127555698213000) (lf 9297978755151535980574) (lf 127555698213000) (lf 127555698213000)) (node (lf 100344827939107644646129676) (lf 891797948303196180) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1135037413527748780) (lf 7674674279463350894614) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 95117487743115) (lf 1134996726899245086) (lf 95117487743115) (lf 95117487743115)) (node (lf 4362477613) (lf 963864884029276204) (lf 4362477613) (lf 4362477613)) (node (lf 14295916691) (lf 1071965573368102982) (lf 14295916691) (lf 14295916691)) (node (lf 206716105818216) (lf 9076861025044543668262) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 114358941221000) (lf 123158389325896) (lf 114358941221000) (lf 114358941221000)) (node (lf 12416639157) (lf 1135006070465953844) (lf 12416639157) (lf 12416639157)) (node (lf 1663131) (lf 1153011673687425032) (lf 1663131) (lf 1663131)) (node (lf 3457297) (lf 8560226106682844512324) (lf 3457297) (lf 3457297))) (node (node (lf 855771350710796430) (lf 7084369458605781860368) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11806208975238779568176) (lf 1135030259721961544) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315693605) (lf 8560172032700990390284) (lf 7315693605) (lf 7315693605)) (lf 3473729))) (node (node (node (lf 4764803079) (lf 3539325) (lf 4764803079) (lf 4764803079)) (node (lf 59926672416805) (lf 7896125284738862252062) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707854109071898132676) (lf 891802896575283236) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7047094321) (lf 828752495148138532) (lf 7047094321) (lf 7047094321))) (node (node (lf 43433863536651) (lf 1135001675037114412) (lf 43433863536651) (lf 43433863536651)) (node (lf 31339638464533) (lf 819750794525327406) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916693) (lf 1108015261108060268) (lf 14295916693) (lf 14295916693)) (node (lf 141304224653533) (lf 936857579513495600) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 5704425477) (lf 963886874261880899) (lf 5704425477) (lf 5704425477)) (node (lf 1564861) (lf 9298023804341949300790) (lf 1564861) (lf 1564861)) (node (lf 14832804045) (lf 7305739390291907379208) (lf 14832804045) (lf 14832804045)) (node (lf 3244321) (lf 8560226107782356140102) (lf 3244321) (lf 3244321))) (node (node (lf 1368227) (lf 954842291477479440) (lf 1368227) (lf 1368227)) (node (lf 46734412161093) (lf 698140414741495816) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274567) (lf 8707538820807587446798) (lf 7047274567) (lf 7047274567)) (lf 3408201))) (node (node (node (lf 13356032135) (lf 918841536031588368) (lf 13356032135) (lf 13356032135)) (node (lf 8707709974640019669132) (lf 7527055302971760164908) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364581849158054887438) (lf 1107976778201088038) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2007157) (lf 1153029267752779812) (lf 2007157) (lf 2007157))) (node (node (lf 783713206245908614) (lf 963869282075697204) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 9002839869819446395028) (lf 963865983540854830) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038389123694614) (lf 8707493781512778776584) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 135255903944894) (lf 1108015258624950320) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 47832447049751) (lf 711647911196475408) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094074925) (lf 9298167919530025418806) (lf 4094074925) (lf 4094074925)) (node (lf 1843297) (lf 8560181037701221892104) (lf 1843297) (lf 1843297)) (node (lf 3506477) (lf 1153056757825585222) (lf 3506477) (lf 3506477))) (node (node (lf 125906229502117) (lf 6641602572536254922782) (lf 125906229502117) (lf 125906229502117)) (node (lf 126458200121538) (lf 698139315498287116) (lf 126458200121538) (lf 126458200121538)) (node (lf 15503777959) (lf 8781587005880947834894) (lf 15503777959) (lf 15503777959)) (lf 3391829))))) (node (node (node (node (node (lf 155659) (lf 3408215) (lf 155659) (lf 155659)) (node (lf 10846928735012479320070) (lf 774706002561171486) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535120453701) (lf 76974068727820) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449976939) (lf 9076870019049658892302) (lf 7449976939) (lf 7449976939))) (node (node (lf 9740205138888510980100) (lf 1008895936393117712) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 61026184060943) (lf 6715425585324827770924) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535523156041) (lf 108862053597232) (lf 44535523156041) (lf 44535523156041)) (node (lf 7852433461) (lf 8560226089090658467876) (lf 7852433461) (lf 7852433461))) (node (node (lf 26939175854093) (lf 864791188510081078) (lf 26939175854093) (lf 26939175854093)) (node (lf 31339772796951) (lf 7896125293534955274286) (lf 31339772796951) (lf 31339772796951)) (node (lf 14430036119) (lf 7674485120582419595272) (lf 14430036119) (lf 14430036119)) (node (lf 141304157438144) (lf 8560172056890246201400) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 10671546515) (lf 6420241635954756255760) (lf 10671546515) (lf 10671546515)) (node (lf 1024061) (lf 1008911876090298432) (lf 1024061) (lf 1024061)) (node (lf 15101305041) (lf 8560226073697495678984) (lf 15101305041) (lf 15101305041)) (node (lf 3457327) (lf 1153049061915164752) (lf 3457327) (lf 3457327)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416508041) (lf 7527082316872943042590) (lf 12416508041) (lf 12416508041)) (node (lf 13758980235) (lf 891797947900542990) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639725) (lf 8707908119275567382548) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13624270987) (lf 918823944785068062) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664260774) (lf 7896071249239915102252) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 123709085556881) (lf 891820488761327684) (lf 123709085556881) (lf 123709085556881)) (node (lf 65428660084791) (lf 1153029267886997542) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 44533509398537) (lf 1008911876090257472) (lf 44533509398537) (lf 44533509398537)) (node (lf 9076626847213796245654) (lf 8264961099116549947444) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1007699) (lf 7674521149379438624776) (lf 1007699) (lf 1007699)) (node (lf 3227913) (lf 1153035866164822072) (lf 3227913) (lf 3227913))) (node (node (lf 101165137297544) (lf 7895990169053459496976) (lf 101165137297544) (lf 101165137297544)) (node (lf 12953575583) (lf 112155421147208) (lf 12953575583) (lf 12953575583)) (node (lf 1990891) (lf 1153055654153191432) (lf 1990891) (lf 1990891)) (node (lf 3277113) (lf 1153056760375722092) (lf 3277113) (lf 3277113)))) (node (node (node (lf 10000375941) (lf 3473785) (lf 10000375941) (lf 10000375941)) (node (lf 11745468587) (lf 7896071241543333707806) (lf 11745468587) (lf 11745468587)) (node (lf 112713566560397) (lf 1098963531162615828) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911023) (lf 8707754997987748134934) (lf 16040911023) (lf 16040911023))) (node (node (lf 112711552835717) (lf 810742501865848876) (lf 112711552835717) (lf 112711552835717)) (node (lf 3691421747) (lf 9298122878036193493036) (lf 3691421747) (lf 3691421747)) (node (lf 46734814781461) (lf 1071971070926241872) (lf 46734814781461) (lf 46734814781461)) (node (lf 1024123) (lf 1062950674377408560) (lf 1024123) (lf 1024123))) (node (node (lf 3422740499) (lf 112163272900684) (lf 3422740499) (lf 3422740499)) (node (lf 12953526453) (lf 7896161325630509187124) (lf 12953526453) (lf 12953526453)) (node (lf 8389402717) (lf 828737101985349640) (lf 8389402717) (lf 8389402717)) (node (lf 3375389) (lf 1153035866970128452) (lf 3375389) (lf 3375389))) (node (node (lf 532511) (lf 8264961079325340647440) (lf 532511) (lf 532511)) (node (lf 140750441922744) (lf 1008923970718318670) (lf 140750441922744) (lf 140750441922744)) (node (lf 16443580645) (lf 8560226075896518934540) (lf 16443580645) (lf 16443580645)) (lf 3195205))) (node (node (node (lf 4764917767) (lf 774708755769425936) (lf 4764917767) (lf 4764917767)) (node (lf 90673421184014633310388236) (lf 1008893184392675358) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8707854109071898083468) (lf 1071946881670430756) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1657384043480219696) (lf 1098968476816900132) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 87420906365067) (lf 918841538044854318) (lf 87420906365067) (lf 87420906365067)) (node (lf 93091568025198314593337380) (lf 8264961095818015064110) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16443416725) (lf 1108016360619688046) (lf 16443416725) (lf 16443416725)) (node (lf 1153060608667254972) (lf 1044949469739221040) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 12147925125) (lf 1008923977362178134) (lf 12147925125) (lf 12147925125)) (node (lf 1564843) (lf 1135007169977581622) (lf 1564843) (lf 1564843)) (node (lf 6510338127) (lf 9076626821371245559816) (lf 6510338127) (lf 6510338127)) (node (lf 3309861) (lf 1153035867104346182) (lf 3309861) (lf 3309861))) (node (node (lf 10773132750418740527108) (lf 8265060158517142978576) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 97926681115943859833552900) (lf 828747552714588168) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986798631) (lf 8781388847497343172622) (lf 7986798631) (lf 7986798631)) (lf 3440973)))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 1204357) (lf 1204357)) (node (lf 12282355879) (lf 9297933719155262193694) (lf 12282355879) (lf 12282355879)) (node (lf 44535120453641) (lf 936833944040112140) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943787) (lf 8707610881700160389140) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731907719) (lf 1134986279256612880) (lf 9731907719) (lf 9731907719)) (node (lf 61026049777679) (lf 7822230229749414133804) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750412361) (lf 130852286480432) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104664461525) (lf 9076734923155465437220) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 44531361898505) (lf 1008913531129298998) (lf 44531361898505) (lf 44531361898505)) (node (lf 65424633258007) (lf 963865983540903982) (lf 65424633258007) (lf 65424633258007)) (node (lf 15101255893) (lf 1152999579059339272) (lf 15101255893) (lf 15101255893)) (node (lf 3219847) (lf 1153029269094957112) (lf 3219847) (lf 3219847))) (node (node (lf 14429708439) (lf 774698305577123856) (lf 14429708439) (lf 14429708439)) (node (lf 12685058221) (lf 8265060184905422045248) (lf 12685058221) (lf 12685058221)) (node (lf 843877) (lf 9076734907762302648328) (lf 843877) (lf 843877)) (node (lf 3375413) (lf 1153051260938453072) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 2483101701) (lf 2483101701)) (node (lf 15637880997) (lf 8264952079822667284510) (lf 15637880997) (lf 15637880997)) (node (lf 44535388872717) (lf 1071941932995690510) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307497500845) (lf 738672805482364950) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3020005387) (lf 954852741804097566) (lf 3020005387) (lf 3020005387)) (node (lf 35737416622125) (lf 1008900880974020652) (lf 35737416622125) (lf 35737416622125)) (node (lf 123159329734800) (lf 1071964473856475204) (lf 123159329734800) (lf 123159329734800)) (node (lf 16577781943) (lf 8707800042780114944038) (lf 16577781943) (lf 16577781943))) (node (node (lf 114908697059469) (lf 112155286896675) (lf 114908697059469) (lf 114908697059469)) (node (lf 35737953558581) (lf 7822284277342989189172) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810643) (lf 738665108900970504) (lf 1810643) (lf 1810643)) (node (lf 3490059) (lf 9076897063737167347768) (lf 3490059) (lf 3490059))) (node (node (lf 172045) (lf 810727102596153360) (lf 172045) (lf 172045)) (node (lf 1564855) (lf 116553870327880) (lf 1564855) (lf 1564855)) (node (lf 1990819) (lf 7674584201973245181964) (lf 1990819) (lf 1990819)) (lf 3473723))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (node (lf 15772016811) (lf 86866653675550) (lf 15772016811) (lf 15772016811)) (node (lf 114912724033677) (lf 936833944711200790) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449976881) (lf 8781587010278994346006) (lf 7449976881) (lf 7449976881))) (node (node (lf 918828891648401546) (lf 918828892922937388) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16308936883) (lf 810743595270570030) (lf 16308936883) (lf 16308936883)) (node (lf 12544200348022960848916) (lf 1071984265065775208) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 14020088513050675347548) (lf 140749836845104) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14161207443) (lf 1135019264605519939) (lf 14161207443) (lf 14161207443)) (node (lf 499755) (lf 9298167918430513791028) (lf 499755) (lf 499755)) (node (lf 761941) (lf 1044909887320358920) (lf 761941) (lf 761941)) (node (lf 3490077) (lf 1153049061109858372) (lf 3490077) (lf 3490077))) (node (node (lf 794641) (lf 864770298527350800) (lf 794641) (lf 794641)) (node (lf 614467) (lf 9298167937122211463254) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 1153049057351761932) (lf 15906676933) (lf 15906676933)) (lf 3162439))) (node (node (node (lf 11208302727) (lf 878297594512916496) (lf 11208302727) (lf 11208302727)) (node (lf 95119232770189) (lf 9298113863140357341214) (lf 95119232770189) (lf 95119232770189)) (node (lf 61028197556295) (lf 882796796832153638) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577896691) (lf 7305739405685070168100) (lf 16577896691) (lf 16577896691))) (node (node (lf 96217938927759) (lf 1008913530592428078) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702322573477) (lf 864786791201767470) (lf 134702322573477) (lf 134702322573477)) (node (lf 47834326425623) (lf 140753998405750) (lf 47834326425623) (lf 47834326425623)) (node (lf 17248936159) (lf 1107999865461932080) (lf 17248936159) (lf 17248936159))) (node (node (lf 954862087049461892) (lf 1135030264486920288) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1400987) (lf 963870381587415094) (lf 1400987) (lf 1400987)) (node (lf 6375989279) (lf 8560172030501967134728) (lf 6375989279) (lf 6375989279)) (node (lf 3227943) (lf 1153049061244076102) (lf 3227943) (lf 3227943))) (node (node (lf 88255274414894044026257412) (lf 1008885487811280912) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1026932878448541828) (lf 1044920334828765192) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638257863) (lf 936826793187737614) (lf 15638257863) (lf 15638257863)) (lf 3359055)))) (node (node (node (node (lf 1204359) (lf 3490139) (lf 1204359) (lf 1204359)) (node (lf 15503646887) (lf 783713201815928862) (lf 15503646887) (lf 15503646887)) (node (lf 57729259970569) (lf 1098963530625744908) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742797) (lf 1153022669609173012) (lf 7315742797) (lf 7315742797))) (node (node (lf 9731907717) (lf 878297595452440606) (lf 9731907717) (lf 9731907717)) (node (lf 91277957943849737030778894) (lf 7084369473998944649260) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5436465169) (lf 891813891691561016) (lf 5436465169) (lf 5436465169)) (node (lf 1135041812513980596) (lf 9076861023945032040484) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1140957193) (lf 107215269199936) (lf 1140957193) (lf 1140957193)) (node (lf 93696104730989123407855638) (lf 8265096203806836424750) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15034138836) (lf 7305577260705321746440) (lf 15034138836) (lf 15034138836)) (node (lf 3416479) (lf 9002902921859335503928) (lf 3416479) (lf 3416479))) (node (node (lf 7896026205551422750854) (lf 7895981161854204739600) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362592311) (lf 1008911876090347584) (lf 4362592311) (lf 4362592311)) (node (lf 1925349) (lf 9076842994153359736840) (lf 1925349) (lf 1925349)) (node (lf 3522869) (lf 8781713156148537688168) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630618117) (lf 3482023) (lf 4630618117) (lf 4630618117)) (node (lf 127555698213028) (lf 7822239229252087496734) (lf 127555698213028) (lf 127555698213028)) (node (lf 100344237589254090412032012) (lf 747682760227078164) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1067481769849749676) (lf 7674593214670058078230) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 3020005381) (lf 1008893184392323102) (lf 3020005381) (lf 3020005381)) (node (lf 4362477615) (lf 7896125292435443646508) (lf 4362477615) (lf 4362477615)) (node (lf 5839167571) (lf 936857584546742342) (lf 5839167571) (lf 5839167571)) (node (lf 7986913337) (lf 1153035864956862502) (lf 7986913337) (lf 7986913337))) (node (node (lf 936828446616682632) (lf 13086867528) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1405158271937331252) (lf 918833285130944564) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1826971) (lf 8707601867903835865096) (lf 1826971) (lf 1826971)) (node (lf 3293453) (lf 9002902928456405270596) (lf 3293453) (lf 3293453))) (node (node (lf 1302559) (lf 7896017190651223769104) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 1008922871206674504) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 1071933684510490636) (lf 7047258181) (lf 7047258181)) (lf 3375425))) (node (node (node (lf 1006706695) (lf 3441021) (lf 1006706695) (lf 1006706695)) (node (lf 26941055131661) (lf 1134993975838048286) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793800333) (lf 747687708499165220) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315726417) (lf 7674593222366639472676) (lf 7315726417) (lf 7315726417))) (node (node (lf 25840603766799) (lf 1008900885470511148) (lf 25840603766799) (lf 25840603766799)) (node (lf 8929043885775664726162) (lf 8264952088618760306734) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12544308438262509764628) (lf 140753058881640) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 114852565098911132447113276) (lf 1071964470836232240) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 3556941843) (lf 123151745400899) (lf 3556941843) (lf 3556941843)) (node (lf 1007667) (lf 7822284278442500816950) (lf 1007667) (lf 1007667)) (node (lf 15101305045) (lf 1107960283043069960) (lf 15101305045) (lf 15101305045)) (node (lf 3473695) (lf 1153051260133146692) (lf 3473695) (lf 3473695))) (node (node (lf 303139) (lf 9298023783451228373008) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 698134917183275016) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 1153052355886694412) (lf 15369543845) (lf 15369543845)) (lf 3293511))) (node (node (node (lf 13355835527) (lf 878307490117713936) (lf 13355835527) (lf 13355835527)) (node (lf 1062952877763674276) (lf 6641611587432091074604) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 61028197523471) (lf 1062940781927301158) (lf 61028197523471) (lf 61028197523471)) (node (lf 16577880243) (lf 8781532974780047196196) (lf 16577880243) (lf 16577880243))) (node (node (lf 711647915559436422) (lf 98966985883700) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 6936804533563976614036) (lf 9298023799943902789678) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12618104422856248672278) (lf 7305541231908302716936) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140753999085758) (lf 140753058463792) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 47832446984211) (lf 7084261372214724771856) (lf 47832446984211) (lf 47832446984211)) (node (lf 4362575917) (lf 9298113876334496874550) (lf 4362575917) (lf 4362575917)) (node (lf 1827031) (lf 9076680864566774104072) (lf 1827031) (lf 1827031)) (node (lf 3375405) (lf 1153051260267364422) (lf 3375405) (lf 3375405))) (node (node (lf 12148056197) (lf 8265105194513416765456) (lf 12148056197) (lf 12148056197)) (node (lf 47834058006599) (lf 1107970729612066824) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911015) (lf 1153030365788028942) (lf 16040911015) (lf 16040911015)) (lf 3490127)))) (node (node (node (node (lf 1335435) (lf 3408225) (lf 1335435) (lf 1335435)) (node (lf 8486322024707295297670) (lf 9297942726354516951070) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 747682759824424974) (lf 1663051) (lf 1663051)) (node (lf 8389500973) (lf 1153030366190682132) (lf 8389500973) (lf 8389500973))) (node (node (lf 9814001136676590682123) (lf 878307491057238046) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 105015105872015) (lf 9297978762848117375020) (lf 105015105872015) (lf 105015105872015)) (node (lf 6510223433) (lf 1071957876786708536) (lf 6510223433) (lf 6510223433)) (node (lf 2023543) (lf 936839987327270950) (lf 2023543) (lf 2023543))) (node (node (lf 5435957261) (lf 954868679756505152) (lf 5435957261) (lf 5435957261)) (node (lf 135801968320663) (lf 9298167915131978907694) (lf 135801968320663) (lf 135801968320663)) (node (lf 778323) (lf 6051207670890045292552) (lf 778323) (lf 778323)) (node (lf 3547567) (lf 8707800052675719594040) (lf 3547567) (lf 3547567))) (node (node (lf 12416360585) (lf 7084333429808762830864) (lf 12416360585) (lf 12416360585)) (node (lf 4228309023) (lf 9298113881832055013440) (lf 4228309023) (lf 4228309023)) (node (lf 1925351) (lf 9076861008551869251592) (lf 1925351) (lf 1925351)) (node (lf 3473719) (lf 1153052362060709992) (lf 3473719) (lf 3473719)))) (node (node (node (lf 9463472261) (lf 3375481) (lf 9463472261) (lf 9463472261)) (node (lf 127555698196616) (lf 864777994706092062) (lf 127555698196616) (lf 127555698196616)) (node (lf 100344827939109294114897932) (lf 936833944576983060) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1957999) (lf 9076626829067826954262) (lf 1957999) (lf 1957999))) (node (node (lf 112709673787531) (lf 1134993975838007326) (lf 112709673787531) (lf 112709673787531)) (node (lf 3288702993) (lf 1008900880974069804) (lf 3288702993) (lf 3288702993)) (node (lf 16309215443) (lf 1098987171132375110) (lf 16309215443) (lf 16309215443)) (node (lf 1693418338862825528) (lf 1153051258119880742) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1204243) (lf 138546787188803) (lf 1204243) (lf 1204243)) (node (lf 12953526455) (lf 918833285265195060) (lf 12953526455) (lf 12953526455)) (node (lf 999920077649821850) (lf 7305658325498614562824) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3195157) (lf 8707800059272789360708) (lf 3195157) (lf 3195157))) (node (node (lf 999886538786652302) (lf 819734301850910736) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 141300197744825) (lf 1008918473160114252) (lf 141300197744825) (lf 141300197744825)) (node (lf 7852564549) (lf 7674737324360576057356) (lf 7852564549) (lf 7852564549)) (lf 3506497))) (node (node (node (lf 1543626759) (lf 3383707) (lf 1543626759) (lf 1543626759)) (node (lf 59926672416781) (lf 8265060166213724373022) (lf 59926672416781) (lf 59926672416781)) (node (lf 8117504253868195217548) (lf 936838892849070116) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1657385143260479568) (lf 882795691481890852) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 43433863536647) (lf 1135014320024813612) (lf 43433863536647) (lf 43433863536647)) (node (lf 64325255864357) (lf 7527091332868290822190) (lf 64325255864357) (lf 64325255864357)) (node (lf 16443482325) (lf 1108015258960576620) (lf 16443482325) (lf 16443482325)) (node (lf 141304224653501) (lf 1044943972181000240) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 5704687637) (lf 1008922871206674499) (lf 5704687637) (lf 5704687637)) (node (lf 1548467) (lf 918834384642572342) (lf 1548467) (lf 1548467)) (node (lf 16980353237) (lf 7674674271766769500168) (lf 16980353237) (lf 16980353237)) (node (lf 3178789) (lf 8707800060372300988486) (lf 3178789) (lf 3178789))) (node (node (lf 1400995) (lf 1008885487811231760) (lf 1400995) (lf 1400995)) (node (lf 46734143692805) (lf 738675560167014408) (lf 46734143692805) (lf 46734143692805)) (node (lf 7047274535) (lf 8781325797102559870990) (lf 7047274535) (lf 7047274535)) (lf 3424585))) (node (node (node (lf 7305658333200028598407) (lf 79170072240144) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1062952877763625100) (lf 783720898397323308) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100949364644900102929465358) (lf 140748629696550) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852679253) (lf 7674737337554715590692) (lf 7852679253) (lf 7852679253))) (node (node (lf 783713206178758790) (lf 1008905279020490804) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857884217955877012) (lf 1008901980485648430) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134471) (lf 1152998479547695112) (lf 14430134471) (lf 14430134471)) (node (lf 17249050849) (lf 140753326932016) (lf 17249050849) (lf 17249050849))) (node (node (lf 10256632915856606773254) (lf 7822131135164449013776) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 499765) (lf 918839882200711232) (lf 499765) (lf 499765)) (node (lf 6510321745) (lf 8707754990291166740488) (lf 6510321745) (lf 6510321745)) (node (lf 3522861) (lf 8707908152260916215888) (lf 3522861) (lf 3522861))) (node (node (lf 125905692565637) (lf 6715389548831227346974) (lf 125905692565637) (lf 125905692565637)) (node (lf 117661100425350) (lf 698140415009931276) (lf 117661100425350) (lf 117661100425350)) (node (lf 1908841) (lf 9002947934765865107470) (lf 1908841) (lf 1908841)) (lf 3424597))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 7822194193255813709854) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259987013) (lf 828747552983023628) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040960235) (lf 738671705970737172) (lf 16040960235) (lf 16040960235))) (node (node (lf 1188989884648439812) (lf 1008885487811190800) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 25841409253391) (lf 810742495758942252) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750412365) (lf 114359611818032) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727329169461) (lf 8707800041680603316260) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 44531361898509) (lf 954863182198366262) (lf 44531361898509) (lf 44531361898509)) (node (lf 31339772698647) (lf 8265060175009817395246) (lf 31339772698647) (lf 31339772698647)) (node (lf 16577650839) (lf 8559928836122088685576) (lf 16577650839) (lf 16577650839)) (node (lf 3162371) (lf 8707746009480191049784) (lf 3162371) (lf 3162371))) (node (node (lf 12282159251) (lf 6641602564839673528336) (lf 12282159251) (lf 12282159251)) (node (lf 12953559221) (lf 1135012667535720512) (lf 12953559221) (lf 12953559221)) (node (lf 17248821469) (lf 8707800026287440527368) (lf 17248821469) (lf 17248821469)) (node (lf 3506479) (lf 8781713142954398154832) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1089541) (lf 3162467) (lf 1089541) (lf 1089541)) (node (lf 15637880999) (lf 810734799580200990) (lf 15637880999) (lf 15637880999)) (node (lf 1053954476615417994) (lf 936833944174329870) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 130307900154029) (lf 1153049057888632852) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13624500363) (lf 918821190502998046) (lf 13624500363) (lf 13624500363)) (node (lf 1071952929991475342) (lf 8265006130714777223212) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15034097868) (lf 936856485035114564) (lf 15034097868) (lf 15034097868)) (node (lf 16577880279) (lf 7674737338654227218470) (lf 16577880279) (lf 16577880279))) (node (node (lf 5436219409) (lf 1008913531800387648) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651826838) (lf 9297978767246163886132) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1007691) (lf 8707538817509052563464) (lf 1007691) (lf 1007691)) (node (lf 3260681) (lf 9076861034940148318264) (lf 3260681) (lf 3260681))) (node (node (lf 1302683) (lf 8264925050528321617936) (lf 1302683) (lf 1302683)) (node (lf 1581247) (lf 954875276826345544) (lf 1581247) (lf 1581247)) (node (lf 1925315) (lf 639588116121894924) (lf 1925315) (lf 1925315)) (lf 3359035))) (node (node (node (lf 11074117765) (lf 3506553) (lf 11074117765) (lf 11074117765)) (node (lf 11611234443) (lf 8265006123018195828766) (lf 11611234443) (lf 11611234443)) (node (lf 130305886871693) (lf 85222217875478) (lf 130305886871693) (lf 130305886871693)) (node (lf 131407344877742) (lf 1153030366324899862) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 774698310208405636) (lf 864785697394393132) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3557187603) (lf 9298167914032467279916) (lf 3557187603) (lf 3557187603)) (node (lf 51132995510293) (lf 1107999867945271376) (lf 51132995510293) (lf 51132995510293)) (node (lf 1007731) (lf 1071957873766367280) (lf 1007731) (lf 1007731))) (node (node (lf 12013707411) (lf 963882476215304259) (lf 12013707411) (lf 12013707411)) (node (lf 1515701) (lf 8265096207105371308084) (lf 1515701) (lf 1515701)) (node (lf 794717) (lf 882780298319101960) (lf 794717) (lf 794717)) (node (lf 3391773) (lf 8707908145663846449220) (lf 3391773) (lf 3391773))) (node (node (lf 794655) (lf 9297978747454954586128) (lf 794655) (lf 794655)) (node (lf 140750441906360) (lf 1135024762163740750) (lf 140750441906360) (lf 140750441906360)) (node (lf 15638241477) (lf 8707800028486463782924) (lf 15638241477) (lf 15638241477)) (lf 3227973))) (node (node (node (lf 4765048839) (lf 774698305241579536) (lf 4765048839) (lf 4765048839)) (node (lf 90673421238059478307651596) (lf 1134993975838097438) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 61028331806791) (lf 1098968479434702884) (lf 61028331806791) (lf 61028331806791)) (node (lf 1990771) (lf 1107975676205858852) (lf 1990771) (lf 1990771))) (node (node (lf 96216999387275) (lf 95668451000366) (lf 96216999387275) (lf 96216999387275)) (node (lf 93091568025198314593337364) (lf 9297978763947629002798) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470204565) (lf 140753461534830) (lf 134704470204565) (lf 134704470204565)) (node (lf 1139544861982818492) (lf 1062963868517138480) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 14295408773) (lf 1135024762163740739) (lf 14295408773) (lf 14295408773)) (node (lf 1564827) (lf 7896125297933001785398) (lf 1564827) (lf 1564827)) (node (lf 6510338079) (lf 1153022668803866632) (lf 6510338079) (lf 6510338079)) (node (lf 3326245) (lf 8707908146763358076998) (lf 3326245) (lf 3326245))) (node (node (lf 10773348927599370608674) (lf 9298077826646756917264) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 117111747289221) (lf 882790748243132424) (lf 117111747289221) (lf 117111747289221)) (node (lf 6912794663) (lf 7674593210272011567118) (lf 6912794663) (lf 6912794663)) (lf 3457357)))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 1335429) (lf 1335429)) (node (lf 11745419399) (lf 6641611579735509680158) (lf 11745419399) (lf 11745419399)) (node (lf 57729259986953) (lf 1044920335097200652) (lf 57729259986953) (lf 57729259986953)) (node (lf 15772246187) (lf 828743699055116308) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731907719) (lf 1135014318145765392) (lf 9731907719) (lf 9731907719)) (node (lf 91276186993368266130636814) (lf 7896017206044386557996) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5436465225) (lf 135250333057072) (lf 5436465225) (lf 5436465225)) (node (lf 139104664461493) (lf 1153035864822644772) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3288473615) (lf 1135007169977540662) (lf 3288473615) (lf 3288473615)) (node (lf 65424633159703) (lf 1008901980485697582) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761493) (lf 6051198663690790535176) (lf 1761493) (lf 1761493)) (node (lf 3227907) (lf 7674737348549831868472) (lf 3227907) (lf 3227907))) (node (node (lf 12282159239) (lf 7527046280379342618640) (lf 12282159239) (lf 12282159239)) (node (lf 16980091061) (lf 9298077853035035983936) (lf 16980091061) (lf 16980091061)) (node (lf 843843) (lf 1153035862943596552) (lf 843843) (lf 843843)) (node (lf 3391797) (lf 9076870055333542608976) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630585349) (lf 3375473) (lf 4630585349) (lf 4630585349)) (node (lf 15637717129) (lf 9297969747952281223198) (lf 15637717129) (lf 15637717129)) (node (lf 59928820162573) (lf 1107970730014720014) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127393965) (lf 7674584207470803320854) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3020038157) (lf 954849988058832926) (lf 3020038157) (lf 3020038157)) (node (lf 26941189365777) (lf 1135001672419442732) (lf 26941189365777) (lf 26941189365777)) (node (lf 15034097808) (lf 1098986071620747332) (lf 15034097808) (lf 15034097808)) (node (lf 16577650871) (lf 8781587019075087368230) (lf 16577650871) (lf 16577650871))) (node (node (lf 114908697059465) (lf 112155286896707) (lf 114908697059465) (lf 114908697059465)) (node (lf 3825655861) (lf 7896071253637961613364) (lf 3825655861) (lf 3825655861)) (node (lf 1810635) (lf 6789140484234552836104) (lf 1810635) (lf 1810635)) (node (lf 3522827) (lf 7674737355146901635140) (lf 3522827) (lf 3522827))) (node (node (lf 499725) (lf 7527082309176361648144) (lf 499725) (lf 499725)) (node (lf 12819226783) (lf 117653516173384) (lf 12819226783) (lf 12819226783)) (node (lf 8929278100447367282850) (lf 828739301008605196) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3506491))) (node (node (node (lf 13221798021) (lf 3375485) (lf 13221798021) (lf 13221798021)) (node (lf 8633859947400709554314) (lf 954849988058873886) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121510062301325) (lf 1044920335768289302) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449944145) (lf 9003074039953478221846) (lf 7449944145) (lf 7449944145))) (node (node (lf 918828891447050372) (lf 918841537910636588) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12282388627) (lf 810743595673223214) (lf 12282388627) (lf 12282388627)) (node (lf 12544308438262509879316) (lf 1099005862830047336) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 14020088513050675347516) (lf 891820483057057840) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14161436819) (lf 1135019269370642508) (lf 14161436819) (lf 14161436819)) (node (lf 516147) (lf 864791188845625398) (lf 516147) (lf 516147)) (node (lf 8389369933) (lf 1062924286098276360) (lf 8389369933) (lf 8389369933)) (node (lf 3522845) (lf 8781713136357328388164) (lf 3522845) (lf 3522845))) (node (node (lf 794689) (lf 7822284257551779889168) (lf 794689) (lf 794689)) (node (lf 680003) (lf 85221547401228) (lf 680003) (lf 680003)) (node (lf 15906676901) (lf 8781713105571002810380) (lf 15906676901) (lf 15906676901)) (lf 3211591))) (node (node (node (lf 13355786375) (lf 810737552788455440) (lf 13355786375) (lf 13355786375)) (node (lf 103915460010125) (lf 8265105202209998159902) (lf 103915460010125) (lf 103915460010125)) (node (lf 43435743043599) (lf 891803996086911014) (lf 43435743043599) (lf 43435743043599)) (node (lf 16443662547) (lf 7674674287159932289060) (lf 16443662547) (lf 16443662547))) (node (node (lf 96217938911371) (lf 1135002771931029550) (lf 96217938911371) (lf 96217938911371)) (node (lf 101716973625493) (lf 7822284274044454305838) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426780905495) (lf 5239505895649074839560) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248936127) (lf 140751447654448) (lf 17248936127) (lf 17248936127))) (node (node (lf 1237015) (lf 6346391609265000529936) (lf 1237015) (lf 1237015)) (node (lf 855787295240175770) (lf 1008906378532208694) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 15101321431) (lf 8707745983091911983112) (lf 15101321431) (lf 15101321431)) (node (lf 3260711) (lf 8781713137456840015942) (lf 3260711) (lf 3260711))) (node (node (lf 12148121765) (lf 1134986279256702992) (lf 12148121765) (lf 12148121765)) (node (lf 1026937276495052932) (lf 1062934733338279944) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638257831) (lf 140747018207246) (lf 15638257831) (lf 15638257831)) (lf 3408207)))) (node (node (node (node (lf 1335431) (lf 3539291) (lf 1335431) (lf 1335431)) (node (lf 15503515783) (lf 7822203200455068467230) (lf 15503515783) (lf 15503515783)) (node (lf 57729796874249) (lf 1107970729880502284) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742765) (lf 7674728321559367811092) (lf 7315742765) (lf 7315742765))) (node (node (lf 1122437) (lf 810734798842003486) (lf 1122437) (lf 1122437)) (node (lf 96218744414351) (lf 819749695013699628) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436448841) (lf 936849887965347896) (lf 5436448841) (lf 5436448841)) (node (lf 1135041812513849524) (lf 1153051257985663012) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 26939175837705) (lf 918841539252813888) (lf 26939175837705) (lf 26939175837705)) (node (lf 93696104730988573316399126) (lf 9298113871936450363438) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 761939) (lf 7674512142180183867400) (lf 761939) (lf 761939)) (node (lf 3449251) (lf 9076689898154307928120) (lf 3449251) (lf 3449251))) (node (node (lf 1237141) (lf 8264916043329066860560) (lf 1237141) (lf 1237141)) (node (lf 4362592303) (lf 1135012667535769664) (lf 4362592303) (lf 4362592303)) (node (lf 1990885) (lf 1153049057083326472) (lf 1990885) (lf 1990885)) (node (lf 3359031) (lf 9003074085033454960744) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483200005) (lf 3506545) (lf 2483200005) (lf 2483200005)) (node (lf 127554490237064) (lf 7896026205547059920926) (lf 127554490237064) (lf 127554490237064)) (node (lf 100344827885064449117683724) (lf 85222083657748) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1135037413930401964) (lf 8707610882799672016918) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 5167751181) (lf 1008893184392585246) (lf 5167751181) (lf 5167751181)) (node (lf 3288719377) (lf 8265060173910305767468) (lf 3288719377) (lf 3288719377)) (node (lf 7718215763) (lf 1044943975603830854) (lf 7718215763) (lf 7718215763)) (node (lf 7986815033) (lf 8781713119864653971494) (lf 7986815033) (lf 7986815033))) (node (node (lf 936828446616682632) (lf 116553870278723) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 106115288719541) (lf 98961281581108) (lf 106115288719541) (lf 106115288719541)) (node (lf 1728715) (lf 8781388844198808289288) (lf 1728715) (lf 1728715)) (node (lf 3162383) (lf 9076689904751377694788) (lf 3162383) (lf 3162383))) (node (node (lf 2080563215) (lf 8264952072126085890064) (lf 2080563215) (lf 2080563215)) (node (lf 4362575921) (lf 1008923970718318664) (lf 4362575921) (lf 4362575921)) (node (lf 7047258149) (lf 1107962482066325516) (lf 7047258149) (lf 7047258149)) (lf 3408193))) (node (node (node (lf 1543577607) (lf 3473789) (lf 1543577607) (lf 1543577607)) (node (lf 24741897609229) (lf 918821190637289502) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886822541) (lf 90170355744804) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315726385) (lf 8707610890496253411364) (lf 7315726385) (lf 7315726385))) (node (node (lf 43433863553039) (lf 1008900880973979692) (lf 43433863553039) (lf 43433863553039)) (node (lf 1482805) (lf 9297969756748374245422) (lf 1482805) (lf 1482805)) (node (lf 14295916741) (lf 1071986464089030764) (lf 14295916741) (lf 14295916741)) (node (lf 141304224719085) (lf 1098986069003108400) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 5704425491) (lf 123158389325902) (lf 5704425491) (lf 5704425491)) (node (lf 1007659) (lf 7896071254737473241142) (lf 1007659) (lf 1007659)) (node (lf 15101305037) (lf 140746615554056) (lf 15101305037) (lf 15101305037)) (node (lf 3490079) (lf 1153052359644790852) (lf 3490079) (lf 3490079))) (node (node (lf 319523) (lf 918813493921644560) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 698136016694919176) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 6124994650483552600078) (lf 1892455) (lf 1892455)) (lf 3342663))) (node (node (node (lf 11208417415) (lf 79169669586960) (lf 11208417415) (lf 11208417415)) (node (lf 1062944631225090188) (lf 6715398563727063498796) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100949364644900102929465414) (lf 1071947981182058534) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16309182643) (lf 9002893903664964468772) (lf 16309182643) (lf 16309182643))) (node (node (lf 783705509597364358) (lf 98961281540148) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9002857885867424759972) (lf 95662746697774) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104419007622332438) (lf 7674476113383164837896) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 140753998954686) (lf 1071986461069115440) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 30238650327047) (lf 711647910793822224) (lf 30238650327047) (lf 30238650327047)) (node (lf 532541) (lf 8265105215404137693238) (lf 532541) (lf 532541)) (node (lf 14967038111) (lf 1153029265873731592) (lf 14967038111) (lf 14967038111)) (node (lf 3391789) (lf 1153052359779008582) (lf 3391789) (lf 3391789))) (node (node (lf 15369412773) (lf 9298122862643030704144) (lf 15369412773) (lf 15369412773)) (node (lf 98531217785703672605851654) (lf 140747891343368) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781959) (lf 8560226076996030562318) (lf 16577781959) (lf 16577781959)) (lf 3539279)))) (node (node (node (node (lf 1597579) (lf 3440993) (lf 1597579) (lf 1597579)) (node (lf 12416508069) (lf 6715425577628246376478) (lf 12416508069) (lf 12416508069)) (node (lf 5302231115) (lf 85221681004558) (lf 5302231115) (lf 5302231115)) (node (lf 7315497005) (lf 8560226080294565445652) (lf 7315497005) (lf 7315497005))) (node (node (lf 9597722763) (lf 89620801454110) (lf 9597722763) (lf 9597722763)) (node (lf 131403384938639) (lf 864785691287486508) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750363153) (lf 1107986673805738040) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986896983) (lf 140748628820006) (lf 7986896983) (lf 7986896983))) (node (node (lf 44533509398541) (lf 963875879145463872) (lf 44533509398541) (lf 44533509398541)) (node (lf 7010591510958326464662) (lf 7084369478396991160372) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778315) (lf 6124994647185017716744) (lf 778315) (lf 778315)) (node (lf 3383707) (lf 8781587028970692018232) (lf 3383707) (lf 3383707))) (node (node (lf 1220745) (lf 783705504831881232) (lf 1220745) (lf 1220745)) (node (lf 4228243487) (lf 8265105220901695832128) (lf 4228243487) (lf 4228243487)) (node (lf 1990887) (lf 1153051256106614792) (lf 1990887) (lf 1990887)) (node (lf 3506487) (lf 9076870070726705397868) (lf 3506487) (lf 3506487)))) (node (node (node (lf 10000343173) (lf 3408249) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 7527136360068471586846) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 1044920335634071572) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449731119) (lf 7305793441184017317910) (lf 7449731119) (lf 7449731119))) (node (node (lf 95117487743109) (lf 1135014319085289502) (lf 95117487743109) (lf 95117487743109)) (node (lf 4362477585) (lf 1135001672419491884) (lf 4362477585) (lf 4362477585)) (node (lf 14430134419) (lf 1107994370387132486) (lf 14430134419) (lf 14430134419)) (node (lf 206716105818168) (lf 882806686598234160) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 1543675923) (lf 138551552344136) (lf 1543675923) (lf 1543675923)) (node (lf 12953526455) (lf 9298077846437966217268) (lf 12953526455) (lf 12953526455)) (node (lf 1810525) (lf 7674593206973476683784) (lf 1810525) (lf 1810525)) (node (lf 3277077) (lf 8781587035567761784900) (lf 3277077) (lf 3277077))) (node (node (lf 999903581552459926) (lf 7527091316375616405520) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115624304824) (lf 1135019264605536332) (lf 106115624304824) (lf 106115624304824)) (node (lf 7852564517) (lf 8560181039900245147660) (lf 7852564517) (lf 7852564517)) (lf 3522881))) (node (node (node (lf 2617368583) (lf 734173610343907344) (lf 2617368583) (lf 2617368583)) (node (lf 59926403915789) (lf 9298077834343338311710) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707800064226900869260) (lf 936838890701586468) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1657385143260479536) (lf 891802890870849572) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 43433863667727) (lf 864786790463569966) (lf 43433863667727) (lf 43433863667727)) (node (lf 64325255864341) (lf 819750794927980590) (lf 64325255864341) (lf 64325255864341)) (node (lf 14832803989) (lf 140753327317100) (lf 14832803989) (lf 14832803989)) (node (lf 1153060609204256988) (lf 1071965570347876400) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 10182981059645083369476) (lf 1008922877850550356) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1548459) (lf 100060793208886) (lf 1548459) (lf 1548459)) (node (lf 16980353229) (lf 8560117987306438590472) (lf 16980353229) (lf 16980353229)) (node (lf 3195173) (lf 8781587036667273412678) (lf 3195173) (lf 3195173))) (node (node (lf 1466531) (lf 1134986279256653840) (lf 1466531) (lf 1466531)) (node (lf 97926090784102505085681668) (lf 747682759421771784) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7449927751) (lf 6125057700878335901710) (lf 7449927751) (lf 7449927751)) (lf 3457353))) (node (node (node (lf 1122313) (lf 107212048023568) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 7895990184446622285868) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929432590) (lf 101165472088112) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727329415253) (lf 8707755005684329529380) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1187857) (lf 1008913530995081268) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424645268) (lf 1135002771931070510) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16577650899) (lf 5460875831733246869512) (lf 16577650899) (lf 16577650899)) (node (lf 17249050817) (lf 140753461166128) (lf 17249050817) (lf 17249050817))) (node (node (lf 10256777031044682629126) (lf 7895918111459421437968) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8389107765) (lf 105558351347776) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457348688) (lf 9002902895471056437256) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3359023) (lf 8781695128555888640080) (lf 3359023) (lf 3359023))) (node (node (lf 8412526040113556504708) (lf 7084324430306089467934) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 126457193447558) (lf 738675560435449868) (lf 126457193447558) (lf 126457193447558)) (node (lf 860233) (lf 8781713106670514438158) (lf 860233) (lf 860233)) (lf 3490133))))))
set_option maxRecDepth 524288 in
private def p30897 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x449e13f80fca24b3a243748e8ea2470ecc890c5790a31447e00480190ba213841f7511d8d6217c421e511b90321dc288cc53308b5445e20383c90c923a2474791190ee61ecc3eb9105222d446687a91178dd23a3288ac1211cc1444e1418206a2231b5c887c6330b4a1a4a886c6dd06dd442e16f815ea21301ec81651078cda17442d750fb8ba2138484b4fbf87a23efa87ac30f21f51f4e01680291b5905fe1e583f902fe43d43e951058bc613bc1fc440190321ca2193c5f700de1002192c32506c60c9a02ec05d036e05fa87dc1d721f5440e1d38faea203075c140820701c243fe3b6873990761ce287ec1d7040e42ac04350fb8bba018c10443fb87a60fea87cc1d7027e0c1c10490f783021dbc87ac82d0e8543ce03a83fe85ff07d40b582fb85fe0d7417d50f18a060fea877c5c70c011a6e2958697875a1bda31dc69b0b2e1a5a31bc63b0b2a18da876c35b0dfa1be2875c6c50a9e02cc834862104ce43a642b8779906a1de2873c6830d0a2e723bec7c10ef943961208292a1c717540ff431d863a0c6411a4851852621444298780a1c3027c06350df8cda1a5286ec3a9063d43362d6802483d30754019825f03d1044608890cd1b52046c6f650db813e03da86cc09f01e5435e7fa836f0cea0b5286ac66d0d31434e7738ee90c923b920a6c1a7029a14f20dfc579037d08762fc821ca1a303dc123809f04f5433e1c483a707851ec61ac87c10f611e6e421879aa19b043c0818db0a197027c06450c983560322863c4b90cf1431604f80f48223044408e81271b4d430e0ee82470049428602d90a0a1830c2410450bf87460efa85ec27f0c8d42ee2f390b987960fda85bc723010942d602c80671afd341e0888d06a1670d841b68272a163076c2fa85aea15f075c1878081215b0824855c0fb0e4142a685489b90d0226ca854c6830d0a27ca853c0850ebf1d7c852c84d0e451e2e41d878aa147135c29e509da122427404250a187960fdc84fc0850f9a42764258720a137005400d80f4a133132c42a87fd90861ff27dbc6c51f6d425e1e8804307dd42562d786730a7942461e581d72121424e2bd8704a1231da43e682090d460fe2847c04d07dd07b60ea901303d942361cb83ba9083215435f87178e2e2102845c3c907c1422642587cca10f14c429d845ca10b07540f446cf8d8a1b3a841c115024604846d850818546191a83fc601046d1b3636286cca0fb083c323507b8d8a0dfc36750798bd2180283bc3c90b6a10441f050758e661d823d1c76910961e8a839c6910dc503462bc83b30df10336066800b01a13f161d58fc4a0e315d435786f6a0df1a3434485aea0d30e0c31086d28a33069c0df443d8ae241a221bc4370a3210f2836c5410afd41ae2a7861b1f6d41a63809067874e1be2832c55f0dc90f1e37186e50cda172c2d743c5878e0d6c1e2470d809a0faa385c0070e1a1c2a284c60b084d100e03c83d30a1217dc201506387621bea830c5b703d1417e1e98766a0bb0eb437a505b8a06100282cc31d208d415e168836ea0ab0b241905053871e0e440ff47a5905a1e921fec3d307f941461e881d9009e0092827c24504e54136616853ca097175402783ec8f9320643e45049909a1d7a823c66d0d610ff628283fca08b17b481f47678a0a1002389c7130ecd02a60d580a8a087029407a504187a60ff281fc3d307fd40f62f9903b8bf60a92816c3d3205940e60f88024a06f154c2a38ac6a06b11e4819c7190ea940c63ca884ea05f08742fa85f90df540b62fd83fea057076c10e47ed8fda217440d502982c6059c01250278b4a1a52812c3d30805408e1e985fb080540860ed85fb04391f1e3e3873390761cca80fc7750f2b21743f6473f905a1cfa38ec71d0f29200e42687c48fe7217440147198e321fca3bbc8530eed40767d9881ca037405c27d480b904a202a80cc717100d405e40588250f3d40563cd88430fe1404e3e488190ec940461c48ff2a01f1e444218748a01b09147f3500b834e06ac07a50098d060dfc36850078f22210c42a50058e2e1e6c18a5003848a0a92800c5eb0c013ffe2e286950b3e180238ac8510c3a1c5441886649ffb3f7430e88570cc220ce38c88329fbb0e047ee4ffb87120efa7f7c37d1fdd3fe61a483be9fef0ccc1dd4ff583ba077c1b74ff3848a09e27f8c3910c5e1b9a7e3c6c51f8d3fbe36285530d061b427f6c3951f911d1e42987469fd73f541dd4fe98d3a18f437d4fe783de0e3413941c181e207020a6c14d037d1e3e429878e9fcb0f541eb853c9fc712d42674fe1896a13d27dacfb50cc93f7e30e82669fbb154c30e86d29fb70b247ecc245071a0dba7ebc6c506661a0c1dd86cf1fab3ecc3db4fd393b2037c4bb4fd1839607144bb4fcf839626f27e6cdaf022a35127e5c6a30eff0eec38fc7b50e3e1dfc3cb829306a60c527e4c2c506293f1e2a986d09f8b069c0c581be9f8717a47e0c5c50c013efe2e883ee904f1d7407dc84b0ed103e607c801301f51efe38e87be8f131c743c447098e12209c2c84785906a1e127dec85d0efd3eee0d381c09f7307d411c4fb78cc21b4c7dac8311f67214c428475190ba1d423abc8250ead3ec628c847c9f5f0d0c1c383be9f5b0e3413a474d86a2099a38dc71b0e993eae2d2859d034e06fc0c6818b0d613ea615a863f0cc53e9e308836d0a79) (ReplayFast.packedGroup 6 0x8760b780891cc2087474586b321f908763e68e6103ae02242ed83cb21f639c42da8039043a0fe43e7884d10521f141f184c30cae3a3c74386150b961b5c3338692843b39840eb80890bb6087489682070d46449210ec7cd21f639c401c80890b6a176c62f876b043a213434f88290f8a1854747417f82fe08943e6417f9cde022473e87cd02fe101c73890fb226905fe3e6817f22b10a7674486511cc1087601c83cb0ed61dcc42687b30f8a1f5c1f083e307f20fdc26384c50ad2107c294880709e906fe7378089221602242fe8507063a17e48a8417f9cde382473e87cd037e3954036817e837f02241e587cd2236455c35c8e8d0ed63a2c42690fb0f8a39c42da8039222e0f8c74384c3227e3a3a0bfc7cd0132382473780891cfa17f47308235077245740bf816f18ba378c08781b7139220b44bb417f8f9a026409f816f013e436c0bf829d18ba06fc07a417f83b602242ed821d21b23a340da84ef02fd436e10690daa1e317dc87847fb90a61fea8b2c07b204534ce0eb828d040d185604483c90b6a0f842c884290c06185474385cb1a65458e1e483e28413075c104515783ae17748ab47cd8f9a39828b0c1010109454604486b90d6219b4745513f8b9644fa892c2832249444e0eb9112a26b1ae474551318a52201e4038843102144a62ee912aa2171adc746476787a617ec3b347cd811217f411e87cd033638ba87cc6071a671b5c31847cd9a6602242fe823721f2015c04483cb081e1f3488290fd9d1a3a3c37486511d111f36044840f0f9a212c3909134a1f3442473e50f7a156020284ec07922a1136e26d853c9d0b17b41ffc3d307fd02260448e850bda0f4c84e83ff80de0ffa84ed09d1caa34cc02c80891d0a43dc03c80751c5e378c87c85c71ce200bc87e8e8d0bca042485750fd9d0a02242f683d321e143e60448e850bda180287bc089208a3a1284ece85011217b43b4c3d300f60ffa320c10b0101022673e80890c811cde425873681133a141188e611d0a34cc02d91310112175c2f785e91caa3a240eb8283040e1da44258721211f048404047a780b604fc3d34089811234ca3d3c30f09de43dc89646418c8239f2394c5c70f4d02260448e848c831ca48478d330332190239ec5710b151906394908f1a66395473780671d0a38bc3a1876b109a1cf487c910b0b8a3a2c2e38e71213a00e432050f98e5239540338e6f1c5e423c69985e721fa3a3427790f92217067c70450fda0023a12847c07f04651ca67428729045234ca394ce850bde022639480888f4f138c847476f90ba1e9c1ac4729881243bc7384641827e442a044ce850c821dbc03a8de300de34cc03d8e5500a6006473085ed0216022439488190ee244ac2f290f11d1942462f690ee8edf1904742876f04623a143208d3321fa395473e85e7225239840388de300a6042c848912b83ae44aa89ac121000144a6699913100a6021c39587290f6620643eb877100a638bc73e83cb220a3a342f590fd1caa179c0eb82072252398413f85a5050644d284ec5c70b8a427473850fd844e1dbe0488e7d1a6639bc029876f00ee01c472a8de32262179c1e590fd010e09fc146872b0e523a243d988190bd21f5c3b883f9218244b42758e8d0602457e32385a50d611dbe8988e6f00a638bc3b78e551c5e44c41e5805300e6378c08480830e561ecc3eb91051b5a44968928e8ca2a7170c8a34dad8bbe11d485c49bd8b4a191a416c3a503751dbe04390ab0e870c1c89646419d0a41144de86411a663a141188e7d22b239bc03280ff0452395473081d70bce0c1c104876f105a1d0c0cf8e09021e046c09f8de31b5a454c0be49bd8c8234cc74282311379457670481ad1b590fbe1e883ee8fa342e439cc0e30e721f428adc5950c8d26f611489bd22b30664717511586be0a8a4dece551cde0c1c0b78e61077202644e489bd07420c7c1ae83be8e83212c3a04641a22a19028abc307041145361e8914ca183075c86051558cea0dba0c0c13f0301454e0da90c4a2a317b482f514f8b42168c012511b87960c3c882912d22361f528a6c04908ae0fb28a5c455088a14f284ec4c91d15416e1e985eb20b519067428641208a163473e805b229617bc2f58e551d1a44c484e514b8b621802320ce85208a19028a4c1d700b243062f290c0a28f181c31a408b87620dba000c0890002022a352c6070c8d190674286410d49444688886d7048a3f9c31d5145815604ea847c3d1211d19063208e7ca1231da4425872122620212320c05b079644c404287230e561ca4390884d0f66206442588290fae1dc48a08e5503ae179c85d820721223a342f591290cce16443209124a287170c30051418b8644da89fc66d0dae1a4a352ce85208a1a9289ec24d06dd429685287c4a277075c2f2830f04111a967438e850d4a39f289ac6471d1144b60eb85e704111a9602d9131010a1c84425913b1cde44d4352912ca27744d474685e321221ad472a8e8b2273171489bc5ef0c0144d67308e8f0dd219347445131804e00bc01591308d4b3a342f381d707961c8c3958729109a1ecc40c88290fae1dc41fc8209040e1a9413f85910c06181474485e90c8d44ce1d985790ded44c67048e7109c644be1e885c707dd42b60eb8307215a0222896c2271ca944ae1408206a2530f2c0eb85e704120fe418084eb0d61)) (q (ReplayFast.packedGroup 6 0x45d401691571f1545d62e384711ba23bec2d98d9d1d2a00b404287232092096489481e50b7e089c7d18f2705b638a48b9c04d09cd11c602481be88db3e7c8b48f730bbe16cc6ce805b1df6337401790a1010a11b423884670e461c84401904901f6422488983f91d76088c74a85c1225245c68b1908b0a9212d421c87e71019444e2f09112a2d31cfc77d8f9f0b66367470091691e4e45c407d916b044e3aea8b8d1691e4e45c42d98d9d1df6042c02a8721010145c62d98d9d005a08b474a51698b6636748b4916f805e00ac7a987291c5145a62d98d9d1df6042c7cf805522d21c8c390904901f645ac75d85ef04463a548b6cfc122ba3e8a8b5c5e11055457616e915ca2d316cc0408d9ca2cf42747b9510fa21e3dca89ac5e10052040489a515d8b7e07aa7f6c5c11fd945662ef80290232455e23390a08c23108c308515185920c8a39fc5ed1bc5057e39f815ea20316cc6ce9101081201247a9514d8bc201640869135851a44b604290ab040d443e84e8e50a20b16cc6ce840921de3d4a880c5b31b3a103420491048b6716cc0d18f268f47171c28990968ec7101474745b38b661d8c77d8229033e08bc75d81991c520ee474a8e5105b60c1c88d87a3066916ce7cc86b91f4643ec7a991011ee6101c2d95101a2023aec036902c8b67440475d8f991f4a443c7c585890d723e8c87d8f530b663bec25781311ba200d4253842921161f2c389912904423a52880cf9922023e948878f8b0b121ae47d190fb1ea616cc77d8131025e374470080351fbe1dac40185ff211610a425351019f323e94887852f1f151d8e3b18f990bb2176c7cf86671ee51d8e88085e70ec544a601982592109449601c82db03d5446e0318307041116ce2da85b31ea643ec7d151178ad2133c3fe880ea2230e347f9510f8cb63bea885c0670bce444a883c44d1f1544167c58f530b8e06fa880c2291d7543fe32d8f8aa1fb0e241df90f386ca09e2003c733000d1d8e7428f728e7f1cfc3b1452f8b1212ba232c79906290ef638283bd0df5117e22f852f08c91f5e2f380670506119c3eb44df853e17d481544db89be136a876c13f02f941662fc90588e730cfc1df406180c236b41428738a1d70b2417a50e3849a16ba73ac6e91ce9436e2ce8630a1b317a435247c78b72026c01a825d01721f1c84550bb875a0dba10ec1af03620872857c5590dbd3a3e02f8e8ea0ef0ecc838c5791f7541ae2ab845a904b181c4124c5d806a3172834c5bd22c5418602185c707d9038e14080e2a0a7171c83c504b93620ccc4e6502f8a6e1172810c57903793efe2b981bc806304fc018809b0e15139e2738fbea01301bc8204ffd80de3a1a7f8cc5b0a793fb6216908a9fbf017c8944fdd8bba081a7edc5f32049317621690768faf1f5c62e4fc78b9a0fb2747ce550bce0a043eb4e8d8ae63eea745c70107893a2623484671bc9038e07190ff040d1f5e3eb83e1040d3a1e2f690249cfb03643854e718b96444242ec057215d214e02f9100909b1b14835484b8d8a3ff2421c38321d520ee0ed902e90730e0c7ef41bf87a206fa41ac055225120ae02c912a904b0f44883482380ce446a40cc3cb22091d0e0338742902f075483048158d8a41a236ac6c50da9079e0ea81e683cb07540f241eb83aa07aa1efc3c907bd0f961e483e490270cb47f6420b83ae082a102c1d704090fe61e583f8840f075c10341c1875e0702408c6c51fb91f0636290088da31b1436846d38d8a1b4a04ec7c101391e863e087a08eb31f043ac474f8f821d3a3d6c8250f591c3e412870e8fff209441147f5904a1ffa3f4c8250fe91ece41287e88e231ecc388472b8f661caa3eac8190fa91cd640c87348fcf20d43f347df906a1f7a39dc8350e751f7642187dc8f23210c3c8466b90a619aa3d5c8530f551cb6429872c8fc7214c3f147af90ba1eba3cbc85d0f2d1d6e41d875a8e632134398470790961c1a335c8390cd5164641585908a53205c294480f902214a2406c8130a511ebe40685288f5b205429447ab901e14a21acc7af06b11ea63d583588e5f1eb41ac472d8f520d6204ec72f01391c3e396809c800f1c3c00347078e0e001a388c711000d39be36b85cb221d39862d286329cab179c0338469217138be2f983fa9b5b01846d64e0980ce44b26f1c3d321e5317e0ec90e283d316ec0f44c5d80ce42ea416c57121d914261ea85088e1b0f44386482987463fea1fec07907f9201e0ec90528f9f01e482f415183520542127c1dd049d109e1ea842683ff07640ff43eb87a20faa1f8c3d107e10b560ef82d489830f5c26041bd834e06f20ddc1a703751f361c28fc687db0f441f643e987a20fa23e2c3ad20e11dce03d90208d3f0f4482543278abe3fc213ec06100ce377a0dfc44d07d905fe1b483650641022613e8e7d02fe019c72a87cd011208940df429d830a009213ec29d0f9902263e6808900da38bc34f8065205a39f213bc27706be09f2044c327011108762948359043a2052193c1a30f9902267178e551cde0224031817f0f9a0c9c885469f8f9a05fc14ec089053a199e03786158be640fa193c3d30a060c9a263c6070c610fde2e6914c87c70ea47ed421d904a1eba0bfc21d02fd0f863d98772843b067c3e6417f811217fc0bf8e551cfa08747178089223643f4730421d843a382218ec0a301ed) (ReplayFast.packedGroup 6 0x1c9e26c853c8e1f0fd427c46d98fd211f2320c2c50edd16ce1bd8549016e15f60ae81b28a5303b474644e586920f12236c7890fed108621c87e70e950fc66e581311b210ede3d9885886b3215438b86c2866b109c29e430b90ae1f9c21c42a1809a3f1a137c20d0545090e1d0833f07810196121826f00ce019468f426f848634f40318d228487015c02c805b1c6508762e09128828f17142e38f50813b01543204087a24a1d7c000400588da00142738f73013a09bc12181470bd216cc6ce80870e4203ec10e86470b2a1802137c46d000a139c7b9809d0bd24412136c5c920f1090e04e85b322de367210ec147000a11b413f829f1d76074e2f3820682fb44a408b90a6828f02742d98d9d00ae016c887409d88da16cc6ce809d00a6015c02c805b1ca23aec7b985f520bd0276002846d013a139c7b9409d8b66367404e8027005e00ac0148f531c5237440d090691d2a001423685b319b608ec039809f0baa0f440ec8025028e05840b181ff07e209bc13680c306de0a8407b409d8b6636747cc840f20d23a5485687210e4a03ec3c590ff02de02747ee8ebb043e3bec79386b91f46174c0d2804b05e604841dc81ff04a20b0209ec07309bd027613f90691d2a16cc6ce8f99081e42b439090ff0e4e1e943a0800508da027475d807309be087c1808efb1e4e1ae41dc8fa3066a174c16b8fa5027a06d407e80f90016027c051813b03fe09e42c486d907121c1209ed0ed02fa38a409e804b09ca05b204ecf990bb616cc6ce840f215a1c8484483f921fe13b407d90b90ad21c943ad83cb000a034c236863d19ba075c704839b061605ec0ba87070842090c77d8121043a108404e870f0fee14a41ac847d0afa0edc0e950ff9ca243fc883819b1e4d441e2d9832b047543fe002807108da137c14f90ff1c52001403881ad1ba2027c0c580fca1ff41a474a8f99043e3c9c35c8fa308da001414f85f505e645e2856c5b31b3a45c40425069800a16cc0f0906900e608da834cf9920d23dcc8568dd10b66367402d840f1df642f60168117214e4602856c5b303c23e64002846d013e3bec11b829f01ee04b487f506988da139c0024f8b822a0002700c2930f0a1cba3b4c5710ded139e03a86148307011c09d4141899241a202ec80300b2075c01785b50e16458c84584210a9211f438c880c800b00140d08140800b05040cb8f27000a16cc6ce8e0100aa139c7a9802f22ea0214390874101f61da475d8e510e860c1c8568f730bae06dc0c184eb07f5001670085b31b3a042423685b31b3a139c7a984151f3217a42048f7307f613ac84e8e510ed23aec70080551f161c8439b8741036e017400280e105023bea7c5c4e71ea616cc6ce802f1c02015404044e782821da475d85b31b3a380402a8cdd09ce374439484e31f3242f474a802d0b6e3e2c0428417220e1c322dbc5b7005a177402a87230e42412407d881703d620d47ee8209058a0dec143828b22ef1dbc3ba8266a17b050402684e30baa0fba273d1771f32050402684e71f461da475d85dd0b663674700805508da138c1f785930b2a175474a918b0ed642f4103518b8b663674014904922ba068479349bd8b3e26f28bbc729028139f6390874101f61c8c0eb911b060e04fc2c782051cfa43b28b3c2db03c9050677d8e290b6636740a08f270ed23aec0158e0100aa042c140918b01023e6439080fb225608141838e510bce459a0a0c1411c5145d67c58e00828316cc6ce8e01021245d47cc87691d7617742d98d9d065600ac0eb8e0100aa4634042872101f61d047ee8209051605048c78f72828717548bb414180560154042872121121c8c1e590a107f211cc06d870b027e050c0a08315202f405c27a518f88da17cc3e783fb1ca213ac09f805ca31b16cc6ce802b00aa11b42078f730be61f3c1fd8e5109d604fc04087210e8201728c5c7691d7616cc6ce802b1c02015408590f71fbd46262008080a2eb16cc6ce822d1d2a00ac70080551df6042c8b68fa30b8a41e42364f8b8b6604246ce47698ed23e647c59174a2db16fc17080810ebe07aa7c5c7691f323bec8b68e951c0211b42fa8f8aa2db1da41118f988ce319c416a4f8b8b663674016810b00aa0204391904922d91da623685f51f161da28c3c80509e1461602483ea9f1716cc6ce8efb230a3d4c7c5802d00523a546e8869f089a43fa7c5c5b31b3a103c2ed8e011df6042c85084691f163e942c484a7095e113409951858bb616cc6ce840f1df63804085805519ba00bc2da808521421c8c390846908de11cc40190891f16422c1fc842922d202ac7d291838b1204cc25651818b6e44a21f8c5d5009e0fc28bfc3a11f5d45f60508508a2f7183412747698ed23dca8bcc46d0c8e13947cfc5a50b2a1a62236cf9f08da3e643288efaa2c300a402a9160a2ef013c1f744fd8a0213f429e415f82be07aa8b8c1211df545a62da9170a2af138c386446d8b66367477d812108d944062e3847088db3bec7cf85b31b3a45a47b9805b08da44042048dd11ea600a43948e2922ae1c8c390904901f6444c75d82231d2a09640f282db22eb089c79351578b6636746e88029010111b67cf91691ee6177c2d98d9d00b63bec2368f530b8e455c75d82830fae081c7c58771080211c404280291ba1455e2368f531f3e45a47b985df0b66367402d82231d2a))) (q (q (ReplayFast.packedGroup 6 0x1f3239ec7010e7928f606f919e9467129c7c6472f873a1ea4397879b0f0a463a509c1b90eae1e1a488d00705c91a6e21c851f0afd021e0438a3d0692021c51e8911010e28f41e2834b14023f4452a881110aa1c5c3c8838714460e0c3808a53039a1a0c4bb80990d360ac450991170bfa466c519832f0d85466e1af835b06ba083415286e90641445e11d823d041a078451982c5065e0b9234dc087147a0f143808a53039a25dc1a58a01070e288c04c8fd114aa1a0c40888570ef221543c8861d07061a6c2fe823d03c2098c1358353035a0ba234dcfd114aa0d2c500881110ae20cc30e869b0cc9403630e8383102202bc42b877914a13f460438a3d1c2b0e2c1d386ff0785294612082b104cd021e0438fd0949f18842a786d49497153c40a4087810e4732451c35304a60b9234dc493149912ee20f8438810f0d2c5008375010e155c52580b70a7e156452a881510b21c6c0d9815310aa1c5c42787f30aaa293c288858714a21a6c45185691499021e25d80ff069628041ba86fd14aa144c28882bb0c3a293c52884b50d02152c68f885510ae1ff43bc84cf0996054c70a832b0666288c0d6809904d607842e082fb010e39bc6a74e1590b61efc42b8779069628041ba83bb06a206b413348a3896a228c27a832b02de328e04c81a491471a0435f44bb8696280439e8a4d0906129452580b70aa2107c15d861f08721f8c4188571239619821a5d1c90976473425d91c906ee0d2c1958341068e28cc51182c50a2614445278a5102ba1a1435182e70d7e1d2638e88488697472425d91cf14aa0e448eb81cf14a60d2c1bb91d311461d246518a23238240343da8c810ede08fc7f34ca3897647248e78a5523ae073c529834b0722228c3a48099235204ec5258551149a107c70a81530a2614442c48a4f14a2328c25a8685222d44e63fe84ce9c2b144c2c48a4f02ba3852451c3332272288a3a4c5590186292c04c85510156474c1bb88a3056a284c8de8a3323364704511874902ba470e2898a4e8e930e440d987490f220b9c171867b03c21b9c11e82330c5644da8cdc7b50f6e1e5c3a381b302a60694288816f14a23fde351831491471bf4766489f82de13d21a5c4bb2392473c52a91d7039e294c1c888a3113e466c8e880ab018602ec525855106960d3c16180992386288c1628a33030e46f40d28a1302a60ad40d9871b0f7a3fda8e1c1612385474625d91c9239e29540e78a531146227c8ec91d11445476616184bb2392473c52a91d7072244e480681ef220e3b3436b8276a33702341a582c30722466c51982c5144647043db87fb23b201dc8df51d9834a054c0b48511149e29442a684b5099e19ec883519b9146227c8cd51d79fa247228e8c2c523a1475610c90dca3a7228c44f839523a3466c51951cfa3923f448e791c906f212ec8e88513149e337442d87bf23830e3489c91d3056a284c04c81ef238144e619891391465403615a900d1425474e1dd908d072a284c5198c7f07c5474625d91cf2392144c51186830666154c3658a4f0c7605747649179056a0b145098a33013246f28e7d1c9097647360e78a528d371a74351869b1465472e31e863f0df20ec4509473987421ce28e4c4bb22ea28f28e2c57f108f1ffc423519583de0b2c17a4911874e0efa25dd175097607147a981c3139214442898b83170212d42a691c5170e0e442ac89110fc21fe42b886fd0b161b943718483094a184c33d8b7d16fe133c20f91949223245448887f323422d3c8cdc559072215c437e83ad0dca1bdc37c8625233547162898b810a9a14445c184b50d02337442788550fe61ff48d084cf169e054c0ae8b29071a47128e3c7af083e2dfa05dc0bf0175470611e91c10465471616491c383de0bd289cc2c9013244e205dc0bb004947062f782450c02170c13a51bf83de08ca8dec24507520834119823b054a07cc83c51bb8b9a0fba8dcc6a310253fae7f586d0a36f0b9c8dac71d100146ce109831ea3631a1c8bc44bb838a12ea8d7c61b235b0eec7ea86d2a3570edc21951a9894a469e061813aa347107c21944bba2ea3d4c8ba84bb0a262e0434291a2a34b1bf437144bba2ea12ec8d1c34716514686288851317062e042b5817b0d463f8225dd17509762e042898f52897745d47a9854d22ea12ec162815d0656070c1be89c905ce02643c9871b036602ac09980d3233e14445c1517986fe45e28cfc39d0ad605ec35181b9062a1e6c3a9519d89123ea28cdc5f1078d46663fa8846897745d40e2919082a312ec0a8519790021c741755195835a10e28c9c7bf109146461a08b4ea31f0c440db828ea273441c0f7823d227208ca8c6c56d01be06e28c5c511087a0e9c2b886f70be2411a8bcc2e70f2221543685175871245c61d38ff88d9b3ed4366516f838e070c4ee512583de441c887c6d704e9441e0f782f6a20b0e243a550ff8d0a1afa876c1c716c542b620f847ca0d305a417c505f80e6009281ac1211a193e9642c87ff0afd3e8e06182789f33152c3e04f738ae63f127a9c1c7038a2e12793c61d102243a41314efb87161d2a294c3af0a513aee2fb83fa9d2b0e2469e4e518ada05ec1fa9035037138ce2ce86009c53401c1734dd19f661f026cec36904e934f61d387010785347e2a586810da1337634087cc8f4b0e9c1e0475b8ffa132a3a5c3a30785) (ReplayFast.packedGroup 6 0x76c1529205240e47f490486b71821482612c825d18c5481e9038285050231da903c53b0a6a14c429c8c1d05064132902c1ab034e03f28f9c14106c20db413c853b03520d9c29881ab034e322c6018c8d18ae47cc12f846307a200940ed82a518d247f4146920181fa307a0a0c36106da09e429d81a90a6206ac0d381411916300c8408c5704be47cc23183d1004a076c2d1889118d240fc0f48c850eba179c03380fb040e09fc07e88d101be307a8f9cc5704be06a40d588cd0862320c1e880250b360fb2840cc03191614ec0d4853103560764828802508c6320c1e98431190a24c42038409191208bc5f048c398da0a0461146b798022fe45ff828104b647f20a0c14106c20db413c86b7035206ac461825b04ba2ffc0ec802521021964606508184ba0f4c60581ab0352096c5ff90511812300484080670bce1f545ea802f0812236a840c5a70b420db41b3908091b706ac0d380fd201609fc07f912c91ab42ac04248c386c20db413c8141118614c429d846311aa2332464cfaf038a232246ac1a906c214c40d588d5004a186c46e86e50dfe1bf446481cf11b123561b085310c36236c37286ff0dfa231c0e788d4919b06a40d588cd119e0092893c0992015234e0d388d3119e224c06f8c2308622fe2461c36106da09e40d581a907a200942cd86b70a7614c41f68461035606a41e880250b52168c8288367085608dc3ea91f30c8d1f56097900a8857168c2cd860082830d841b682790d6e06a40d58c1118ea050401281d90b36168c631903f197210ac3b5904923021804665442b8356069c2f38067085505061b0836d04f21adc63a8c110c7a06ac0d383d107a632ac65c80350bce019c0a08c6304b2170484287d50eb9050663a83d31972019c2f383d1195600d42cc81ab034e07fc0a08ccb045e2fbc08b8409010a1c843eac0fb085744ac178c207224e30aa0a0cc7507a632e403385e707a232ac01a8bd106da0d9c20385b502820bc43e487d522c6422c62e90b907f2152421584b50ad21eac3f7847d01a60a0415180b711850bc603385e70356069c3b88fdf040e196c615827f198603ce09780f282830f4465583d31972101c2fe8c7500ce00d45f7823b022e0bbc178808518823364391880302811ade0d481ab03b600949008c11240a318c10f82231936332c35b8cdf0dd2336a902c2592407481466583d11956170401a83d3197208a45f78409240548161e98cb907a232ac20388caa40314c429d83d108c6480412d88cf240e47fc298853b07a2118c12d88cf0bea0d84902520784b60f442fa83610a6210c432b8ca9240b186c46e8fc10dcd480e02d817ca4030f44900825d119e10c462c82230cae32a2900cbff044647fe32b8c0ea3fb06a40d588c3118200928fdc25b17fd47e607f900aa0e715741c79072a3ef08341a0823aa3eb182c29e51f383ba076c15142f385e61c728f8c24b055147be1e883d508b547b62a184baa3d71a2c34785aea3c3167c2c98698a3b70eac0c581baa38f11e48d0c719101115de2bb818d0a3109ae1d5819303750996135834d04c93d4e0e68975838e25d2737c1cd10e5293e79d8d8508123d6a40ac4050826356a1a5c08f02710b662a7830b149d021e16c808706963d4a2d9c375055a16ca38ec5d303fd1b56107823285570d041098232854f0aac1b282a6898b026411e44218a863e9440a434b85b2021c1a5871d038a2a7c210853f0aae2df42ac8b870aaa2e0431086c5016e0e048f5884f10ae21643f3871b036613145bf45b38482099a262c56d083e1ebc262843a884339bc0e28a9f0aa20e04289851117022e0c25a856b08422e1c36286210d021b548e3884e88432a7c05b85510852187c2b886fd100247842418b2916fe16cc20f84209cdf07148ed8b7d094a39bc4008b869cdf07148ed84a50a222e0c2b58a9f07021b142a991eb109e215442b87f30ffa1de42898b81096a468434087af169e133c265841d0ae2054c0d6815d07b2162c594845b0c3a0b247378a5105f2466c57451eb838a144c66e8b80a3d312d43d751e7841a0c92175c6af05d52c86199833116414796106817f0549478e2e481fea1ff0ccc87f51e1871e1b9437185cb0c6a1a2c2ce86070df21bcc1d686b0a3bf0ec437c519186ea0aec1dd471d868e0b64043834b0e3920062ac85710dfa162a38ec1c516522a7c2888b830e3a144c5c0471d86f60cac2a6815d0d0a12d426788010e3a0b9c1629190a3bb04b415451db838607144e451d9874e1c048b851d78a8a1f028b7c13d0271210e12082af10850b6604382d91d1645ba8e9c3a31ff1472e24989d8a3171c041c585590dc6462c8e0c38b0e06090a8deca5105263ef43ba42d9810e0d2c16c5171870e0d141e051398482037c14950eda272215216cc2d91d170d2474542eb83220c8a16cd171237a0d241c391cb07160dc40e38bbb0d8a187440885530d06213c42a885710b21e4438b87790e3602641e282eb065e43b48cd91c1073e0ac4120826305b21dba175c37105d606b40ae8a51176a143c8e086bf176e466c35190ec85d706cc17581e104b208f411991411d8947463c882e4a39f0e9c8e6c6ff0781472e0e38b38a3931bfc37151c1838e2bf28dec1c71559463e06f846d852611b423e517787463eba88bc54f0da5401e12091768ce719cc2604fd19082)) (q (ReplayFast.packedGroup 6 0x170c0278043009a180461b8be10bde17b42f58c69190a323c3d38c47033608ca0a0c1a906ce0dac0d3819503360c82001c1410006322c60185b91906013c02180271566322462b81e90eca10045f08c6714f63214207872a94f71f3c6f18a7a98cf32245f0853506ce319c2078c850c2a17dc37d4c6798ae1cac5f04ab3809e315c6458c0303d21d94200875d01f6013461b804317c2009c55990ef190a17bc2f5805b18d2323c3d390c1188e30e60cd8c7e9567427439f8a7b988e307c08086b68e57319c0f445b98006300c64581410b7210c4559825f18ae01045f0802714f6422c3e5872b00823e2c5f04a7b882a102453d8c88956714c429d83d908c6000c6018c8b086205041b0836d04f230e4020804b17c22acc0fa8a88956730dc0ae8aa915661054204850f19123a1c6424c3987b2000c6018c8b0282009c178805103422f8462b84310b7207a43b2823d0f92422c2048a7ba08a3212178c03f035a30da001c141000630441788bef0ecf00fc0d68c40885f069c04342f1800605042178cab1822009c1788ccb082a1d9c53d865119ad29ee902829f195e31d23b3c003028210bc6558027182214c429d846305e2332c20a807f18564584391880318ba330c8c18cde85e332ac1788409208a32e2178ccab0ece318c53d872101f632f482d8cb9187206ac0d385e710560bc282dd05b000a088c1168c752182326a65ec0591873088c63a4a7b822e1adc0428c5100b6427465c4767822e08743b284010ece332c8228cb900b610240424767843a1d942008117082a458404286511856016466b9205053e31d2217cc11004e013c02191fb18c62fbc08b842f0d6e314453d8ccb1f160204207805919721d9c63a4a7b804e1adc628909d157232e235bc057010110be6088723209242140f291810b7e0b5c6658cd909c2478487740d98136041405c400386c20db413c814101b2000c35b825d0a7614c461c8cbd08c22fac217811f14f532f6001836106da09e40a080d90d6e097429d8531197a0f642188463034e280c1b08367038e071455b8aa11f8716241e14cbd86c20db413c814101b2000c61c86b717ce0134622c1ad17b130e635b8043007e31140d68c38988b010c01f804104ba06b421885310a76118c1b0836b0c2a2aa461d8407187e17a47e082fd0462311235bcbd50086010401f91fb0cae303c7e18bfb17fe30241b0853106d614e460a82fd09d21ada001c00323fe000c65e9045181532f600180d9028232f45fc8657181e17a48fc840921de30228fcc0270216195c607805b010a1c8c390904901f647e41118c010bce44aa8fccbff0b7647ec8428bfea3e7016c0d581a701fa0a7c60085e711b532f68fc805b004e481413f829f1802179c87b8206800703640a08027000632f402d91f30cae30a4902827f053e31cc2f3820711b61dac2049049195207a40278c60a3e7016c08b80270cae47cc654804f18c207a48c4d1890ec947ce08b84090f8d32f630a8657196d32be02c85dd11b5324e20b84e7196d319e3b284011f1529ee09d898e8007045c06c8141004e319c2dd91290eca100453d80031573016c04040038b7644a43b284010ec21ccc08b825d004e02040018055017210bc6494a7b98ce16ec8948765080203640a080270356069c8228ab902fa458402d8059184a29ec6374ab99f8617a455c84090a6217a429d90ef08c632cc2c484a6957314c41b086e70b7644a43b287c904ba009c1b68279197a14ec29890ef08c6329421883e50d022ae2649cc2709ce32d2633c0d904ba05041b0836d04f206a40d58c6720a2012c0fa822d1f863116298853b08c60d8429c86e709d2324c5448ab915661a1c0ae8c44992710c46498caf18720b7c30d8a9298cf09741b0836d04f214c47e186e718ce47cc2f4807f0a7614c490190ef08c5480e55c90ef0d061a040288a8902d62aca8f9c5e9086243bc62c50818356069c53dc29f01f91f1e21887c68d6f13241708a8c81b30db41b380d9055205041b082790356069c35b90810c9a14ec2988c1317e209740218463195a10c404a898e8d6f0db41b380d9054a0aa40a080270d6e29ec2dd86570c9a333460985ef0e7e32ec02d817d081243bc656508181fe03d253dc64d18c903660a0836106da09e435b864d01b1234e902813281e706ac0d380f281b347ec63285bb1826009c0f487610eca1ccc20087c901b2010c5f888cd8a7614d429885390356069c04e88c981fa413206ccc13004e14ec29881a708c632b42188a7b1406422c06c809717e1036629d85350a6214e408b8409082a02e465d8ccd01b21cfc82646b78282012c3268c13035a310a0a0c1a90356050435b81d920a2420401288c9119a097490548cd8a6214ec231836d06ce304466b88cd054a31d414180b711c923361118651199523261b0836d04f21adc0d581a903b200942cc81ff06ce069c46488928d6f05041b0836d04f206a41b381ab23e61adc8fd88cd11a60a940ed802524064824905c64d18254826218920aa40747ec608920318c5234e8fd81a9035647f490488d319ae318c1418c7503b6480c01248d3a3fa06ac0d380fd035206ac90381db004a0f44469520b87a219346565209a3fa06ac0d38c13050a03f45fc51fba41247ec60846b7a3e605041b0836d04f214ec0d483670a6206ac23183d1004a) (ReplayFast.packedGroup 6 0x31840be858d09124282003c0b905420bc48228cc1000e194c666400785e202e4150904517da330460781ab03520f4c0a081db004a009c001853b0a62001c22e8ca91c66318430385cf14f538ce2098e32800f000c30382a1208a303c0d581a907a605040ed802501720bc41b683610b9a41441398c6103aa096431a804d187e2fb48668c0f004e10a41f384e7026e30a44c9886700aa026c06c8157000d409e3298bf09fdb021485591129f87013461e4e7180b243dc8894141a08a0502719c21d20263fb20a0c0b905420bc40d481ab181e2fb46608c731c66016408b8029085a104c04287230e42200c07d908b0b1a20ac103913f185102e615082f1028202e46078ccd17da39c47e1902d18e60164889876b209240fc61b804d009632a410e8c609f8739c415080b917da0bc46078117028233341b681a906c20d9c0d5903b055230a41428fc320a209cc6308259026626127e1c2f1054202e45f68e71028240ec6078c29199a30fc6548fc3205a31ca7e1c3c90136015401481d722261dac38583fd027e313a738c2a101722fb41788c0f0282000c1b681a906ce06ac65b8e71054a076c7e18cb717da32a4204842e9ce30a8405c8bed0282333460782f11ce2076c8138ca9081201849028c28a04f0bc46078003035206ac7e1c3d10b9a41442258025009a453c61f8c6100b6045c014916d199d39c60a082a1017233342ef8bed00b60bc46078117005206a40d58c730506081c3b88401010a1024719cca920a208da05cc00306da0d842e180b904e618040f88c3699db17ac37d4c99980231dc63780611839234e152920481c700a40178c088173000c17880e3017204840a080030b860db41b388d3226e0a92568caa7038e27fa469cad111a60d841b38fc3095d2b4690282f1026619fe33f82b50562262a384d0270c6519fe4c282bb1339180e2e0817c82d7170c719863481c7170c22586350b3a43ba05cc14117e22f54178836d06ce02e45ef82a50bc248145eb809b020a017c0718475208a2fa205cc2f10282000c2e18bd5193218dc3198603035606a42d485a7004a19fc5f380b9035606a400185c30c6616a42d380250b4a088c0288bf71ce205ac34a40b9885200d4902822317ae2f7404d810504b217048949075017119fe5f38bf106da0d9c568867f17ae0aa41428cec8cff10a439f8be90bbe089c1118be517e616f401a83c906c20dac5ee82f703aa096416e912915261d743b287090f9219fc1f24ced97e60d841b58223044e2f745f282f704b20b7453a4ad197ce2fcc2de8bf106da0d841b3853106d614e45ef82a5050648145eb805f19da012c1168bd909d20be45688be499db2f7c5ee912919cf209c8894c9997ce32641168be517ee1b5c5f991430bd61ad45fa4ad189920b7c5684c9997e2450c5ee85d70bde17b45ef8be90506019c10e872b904e081a0a0c72b0281140e016802917fd0506001814118f60a841788c0f17da32a4014850318c208742e0876508021e9c0be916100b230a48408c728f4f102430a8cb68a07173c281842e85e7012c179414180060a84178836d06c209cc676872b181e09442e78503022e00a430a8cb700b632642eb8c370be217d40258cd118e630fc3d38085189e1c840a0908909d6339a64cc615196e045c014860723f2334402d80850e421c94844878b0c8e206413f8c4f0582066c1dc8c98a3f31ba466a50f984fe1e2c160472b8bd21caa676c2a100061f4c5f64ce999c62fd23e9c5e92285140e0d581a920a21854281907917d9140e281840920f232da281d07919510a86001836d03520d840d5842f0542140c3e9905104e631ea3e9c6150c72105420791f88c732fa42038be68a07000c1508607085e0bc41b681a906c20dac29c81ab119a0f442e6905104e61f4c5ea8bdd17d6096401991810816047c3b08be90e6617cc2738fdb17ae04dc28180d910ca10a42d783e90c721a2433c47d3835606a421788cd20a20a841788417081e30343e98089196a46042738765184e0276200809c919b233420a8417194d23365f5841117cd0a86150842f05e2339420b90f8854310bc1788003241233a420a840f119a2ffc6048c0b005a173422582a107d240ec5fd84e119da2fe460a805522d923361b68367005247fc81d82a90ca231948c0876508022332904c42f05e233940d581a920a20bc420a8651195940ee1b683670356069c07e903b1bc5480e3918080a40303f409951ff8ca232ea8fcc615194931ee2e68c7aa30740b411b514f89c20fa289fc27f240943e63288cc4a19b049408b8c0c99db042c08b8bf899d32fc432882f099cb19445f840618136041423a806098f7112c8a34c31986217d42f88c7a986333942fc8c76985f30c43748c2e99cf016c1fc4ca18dd23282671c6e917ed31f663e8ce319d21ba46754c7d8b9631f467290f919d931f62e5866d227e339c63e90b18c0e42c282dcc8318fe321a7c5c59d0c69337e0fc8272997b101c2174caf835206ac2d590cc98ff1734633c44b07d90bc61788c890bfe10ba178c2f1186e1caa62bc45d0c6930de0d481ab229d2ace1b683670356069c2f485ef054a03f22dcc1f100a10bc62dc8c8318060db41b3872b0bd217bc2f68c8d18d20a946428ab305e22f82559c0670356069c2049135240129ee0f886348e57450c00145b98006)))) (q (q (q (ReplayFast.packedGroup 6 0x79646291fc81070794041419d8a7614d42988539181609647f8408384fa0db41508083000e0bc4001836705461cc40ce920721b216340198259118246043b087650e661f244698c5d1185234e2e6804307da10a406c8c250086178a460cc29050231ca2c6cc550502306a0cec2f10e620d9c1b682a304fa0d841508273033a168c4608259207e316a0cec08305e21cc408f836706da0a8c13e80070a7606a429881ab0fa211740ce858d0049231604a89848fa306a40d583d100860092398c36706da0a8c13e8083000e0bc46058c0117f2044c140858d0bc730dc81f458d8a7614c4021845d012a26844d18485133d09f6041800705e20db40d48367035616342f182a304fa30045fc811308d20a0447389a3012a009213ec36706da178c151853b0b1a0d8415082730106001c1788531118a234c22e8731085a09f412c8aa884fb047c62a827d1836179c234809b05021f42469c36706da0a8c46281a90356010c61b80250b5223843239206918b06a40d584050e62010c61b80250b52191c90388c111ce0964744473198b2308c636825908d20a0453e45e38b1a0d841b682a104e6020c00382f10006178c39888c5085e102c464c405195123160d481ab00860094217836106d6102c8dd8c6109c2138c12c8ccf187e0bf417088c48e63000c2e18ab30c01180e1b6836711a5178e1f981a906c20dac0d58c0117fe178c8438043004a196c607872921f61f4c5fd8c1505fa0f7c17088f48bc706a40d585e31812173402180250b5218d22f1c4050fae304c8a985d78cb6303a2c6c36106da0a8413980030a7614c41e885990b4e315a26fc25918b10a86041800705e2000c29d836d03520d9c29881ab03b24144020845d186e00940ce81e505460a8426f86a5240d137e47288e9085a11a461142a198022fe4234828111d107968938006833b0f4c003836106ce069c6058ca5085a22a40d681c51876245c0ce83be82830764020802481073034178811b0106026400340b984e618d2041d00b18e2303400382f106da06a41b0836703560a8c613828110da21ac012804104e6022412c8984800f0bc41b683670356069c05c800702822fac65a90cd03ca331404182a518e203f41418137184e11d44d14083817205045f58007196a016c2eb82f1219a30341508083035206ac0ed84df011209641138c970bc6163401283d1194e1024301458d80b616340268409194d178e64b8c3d2312459a2c6c259010a05f439185c12092329c8b38fc289bf0bc405c82a1000e088c04141418282137c2eb84890b190f7e1ef8c0a8baf06a40d5850320a2038a2c6c4df000e1634605840d05e202e486681410852000c15080830b860d8429890a10bae177c2f385e31826300460b860723e6076c3748631026e21fc1e3458d85e20a8405c800701060504216858d0852000c2e182f106da06a41b081ab0ca612646568cb30c0e454c31882730dfa07644ab90388b1b137c01482f1017243340a084290542001c041800306da06a41b081ab20a209cc8a98653092e319465d805b214216340be41418282137a392c3470465137e178902703cb0bc400182a10172001c3e980828283000c17882a10172001c04185c30282103432990791975050617880b90542001c041814103c90f7e2338c1283cb000c2e182f10ca641e4609414185e20a8405c80070106000c29d836d06c214c401483df03c238cc139814108ba32948a99159195905060a083df06c20db40f0827315520f441b0836d03c209cc17880b9219a06a40d581e5004a04ec43241e586c20db40f0827305e200a405c90cd000e01341f3898d155604dc26f8c3b02ba00043af81e489bf00a40d581a700b645640be80850b1a1c8c82481e501fa236c0ae8c351886083426f43df85e202e415080070106000c29d85350a6214e41ef8ff10b86456459a43df828200a417880b9219a000c1508007010614ec0d485310356414422e83df044608b46378c9500b2021439187210e4a1cc407d878b01b2444c46443df817200a417890cd00b6427c02d853b017214c40d581a920a211740a0802905e2433415080070106000c1ef808522b21c8c39287310f160364464c22303b206a40d588c90c0e17a48a9864703e207bc13f802511e60ccc16043df80520f7a464c53b06da14d41b385310a7206ac0d382a511910f7e02d8223045a31ac72a85e711b630820a0c1410e4203ec39182f104b202e486680030542001c04185c307be24b48ac8a7b166b41e46324a7ba2b2200c12880290a7606a429a85310a7206ac828845d22a632b4845858d214211a482688db044631da496c25904a214ec0d485310356316c828845d22a632ec889822318dd0f7e17880b90542001c1ef808282830bc412c80b90542001c041814107bf016c02c8c6f0446316a0a0c2f1005202e48668084810714ec0d485310356303c5f68cc1196e00a4866840d0796016c0a0808304b231840ec905108ba32a44968931015a00940258c3f216e200c385815707bd020e6078bed198232dc866814100b61034014853b035214c40d58a7b18c20764828845d19522aa44988025009607e461f8b3502ba020c85283de94f7050402d840d005206ac0d39159010a05f466687230b1a1cc406c8c2911b603f414f8c728283016c2068029035206ac2168ca920a2) (ReplayFast.packedGroup 6 0x250413d80b711a108164a28767004907a608380d3090614ec29880ab08c20db41b0807f040a001c13c813700f607a465c4205840a14162068417082632e466590911955081604d810700aa31d41028c510052458439080e10502322a102cc7500aa081c8b087212112395465c850501f6082418082048a0b17942018cda840f103420b8cb9213a332a102c721211206a40d38e55197201e4282819481c3075c39b80fb040e0814070858f02e21c1a3e3c51107f507a623481e88edb03fc07c4735881a324a398c1c7147d175e0e28a5688cf01cc07e4041834e01040d38730860f321c662911318e10bc62a983850da50bbe644840f19090a86041806f1846101c612422b9852102c6124225817211ac2348cba84431de43dd41e9932202dc4f040b98a7614d42988539184e41342338c248083073c0e289808067001c0198bd700e62f7c0388bdb008207a41168be5060e2f545f080b917de09741b0836d04f20dac1b3831f006a26240758a77056a0efc54a41e9800e00cc5eb807301722fbc5ea822100ea2fa45ef807117b62f740f4875d01f638241878ce884432f843268bf081730104003803317ae01d40398bdf00e22f841b6836704422fc41528283017217ac8a142218fa601020f2c6e9078d03ce07586468083001c0198bd700e62f7c5f0803517aa01041418bf104fe2fb40388bdb00ea0024079865717dd03ce5f480f30c0e208c32385f117e901065eb807317c22fb403a80710476010407580b90ca2338c5f840f397d2102c31c8c7f17d502e65ed8bdf17d214d41b3836b0a722fd4194850b09de0c3c571404197ae01cc5ef805300ea2fa42f382070cae2fbc3b5904923022f742e78009008209440ff82ef188901065eb807317be014c03a8be90bce081c3b6878b034e0b0432d8beb17ee07140e78589130100ce003803317d201e45ed8be100f62f7c140836701a60db415180b8807f17cc352403381a600d4020803317d604dc0f2846904462fb420589d8806701045f080f3050a2fc42fa827f07962f5404d8035000e00241b6836106d600cc10f822317da00fc2ea8c7f07de447c13c84e305f207fa01fc3f317ce18e401f40338bea001c03b8bdb17aa2f84029853b06da0d84298836b04e62f7412c803317b206845f2823d0e522f9c7e087d317e60bdc5f7846305ba10c45444033806609640ea813f0e0e1d748c0916717da089c5f241e597aa2f845ee825906c20db413980d3006a2fac09b8469132103ce0038041041e001c020807717b602e60698035034e04cc0db897080830fcc069800700fa2f540d6819717b100fe35287c717dd00d60038035180604540818be100d2307a01ac1210236043c5ea806917f1001e0018007006a0bc41b6836106ce069c05c803f04e607cc0f8862703b208841158c37195e16bc02083bf01e501060018007006a020c1b0836d007e09cc0f88c3703e6076465780b90c4e16bc1e9822b045e0bc41b383bf05420afc48a403f8172000c003803501060bc40d48367035600fc0ec85cf0082088411781ff004a0f4c0f28faf044a0a8608d83de844b245415c88ca83cb30dc1b68367034e3ebc079c0d9025e129415186a5240e23b40e3889481b3069c43181c510e900fe05c800705e203cc08d80d903ca0964112803f035a30ca112c1a7010e0bc412c8003186e40fc0ce8407228631820f2c099035206ac43288690bad0366178811b0852000c00380350106316415087d500660db41b38c2301b21cd43b29181195208a41518c6d05020792079c035000e0bc40d3808710d603cc5fc88c3021e0892461c007006a069c043886b01e62fe4001808305e20d841b38095186e1a9481f8c1307be302c142823108ea301c1df83b915d921ae0018007006a020c1b6836711860aa4152903b10d5230e0018007006a020c1b683670faa1854151886b84520f7a112c007006a0bc41b0836701e62fe4435828118020894436c3bf0cfd21ae0d481ab10da21ac2eb4733838a25ba398cf5313a50f7e6048c0f080e302a05cc007017200d404a84aa817306a40d580b904fb16642cd80248173000c003836d03520d840d5827d004a169c1ef822f01710f7e0d581a904fa00942d380030c6a06ac0d4827d004a0f4c61b8003000e00d404182f106da0d841b3827304420f7c3998ca518da1cc41528cad01e60a0c4618c2287bf0db41b383df07a632dc639836d06ce0a9466680f3050630a4461c47511d11cce1e9836d06ce1ccc15280f3240e238c20391fe8e6730dc398c36d06ce0f7e3ea82a30d4909f6001836d06c207642d480b8810717340218c66806b001c04181db0fa200d4606800304fa181c29d853108ba0db40d483610356088413983df004a166431a43df807e06b461e4035800e020c0ed87d105e206a40d583df0452088401a83d30baf025c01240358cb632a46308cb7085a00d412c85c1210a1014809908a8b1b102c2088ca487bf001c04182f10452175a13ec2f104fa0f7c60784df8ca2304a1efc2f1000e020c13e82210e62137c29d82f1000e020c29881db0fa2117413e836106da08841398731205a047c001858d012a0f7c4c84731998a194466043df87be1cc42168aa9080a104465b4731994a119c656458d835206ac01285990b4e18d226fc2590ca63192150c4df181109f60418229000d)) (q (ReplayFast.packedGroup 6 0xfc17780850e4242240be821d085a0a1c85e84de843b1a94001417d800e01fc11b821700ee00d40298503000600fc17780850e4242243919049002e32246308c0f1852313c10e817d00c2206465485bf199a33444128cce85df42cc003800905de176420786678baa103466045d9996e105c20a8cb5194a31ec8ff45d5881e102463f8ca8885b306c6d68c64850f0bbc6428c1f191232342ec807b88ea428201fc00700fe01ec01f823681c3322420a8c82807f0d9c003807506da01ec151807900a600d400180e1007e09f41438c8d190631a460f8c891806105489a4287850e10b46168651185110b6000872101f60a2c41a916b19990a2e639865118ed0a1e001827d01c60a1c145841518da312441a877105fb100435b428b850e038c6078c4f18e6230417e42879852105461140e1800e01ec03a807900a600d4143828b01c230a420b8c2681c310b420b8c4d181a31c4014809b05020382216cc0f189e31cc460802905fb026c070c0e10e421ada145c07500f201ec029828b181e313c6148c7311821c1a145c05300f601e403a865b184e31346068c71000200a404d82810ccd0a1e003807500f601e46348c1f1912300c6238c870052105c8a69161191a1c8407d90f5191e1ba4648427d88961a7a0a2c145198107a60e281c7124d06c60d381b0837f22740e788b88363070c0e5889c8083073402041af88a243220a2c8c9196d05060d481ab04f9040e2f88646800705046618003001207a4655842f020630ac03a806900e232e45f78c51081e332c88085c70e52447c60883ef188233640a28029098604fc631815f8b7e0b840af41038e5631d421781e91956000c004814119860db41b0836706d6034c0818c5100d601e45f78cb9081e332c8808729223e310466c814518c609ec17e82e119160a8c14091fb14e90516394910106da0d841b5822d04f20be462f410383d232ac00180090282330c081814517de00b40148c63182217540df41458122000a081c1e91956050466181030e5631d40eb81e91956000c029814119862f441b08531034e1cdc2168c11013606dc43081af035a06c462091730dce260c0488bef0ece1c8c390870b01c2051414582870f62216c36947678006014c04047378e5607a4655800300120504661808f0e6e44040df85d5046d1cde001808f01a604ca081c0ff085a040c608472b885e07a4655800300a60504661807300f601b46158cb917de103c66591010e52447c6088c4119b200a4080822322da318a383c02922c2026c333c0e10e4107a60d3808703d22fbc204802f1972000c03a8c2b1916042c001807918a20064004858f18ea43c400285058bca21720f4c003001201a4036806f00d630ac63a8cb90bce101c665822f18a205046618c7506da0d840d581e9182204c413a80c683d306dc04d810310a6322a001c1e9000511ae2e8914e83d307a4665814119860db40d483610356069c235813117de021c20a8cab20a20124226866688d707a466581411986069c2168cab08d600f45f78415010d11ae0f48ccb0282330c2358cb90c2a335c2ec83d3085a32ac2da81a9035630dc063858f004a378c1288c7503b230ac631805f051a00ec28245b7904e4212235c1e91996069c2358086885b0124216446b8282330c207840717de32ac01e842d889a4322102c36d06c206ac06480cd008e09d20f4c1411986069c82281e919722fbc1028002840f01140634205a20232ac204808683d30db41b081ab045e001c13a8131007a031a0a0c1a7010e081c61581e9197211a4102842d0282318c1b0836b034e102c66590fb0e52336417e8c4105c2289c47a81b70fa201ac62841e9885a07a46088049040a01bc2f1420583d23044216804907a2081c615814118c62f445f7802d021a0154235858f18ea081404285b72122332a2c7c1a90356076c03d8024885b05046318cab0b8200ec24185310a76116c1038c2b03d230440d5842d01fe1c1c5f7841300aa02142c7872304a2200c82480cf22c607ac022815d18811c1e1b68361035600f4333c275019d10b624185310a76116c65582071856050463181e9182210b48648251007a2fbc086841300aa163e2e0803b214e4212282c72b2109081e645814118c607a4608848306da06a41b081ab04ea081c21680ff02562fbc016850500ea163c01281db18ea139c7388cd68b1f05040f48c1109060db41b08275085a04ac5f781a7009232ac20980868a0b05040f48c1109060db41b08275085a04ac235cbef034e32e42068086885b14ec29881ab019a031c024845a840f14c40d5801123de033a0a0c42f028231d4216805308d62fbc20684170826081c65c8ccb1956314403a872918563104086802b045a1adc73e8c9a88d710b40378cb9081608bc665442d83d2304402381d9035206ac828846b004905060d481ab085e10b45f7806d02824144235c3d31956101465c442d885e06a40d5840d082632e4655807b20a107a621781e9040b14145f741e983d230ac0558069000505060d481ab028107a60f48bef040a11ac2348cd70cce32e2102c1e917de120c29d853101561184102806f197210b4655806f1972069c04390610816332a216c42d080a2e92102c1e917de120c29d8531015611840d481ab0b1e32ac21689410409163e055836d03520d840d587d120a2) (ReplayFast.packedGroup 6 0xc2e1800106da0d9c152802b00520024029802700d2481c03b807d011e00d41b68361130a08bc139407d806a0d841b38251011e08c443640778002000c2e1802b005200240298027035601dc128808f018d01de0018029001200042e1802b00a6009c02e83f700d2023c03e80030356031c138807680fb14ec29a85310a7231dc6568cc519761d8c8264077a40e0db41b382a5017201dc03e803f0eba03ec88983070226307203ecca70226308a03bc0890226306a02ec131035d009e0008003035600cc5f88bdf07ee444c5f380270ed6114482480cf04a209c45ee803f8076170484240298002000c2e1802b000e0fdc014803d00fa009a014c0030b8600a2015cbe10122001c01e8029986e1802013cbe917d62fc45f38bdf080a1f5a000c0030002450400180010fa6000c013842f00ba00ac03b8085050600a2015cc6f081210346368c7f18e100a60018027085e0174042836d06ce0a9403b800100fe00fc07083f70e52001c01a8053017204dc038817d0ee21004071802900562fea0bed113060e103463740e381c6103435b8c4a81c71adc62640b9834e03e44d18225017211d465a403f8006009c217805d010a01dc63f803f02ea038c2048e7118dd05d607f81af0069038e7388c6c810b32ec204840d195a31fc662403f805a00bc0d58c7f01c63164228803e80ef01dc001407ba116404c8424077804e0174642842f0812103482d405d8002018400140278002000c00480070092009c641842f0812018464240278002009c2f791430005009e042805d0012001c0078011000600042e180770012001c0248c6d18de10240138c770c06177c60e810b00f5021602e8009000e003c00880030002170c0ba807d010a01de30385e90b5e01dc303800f00220d84298819c810b080401380090c0602146128c270fae30b2042c0590402042c042872101f6422488983071caa32ea03ec009000e170c03e41758012001c02485c301c201f622891430b3a18d405f807c81c30384204841319690386652840d194d01f622884aa80ef18c4062863280c317b48a1405d80124114000c07f0006000421783f701c201842078417082a233402e8ca500ee0024023918280ef0f4c00181ab0b1e06bc0678c6d025a094413885dd18463164415802d104e205a030c42f0002000c1fb80e100fe06ac6548409082632dc66083d308a201dc2c7806080ef102465b802f06da0d9c004804500ee1e9c61f8ccd207630a41548055010239c43908c730e8217ec81187730f9e13ac1808181189d01de07f810b201630a2030c0cf04e208da02ec45108ae329a01fc271019d0006003806100e6000401f828b18d100fe003806100e60004001803f00ee01f402e802909be300a02ec5dd000e014c01a80850e4203ec7ee805d0506321431f90a080bb001c02985dd006a021439080fb04124224391836d06ce01cc152807101a6002403f8003034e32ec6298bd3079642841fc856909da05d407c813b090631fc02e8cac80fb001c02980351912303c6398ccd00523fb203bc00700120bbc03b8667196d01de2078076800300fc00380090006000421782ef0baa01dc65b40018006181c003806100e201cc01f817d03ca000465b8c73189e208c0818cd0800300fc030817d006a000401f806102fa07940018607000e01c4039810300fa31bc62590f5197d01f6003806100e201cc029803500fa00a404287212112087432d8c71189a208c663421d988e206464741e5800e01cc029827f03ca32dc637821d1fb907960038053006a07946078c730052179c89641e5800e014c01a81e5043a3f7432d8c68843b00d4000c771080200020f2cc0d18e200a446a8fdc82fb1cd4660840f196901f66078bfd1802305c207882280c300fc0be806100fa32da0cec1e50a6a0d9c1b585390cf21b5c37b407d984a3214605800300ee458439080fb1fbe31bc003821f23fd01de20b8cb5082a09f46524061800605f42e7803f000e014c004803500c2103c2ed807d033a00a404290a10e461c844019089050e307c03b8651185901de03b8c19183e18f432d821c850f001c03b800308d211d410e8c53043f181c2fa907c843b014c40c821d043e331466386e91991087e004800318fe32b465886e91965087610080190b6a422c8b1842909860a1c10f821c850f000c35c8c7c843b32746508c9e833b176c2078003179e2fe400087230e42200c84490b907f211bc2398469181a31fc0719169181101f620780070012000c03e80e30052300c5fc8c011d1e31fc606407d80fe001c03e840f00a600d429d85350a6214e4042872101f6067460f8c1d2226413461780850e4203ec860819b18410676207800700a600d40428721211203ec391880306ce0db4151807f00fa00240018dad033a323463486070206323c8608c38833b176c20790a108d2000c29a83671fbe326463886070c8e040c61886f70d6631e436b8c7f0c6231b421485b5211501860038053001200d40018c89181e30a40148667010a1c8407d8061189e01dc63985e7105501860018c891852303c00380090cce0184666803500a600a40428721211220648fc8cd082fb00fc0038053006a000c1b683670a060bbc0428723209206740be8217841e0a8a0ceccb7190a067440b8c5a82fb001c03f8237042e00d402985030006))) (q (q (ReplayFast.packedGroup 6 0xda40ba4709859e05d214dc36f020f0a6c08345cb9d92172c762415981a244cc7d5810282ab05540ac87108b97172c384458d8b1a215a5fdc2cf06dd2fe60f082e497ef172413b4bf58aa605748d84bf38a1e2e6a5f8c18505a92fbe80782e697db154c8bc4beb868a09ba2dac6430b692fa61ba826697cf0be402582f697cb004c00480ca97c3007c00880c6912b07d444a4bdf871e1a442ae86e697bb156c231853709d12f6e28b84f497b317242e282fa97af0afc15e8aa6909316942ce86b081672e540598b8c8f431e8442442998dd20a625eac1dd03b60a925e9c5750df50a6614c832097a30a5c86e49158b3a18ca086c00901ed041e051917a8203041c48a8101021a36c23ebc16f0fad2f3e25f853c888708042214b35a03213d257bc84f1a3d2ace17a85d305f1137e3f187fb086a148c26541938756064a15cc2c909bd0ace15c8af305660abc55348c982ca2322554c5690f2a1fcc23e852309e929f635885d494f7156c22d48f591ea098253ac201046529362bc8fe493b317a467649a3848a09d247ac1e111e901b6034806d054526860c791d485db0da41768274919b44cc06885790be223324c8c38d0d1e18ac370498d880e35e24a0c2c9063d24b628c80711f75177e2ef8272922b340c6d381191bd9041e6818cf1020e352a47ac15305e923ce260853c810707ec04148e9874a3eba0c9c1932365234e1d888d291cf0ebc7ec47638af20ecc3b148e586f21b42470c6af0df5236e1b785790fa123560b482fa91a71914321866a91a317fc361489f8d3a227a466cfe5078d23260fa82fa918b0ec432282a50bf21752461c67b103123061b2827a9147034c147489582ca0bd2436c63d0d3a1752435c19b0a3121862ff866490bb0f6c21b4853883e0fd4029483b84920dba14ec189053920d630e824104c520ae1d980d320e1209631f8b94904706a41658fd8862f0a3c1a983168e4303c4390481983f2059417d43b78e0a44ca059ca4b076e02ca40bc7a110b51f5e06990208fab3eec04f85dc8f7b1fa43de47d38af23f123e8cfbb01461772310c69305f1163605887e70b1902ce2a7862101651e9e1cb839914351dce30382748ecf10942ee4763907601cc83847418b26456a39bc1ef05f51cd61988a388ccf0da41af836d0ccd1cae1b4835f05ed1c8607780248e0f05840124679859a19e235cc8330f751a5e30e8ab68cd70e347ec8ff5059a16ba2c7c6ad0b1d199e7fa90e306dd18e61cc839514710ae615982b91501180e1cb839515c917ee166836e8bc7165c2c986b08bbf091c07b45dd8a323eec03880f6849f028c12745db83f209da2ecc63d0bab15e41d986fa8b6b19142d7458f8d5216ba059c0b30b1b122c25d453584921842281c6430c21137e1d5836e88e705bc7fb446f8a6e116a234c61b222d114e0fb823c888718f4148442f8f661dea216c1ef04790fe61ce8e5087bf0e14793434b806e45b20f2c1af03c90c1e1bd88a2828b158c7f040338b7e00ca015c02b02890bae1d682ea8557024415542ef81d60d2a150c48723d900d601a863885170e34883428780be44aa13ec6c70cd501062bd804083a7019c0e941478b86051a137c38b239d08ae2839058844b0f4c878421f874a3a3210ec3791fad07060d381c080d7173c035404f809e317a0f2c57901a244cc7e285f10d6106be1d28576833b0ec432282112005060634f83f704e505f61c781690d220be20bac20d21b904de2b8869681c7021c1d9809a81c30ad484640d9875209ba05cc18b07560c7a04dcfbb010d023e1b4835d03de09d2042c2a50552027c82f4083871a367417b407d86f2347a03dc3b3010d01de317906480d7011c13881fe80c3110c229853c80bb172c85840538ad212d48e384f2806b103c20a8ca480670b840f5403180e203f2014c1c51719009e0d880d880030004013806f00ee178a000c0010006009c014806117d900a6018842f000200cc00183f717ce2f8401383d303562334228812d17ae00a42c780cf17be09441388fdf17ba1dac01d9049102d00a60008be10052009a018c42f000200cc00183f717c2009c0308bed119a06bc014c0090c2a3392013c0010006069c03d802700660fdc31c8086804f01ec00181a7004e00a400383f7010e00ae2c68cb5080e329a014c02700f60174014865b196900a603d802700d2069c0148c270816021a014c07b004e01741b3806d06da01a4151806b00a601dc00181ab034e00c403e808f006a044c1fb80c7019200ac6538251085202242da802880630f2c00184070816329c6388c4d0b9a425c1fb81d71fbe138c606876b006230f203ec08f1fa6267a02ec36700da0db403482a3034e32146438c1f081611a457b8a4d011e03544ec402780ee01ec0138003010601740ba8007013601f46428cbd190501f6035806d010a31bc6058c4b0bba01f204dc069034e0a84043408580d601b42ed81a7010e101c1ef8c6d00fa312203dc0270002000c6448bed196e01dc03d805d02ea001c607806d00d201ac6398c29189e179c03ec09b036e214a03dc027196e00045f68c8900060db41b38cc100fa01b4034807b04560a8c460811308d2023c4d1407d834e001c1fb8145010d01ee036806918e63a3c6144077801200f4003402b835609c40634029807601ea013c0030b8644dc00185c320f2) (ReplayFast.packedGroup 6 0x243435886a31f5e25b42cc85ab11fe1a54341832f1e590fc61f8896d12af0e2c2cc85a117d623fc0ae895f0a1e24ec30086ff0b5616842ff896507a6090c48686b112ae1a8c1fa8f6a8c43180463943f182a61b2c1f8894b12be057447f8345070e1b2c2d5862106c60efa4a5c5990b560f441eb855b09d2440c34a43f18d9616642d085a707a60f444a586311982180449d85ff1ece125c7be8f47035a10241f84cdb86f23faa66cc81d0afd24c649885a70b320f541eb893f0c62186c001853c99af15646544cd1803200448648006999f333c08a81211b65333e6a7811b19f5233e30d861d119d33361628bf49997072c0e288629993096c01f4cc7875e15da662c5e122350a661d68298998715d429e41ed807607b2660c94b0c3625b253ec5a10b56063453e4cbf8aae47ba2f3c2590bcd32f62d085990c01263620a898c9977154c8d582f0997320cc32e4cb783de09da65ac681191132ce7a085891eb132c62c385831fc932be1c28468928b124c24c8944995315c47f24a7b8a6e29ea643c4c907c931d62c98f8a98e731d46394ba58d22321a369c3830c3a151436945bb8932124c5d241e98b7632a20dfc1e9037d32b62b884ae8e071564381420b911e186c43d41d783ae19a4187859107c2082a590cb21169e0cbc5944cab8a224022413c975184626040e289d28bcf179c1438827007d1c0e1c587029953096c8424ca78026109a652c61f0c3a279a650c55b205e13a262bc3a918ad327e28c8086993b15cc1d2851883db17040f64c9ba26213ea646c03b1919326616e8f40992f14a43234c958ab6118a0f6c1ed07c9275e24e84a313ad324e0448f9305ba3c92647c03b22ba323680983e499170e2c37047038e061b8a644c5530afe40743e64c8785920cec83448e590822392642c3890e71320e1d7857920ee14640c2872098fb20cc4104c7b8bda0fea308c6230c211a36314868d0dcd1a1e7cc868721d931d663a8415081e3b3a623c39d188d1c261a0870891930d1c4644503849a140a019c037006531e61b680010c260d8413c4bd5805a0222042cbd5010922761c691248107171404141138af6044a0fcc1f918b504960098009019d044e0f481cf11390416080810b020a044c67b411f824a047c6774c77802600240634c759da6102476e4c739a9a351c2038d4898e30e3c3734c6f86c60d6c17b4be78cf62f9a634c1d918d131b61c390be98d7387c0d68dc48573069c15c4c6983ba09d2633c25b04b2371a386c69f07d21c342e882fa85db0e341764c3d871e47ac373411d987a420c08e812719e131962af845a98c70b2c16688f298c307d40284c5f81820092393c2c9075a0c7a26ec4dd0e4d2f8e0e781cd13911c1e2ea83b308061462022c34717c608cc0ec80450e0d1cc60e787308b9b17341f44c5d875a1aa41904c5b82ca014262cc9cf0d02275262bc58f0df5315605b897898a70b2485d4c51839a26ea047c08f068e0a2a038c07100e625024bac1cd039e25d2627c06f027131362cf85930d251c960f7872497c70d1c11d909d03490c4e1ca831295672f8c3b7462195661882210c56308410b661c182d8989716ac2d086b098930054004816c988f15ac0bd81b890c3125c4304c45813204e25edcbdb0f81310e19f83c49883157483786e2987f0b145f6c68317d930c6162872c979719143584b47968e2f2c5a64b478d062d1a1a1c33d06860b5218dc5cf03fd052e18d814a900f30c461d8c3918460ecc2bc8519030a3f140689077027a15dc89985f1100e3eac3588c350b2e07c44358234987b420c67b811b1a9530ee0e589229873072c4934c31a19e201a086c00b021930a67f2909497af1a0c7e848079862308c83b80d10af23f1409e83b30aee44cc2f88107034e2f5c61486b10b2e19d41b7838f17fe21ac4034c358e42040a403c235100e025c0238fcc846b180411a4c3385ba0b6c7084c319c2a30a2616c57523bd052e0a58c2a9853139461181a7226603442bc83b320ee3f1428c8185020e30b46188c331852072c5d14c3383962a9a618cc23076615e428c81851f8a034483b813d185e072c49389230e4130be1a381f5012e08ca614c61d0706308c068907701a618f45eb81cb015e2d646148af2985b0e4c86b4c2b8cea0b52614c241073646f2613c2c506fa09041cd82931c021e043c1851b0e8e1ddc3cd81b304c20b6c18a4c25864605bc0dc457d86fa15342be4709830e1c22611c1cb0386291a610cfd52119307e0e18a1a968f1a045a346cf8c3a1b3a60ec37305cd0b8e0f082e28b7f16fc84247678a661d9a396c24106f61cb2367c6830d9d306e7d984688d2f1a5c5e1861f158d1a5e30d869680ef0e4403b4c1987220dba05cc20d068202e2230c55b095e118260bc6a30d7d3056312862b0b1d23361d981a71fea2334372401b8036005407b48cd8c4a2332609c55b0a7a11142744bcb8d0a2f2a320c39b0c8112fe33b84bf05a92ffe6098bff1661304e199832f16b10c86168832098230b1417241199822355c6dc81191ddd3046608811f024a33f2608cdc9022e363a607c14b0a3130361bf8468981707640ed823497df05745f74c0983e2031413b4c07807a0322601c3a51ff11ea68e887a891c30eb44704c0182ba1a141734bf98cf62fe25ffc33116490a6610680d9054e0da414c4bfd81b2)) (q (ReplayFast.packedGroup 6 0x7c011808680230044088401f8a22007c1ea43d78ffa1f921eac57107a90f4e12282a887a315c4379402387a60f442c4858700450f5637c86f3075a312a1a1c3ad0df100468ba8010866f0e140d941bf8af20632013c3a1004d06c61c491d2831b1bfc83340f5890641b2013c33722a1006600f85d50af2249a008c011004e03d42574011869202642cc8011003245dc0ff8cbd047900662d085990c020d2404c85a10b320064008823d047607fc8bf902a804f06fc013890d010d009e0df88cb03620d0c07a818d003e14ac22c855f126a33bc49f8493010e18747c383a5004e18fc47141bf87aa32f40df8a7c87ab06c404c8cee86870f541e8845d07ae117a0dfc0f5093a06320d8c0f5031a251465e85a70b3218d40df801f1f0e06c47be41bf997a06fc309801f0cae434a0dfc01f1efe193477241b18ca23b9a089c25f04b23b9a07ac01f087900d620584171ad100ae061845c804f03b47dd4023805632a200fc01f004615c401381a71101009e2418035196220040138cbf0ae216ac04380f5074e1bdc0d883890d2a128424b8c3910f503d624b88a9038a245a01ac5a10b320f4c1e886010056021a013c5a70b32184c3188557000232a2011c01f0046009c01a890d0db603d201ac18d1c2a044a013c18d09060f541e88c651289008e0c680230e0a1bbc00f8483004e06fc67780350417127404341bf928a0632013c18d128a120c1c4818d1946030c1df81a30275008e27280f5037d007e011820b004e108422d81bf0b4216641e983d10ae2142c3008087003e155c2c286951eba3cf42038f7c803f004400f83430b16031c25280ce8a17156466b83610dc9116e07a8421804e082c01186ed0842161c088c18d037e23b40884421921a3f9400184210d2a1bf40df4421921a0f541e8845b0b1206fa013c0230b4e166431983d7121a18d410581bf19ae2004252802687af169c2cc8ced0c69082e10584e48687169c2cc863307aa0f447f284630d2a000a16ccdc7035a3882105c02304161c0437686e90b4216641e983d70c021454285819b0332169c2d085990022191c63681ff0479082e1d380230b4e166410583430dd21c0437f863305b200d42108fe506c2000c34a83bf0342252a210c55b031a10840e388be884306340e3850f112622a421088b285b3008c2d385990c66063431e8be10e961a5400282d9039a21a216cc54712ca1b4c1c1885710b23edc41987ff057a19742bf887b0d66147c05b82d88d2b233c46e861f129d0d0e1a186950a2606323a5c3d507a2325234ac5ab03ca218a1a1c5990b4200d41a185550ab6180404384a719f90d0e10585a70b423f9432383610e95082e2d385a10b3216ac1e883d70a561bb43238e1522ee0f1434a81a109d103d62bc8956804703d42d385a119ca008a01ac5a70b423392011c035041606342d385a10c8e0ec40898245004616ac1c4836f06860efa105c5a70b42191c1b081a7031a474c089403581ea169c2d083d300320f442b8864707620914294820b0b1216142528ca906c2001c0008131025a184c15186e504ea24c4111803519a9082e2d0859907a60f443008087005632c467e41b18a22090c88e4111839a073c43a40f58b4e16843238011003e06c4064887f0416223c66581b10b4e1684323801f0022032443f820b076200642b88ca90b0a047408880f503321462665c1b119a1223e0e6818c90ff09141d885a70b32008c2d5838919a209e41b78631068633c2105c1b10b4e166443a887f041618c400181cf199606342b988819962255a43fc87510fe15640e7818c90ff21d44868cca836306c443f888110ea073c665818d0aae2432440c3891a7a06342b28d03111e32d44318ce91101340e37f8076836307340c6855719520d8469e81b099fb0f4c1e88f451eca101c7c24cf187164732677c5a70b320f541e88be108ba117c676c55f0c65218e0e3886299d3156c4864ce58c8e338e076907699830de42344ca38926128c43f4c3987a60f447aa8f75081202646cf4863839a218a4ebc49913ad29f61e983d114fa293c2038bed881e35aa53ec3d307a23cbc4c68f5a949b2aa440d857e92db0fd423b4965839a223a4abd133124f3f144ab490d834e293247fc63d08f923662bf8dd110390c661d685790a3244cc18c83c49113211c361430b8912107c185418d911206344934889876a236461c888911db169c2d08579076641dc7e2851901da191c53e48d9876a06fa45cc54d0d0a3f8a14dc2d5053520a605584bb891212ea0c6c349031a09bc4b6418da20616642d586cb0d2a23fc341882911da169c0c683a5077e0e2446c86330562187477c418d9172070c444910311fe0df40c685530f82216438d81b3015620a400c801f01324802414d10311fe0df40c685a70b3200442d584e50dfe1a544b686831fde154c42c871b0366243441488d903fe18cc30e8ef904b23a4a486c4e50dfe25b488188ff031a0cac19f8bed058a24321efc24105620f7a1f8c6470ba906360c683f1037e257e0cd912292af16842d586b112770ecc2bb418d87e2054c4ab81bf124e0634198890d0316328a0c6c15312ae328c1f881bf0b420f4c2d583d10332062c0c6890d0d6225943518f171aca3c2c204893a92af222461c83f187e222242d585a112ae0e9c0e188b9035e15e44b28fc510d6) (q (ReplayFast.packedGroup 6 0x1ebc57b45178c3632ea03ec3c9079e1a042a5909900f900661d6801889ab152c1e483cf079a1b14340875b101d1346268851709a908261878208802316b400848c7879a0f3c3d548a98752479244cc0751d0d044e63381129117156422586e50dbe0d6c1c785d121aa1da2225c44b0b9921be1d3838b0abe21ba442c3b12005086665c8856801f003c10c4883801e231a437c00f10dd21c6007887090ff003c4414873801e2212434c00f1115218e00788ec8fcb003c43f4737801e1cda3a5c00f115116a600785a8823f003c08f450b801e142a210c00f084100a600780288023003c0084731801e21a2390c00f10c51a1e00787e48c6b003c61445b5801e1d2a2d7c00f0e610a76007829c8b5b003c2da45ab801e1c822c7c00f0b1d168e00786868b37003c31a40bb801e02ea215c00f0b5d0f1e00783c6846b003c2d54025801e00920edc063227507664e581c512f104fe0d68dae806f00dc09f40218a8a159424688d8802f1294400400f801e005c21585ad004221ca00bc00f004210ac2d1859b03b6076411a8e6f12462264481834711e20b14494834711e20cac5fa85131235003e010800f076a16b400b489992ae39bc44c8f7312451a4e30e84930a8a3eda10ec5451f4a3e620eec3b103b900761998379043a41ec1a78e28802f005c349400f801e0072473c33319b5238e1d78c1883e707cc4d1415f8abe1b9a09fc13f02bd233606988fe9083151434188410f8111262e285c30dbd0fb61f683ef089210fc85148c7835202ec63c43d387b632ea10cc3a9048a0a8c10c839107a602ec0d48bfa87a70e441d4824518f2415c1e94113822636c245cc15d117122fe0d388e6917700e464348758822263241ac2b1106917ae02c911283bf077c2f5468d871e2e92333c55f0d19189e1b28666888f111c43a45358c4e14d218bc39b062d22b61b58c628d9f0dec3674835870620d2383c5790e0d020e2e18082914b0734611489587222332448c3471129222e2ba9063049a1cda442c5750e6e1bda441c57510e30e2c1d3886f8dfe238c0c6485f8e0a1f122d4c6fd117d05b61c8862f1f45007600b801c81930cbc7fb40218b46166c0ed81d9013241fa007c5ad0b52032443988bb186a0e441c7800f0dfa00760e78884801f003c00e80c710e600846dc81ad039e384c442851302d916a62d685a910be462c0e3888490cb0cb41628c1c8b5b38542d68693987603fc0e88e6e83bb15c437c40c9801e00740ee88c717c203222d6c42b0b5a25920eec1dd03b210ac463839104e516b640080ff14fa16248998507189516a60d38bd2802f144400b81cb038a222c2d4859b0c661a4c2d185ad1ee61ac461c887110ca220c351861d00091a4e2d4859b0c66168c2d688910c3a144c34988ad0c02021c34085ff1f2d005e0e2888b0b46166c00780170b5a229443785890a261a4c45690250c020fbc04386810bfe3da47a484051f0121be0e5888b0b4616b461a83b31ee644841c686b102de30e44388883182a21bc35187cd102e204a452c1c50ae216a42d1859b189622ec4408631114a186c30080870bfe3e6a625c5a30b5a3dcc358913290a3090431f8851102122ee0e281cb10bd222e2d185ad038a072c45d888b1ee61ac461c4c418c7e11b2082c339020930f62a58681056a336a472c54b0d02239261cc5a90b4614a41f84871839621c261ac1a718690a1614682851d3930d61d98ff4918f231c15f82bb10c9231e43982bd118d302e26b914a88570d242158c0a982b222c341886e97c318bc1c88c6897a70e941c58ff495a3215c42d87790f7e2fa41a883ba94fb15cc00b801d1f7e14641d780f692cb03fc4ab81cb1131255e0e281c310e5253e24490ac9297025c0f88232823f1c8483b4117893a472a082c20d20a904060808105023e341408b8da8928b32944c7861b13311a563ff879e85530aa434a82a28027004c00480c8927f05ec19786a3073a3f22476c013001223b249ac2c906760be2498c6c50a961eaa493c5731101245e1d78e8c892315a4248861187ea11fa126c24d0c2106ee1d780ed03752436156908c91db15cc14e80e90379238e45486f68e6f1aac35385aa87ab05a439b43d3848a0f4c1518ff307aa09ca46ec5710e020e9c37b48d38ae60702467c5750de5232e37e838f0dc522fe2b885590dee22a437c45b78d060ccc4724209805a01642db82088bd717ac33a85aa916701540848080915317c43728607078d224e03a9040911f117c02780889103155c252858a90ff061c0c7842090f7314c35848758c12028421340118022315a434c0111905218e0088c3c808b004402247e5802230d23a5c01118811cc60088c14853b004414e45b5802216d2390c0110e411ace00888d28cd7004433546678022199a2c7c0110b1d021600880848d2b0044858405d80220172343c011205118d600891ea8177004405d45bb8022430a2d7c01120dd0f1e00883c68b5700442d74025802200922d3c54b0d0d010e02183ea8b43168430e861b1511168659f861f1525166630e8a3a8a3f1a140f5450b802209e413a809f2071116e1d38bd288b30da41af82f4803f007c56881c51415108600880bd18bd0f5600885cf2161044624e85ba8053004462e85b480471cc40148a5c803f071c0e789fe80330cec8a84011802216842cc86010032) (ReplayFast.packedGroup 6 0x15740c6896312aa15a41768925071621c437f857920e622dc47e83f90486242a1fcc3cf07961a8c0bd901b127d0bb60298955004e25ac17684bd12160776029818d12c61a8c0ee81c5116e15e41fc84d30f690fe61bb805301c2072c47583f91f75134e029818d12c615a41e783cb0fe601f427d44bd80a61f4c44344818ad20f3c1e583cd0f2a1fcc279816f204213c4069869d0bb21202176c05306660cc447e868d1215077602983b3110d0636029802712d606340ee86ff124a0bb42ea8886887702dc52843c9897a19e2176c053004e25ac0ee86ff124a071445b86ef0aed0776029818d0aea1bdc1d389252266221a0c6c50700a61abc48586a70d56009c4b583c9079a07744ae854d031a1ba41768737085e23f41c789910b361d2c46b86e10abe0e043098949016e10ec3f5877d14a222ac4758efb124910be2a6837d058a1a14197815d236e134a176c6e900a625742a6802712d6165430382ed0d32322c45742ed80a6190c47589550c1a181c378802712d60f241e6838f0e961b84832853112920dbc24482ed11ae0e0405b861f086a10bc528418d80a615d4013896b031a22ba455c05311550776029802712d615d40ee88af924a22ae8918887838a22da1fcc0ed110d009e029802707660fe42bb896287f3014c4aa83f9004f014c45b8053004e071449248a18c7e0e7c89c43f98ad201f421b402780a622844b188ab1216009c2b0856b1f8a22da013c5530d8a0f3c1e687af109e10dc0b783f90aa6014c01387c111f910de2a986c5086d22ae02986a3115e22dc2b5817b115522be029912312aa05bc2b488ab8aa61b141e783cb079a326a450c05311422552269c3c9079e057426948a1874e154c3628053079e0f340d788b70ada1ebc42787c11f5e23f243cc705100d1d2e374874a909b159445548378bfa1b02407ca4b055a308229fc3cb079a159423c44f7892615fa26ac7e319b111ee07480e5004911de19f826e84d70a74891421f81d209aa0eec55d10e104de2bc886e80fb05bc891405380a601f443c854d07920f3c407813680fb01f443c851102ba476447d413783ba014c288807d087a18f409b87ef12a60f2c1e6847b0ada034c83b88b083bb014c288807d2316259c21e863d026e21e41e783cb079a24c43f7847712a5014e029856b10f2153403e83c9079e0f2c8c588dd0d3a13c441b88050d8a1fec26691d902ba2402029c13700fa077403e821f01a621e41e58137079a32740b780530a9a0f241e788dd0d3a13dc40287fb099a05748ec88f683bb10f446e863d0d3a22bc455413780fa120c09b853f0e7904de2888137127201f48c588dd127a1a7436288a1106d04de241807d0e7a155c2ac807d026e07742b48485129a237436283f98d3a20da0eec557092e250a09bc511128e12144a9407d80fa246403e88c711361354495880109061bf4288891f026e037c46f83b103ba1da431e869d115d04de288807d123e231c44d856b09aa24ac40084830dfa244c1e783cb079a11e41fc87f1120a40644268136918f01f426a892b1002120c43c8511123e0f2c1e6912320ee05bc06980531231135643c854b0d8a01f4288891f09aa226c891816f118e10da26ac8790a2201f448f856b09a9231e2b4891890f321e403e8513123921e62898878915f0f3c1e583cd0ad211dc8d084f0906f0f3c1e5883690f3462c46e869d11da0e9c8ec88f912c21b14288895b079e0f2c31d868310f222bc2b5883690f315c41e587071ee6241c435832f1e2921de28388dc8dbf155c39e45d1889611ac36f4437879e0f2c43c44198d0a134203ec07d0ba201f446384370bfe15c41e483cb07661c1c7e285770a26066c43b890f06623c0447f8f1080fb01f40e288ee80fb01f421b85ff07661c1c20c80d11236123c481492393b2180248dc57107920f2c2c48f2f11fe3d6a20cc43720ee034c31e841900fa240e289895088330f2c1e6848f083211ec3ca87d88e0f41dc273870691ff276487748ef80fa1b1421b88af0aa6143447f88b0918f10dc89188c70d8a23bc28681c51162154c47fc8ab079e0f3420c85690f5e1f62477c07d038a22ba463d1230ba3144c28885d110ef10dc2ff83c90796200437e888b1e7231ec7a645d1838a22f221bc437125e072c43b84a50a2620042e848a18ad224ca20cc3c9079617fc2478418911b030c43ec62f196d213634e84f0906f231c8c345d1927a01f449b443387d217342e886de87af10cc1eb84ca886f071421b45178bfe10620a6c6fd1002034489985f10956325c303814c89371ecc41b4437885210dc42688bd11420f241e588010dfa144c44585ff1e723d342f687c6886f072c21488ef093621f428b8437111923be29488ef0dfa034489985f102061a940a648ef8aa20f3c1e583cd11fe41dc28b80d311de25641cb82b50c7e24ec23d89670fde15a43d5835708d90536068860b0b4a0ecc89191330ae6069c2ac91f50dbe053428384d9098123fe24b88fe8a2f0f241e6851691ff122449948a786ce0d842d44867876216a2426c3c9079a228445384970a2d20ae15a8379091218fc426443787920f2c1e685590dfa225406888670c7a02dc30f84370fc21e54415847a91e30b2419d82ea91db154c2a6896090f3231c40284f2901f1fec266449b8936122424a88788937250c24d887c8eb7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18e37f90ce804f018c01346b3857e22f2251c6590d65045e2518116886f0ea421b48bb871a4652082c3a9020916f62de88ba90a30ac442848e786ea2b42013c5e5004d238e2498499171123862b285671481237e1ba890c901f0de440748d781763f9a0eec57f0c7e0772463c241056211b245ec2b7057a29e2457c395072e2b9a25fc4bf19850816000820518f1176661585d88697015c1a547738ee6191a190c32102fe22ba0c0c69f030209d23b9c2490ee522de1a4823a8e2309141c48710866b1b6c3128334840b184c10248b18d0a29b2457c1c904f122ae2e18bf68a5714ac88c489b8aea238222cc4591fcd225e11d89d90f5512de0f784b6911744243d585ed04751eae11d87ab0465221e11d826d04651c46808871104e921c6295853308c521b62c990da8a7314e425f484da1a61acc7be86511f0d1ace32686571efd173e13c85cf04e512fe25f836e8a5b15d4312862b0d661cdc831446f8a5a11ba41cc737119d20b62af87208fdb16b443445378a6e31923d6d1e11f811eae2e486008e7709144714711808e432a385c22f04ed06a60d48bce8117091404545c18aca253a104c5e50b820822377c5d509ce408236ac6b30109182e30580a5084d1b3656c832f15951a868738b330d022cb233eca4f10ea2fb47974673868e07bc04886d48c5b0b3c60c462186ca24b42dd460d927615ec8ba882688b718f434e845a8bef17fc35d45d98b760dba2c8c51d0b4d163626a82a0896f116488782fa84fb04a437f80c482530f0409481cb0d9904a61e081cb078219cc062827d02523dcc5c186fd100244cc06891230e0e144c2f185f10332222c310427d8ce6031413e814c886f08341a0832084fb1bf403b42438d0a1b0a0aac1550a7d078e30c81e304c9055e0ab85910a7e19f425b86a104f907763f6894e83a318fc87241c98c56189411a40d58c7e253a062c3c101aa03140e482bd1589072606281c9078203540d882b7163507260e880c5878203540ee80c51d1604a615e81c8818b077474a812903ba03541e082bf0d9a0afc090811b122e15cc1d7851901de0a7404b8b930b1a2e2c60480c5048618b42ff819d0c0233e2121c2bf170504a61e0812901a9077606a83c103ba10dc15e8ac283bb077406a83c1086e0adc0d88b1883bb03541e082bf0bb1072615f8aa482530adc15f8af081ab04a41e085f702520f040e48ac503ba18345d080d50dde2c6a06ac0af01aa090c2fbc1c314e1090e8ec8b4b11ba1a7421e863d193a3dcc0b78c2716f1077609484371799035606980d520ee29c20e4c1c90bee0e2421e870111ba441412181dc8bef04a40e8c60d174107260948bcd078207440e48a7083a304a41e086d1179a07445d041298bee3a2c09446f18b2e3982377c57307461b86380886b07891b461c48c028bef04a41e081cb0bed1b360e18a448b1b0e142a9861b0b1a11a221ac3db08691aae3df8699866203822fbc1c3148a144c5cc8b8319ba1a0425085ff10aa215c38b88330d7621b43314129878219cc1da85f7086e070c5378bc5092a0e142a990770fa6034c5bb917716921a0c3e082c5065e215442b91790f221cec0d682e50252078403f81b11586187436685fd0d270d2411e46798d061a045a246738bb218360e583c0897b0e5c25e45f78782176421b8b19038629bc2fb8ac3048202bc4088607a1d220e22fbc389074a0e142a98b19078215e483b8bc50faa177431f849501463edc30982788bb30f040e68b9e83cb159c0f245ab8ce614f22d2c56517250fc642a82c523a1075e2cf85a507e1009e01381d682ab009c0aa4591804e1c4229fc0270b2113ee013870a89a717fc36044bd872a2b8a240c3830d2510de0e683c087f317ec43d41e58aca298a0dfc3b3034e0e2c0df86ff03ca041c8aa9132879b1a0c47343c187f227441e681c5078225fa217c3af122e14640c285aa880720447ea919087f33a2c1e6c9f5079a073c4e843cd9c2a27dc1d389f51f5e26d434189eb0aca124c64443cb872216a21e0c3c1134a15e47e289c3072a0f2c4fb833107990f3e2ff848f1f510f362898c3d13e10f2e2bc8fc5076624b483b81a7231615642d486fd13a220b489983c10be221242f180f7014a18d21e0d12307660f044fb81cf13ea15642d486fd0a2622540cb838f13e226544da815d0576384a1e0d123033615e483b912306ee3f144e183950e620f040b783cb0da2213c42a87970f220f340cc83cf136a0b14172831103c229d21e7cc2f119204f411585d4879b15e47e2833113850f2e34089f10a26073c4fa43c18a8e15344fa851313e107762f8915e831b2004252814c80a717dc0294027831a009c0e3884d03ba009c0e381cf031a226c1d38547079e0f343d68859078222f47f78faf112d0f0601381c7039e063470a889a83bb009c0e381cf031a226c3628e151179063601381cf0a8e24ec0c68919123e1594240881b09ed063649d907701a6448c0138547079e0f340ee89530aca0f043f787ab0d8a06344b343c1804e124c29f41dda24605bc0138547079e0f2c2b184f3086e406440f857f031a124c4ac418d833609ba029d025080601d4810402780a6009c4b5818d12ba0774492838b074e1bfc1e08345067e23f4217890a83bb014c45581c5116e062c4aa890b06620772176c38b23910636029802712d6) (ReplayFast.packedGroup 6 0x2641a081a502a6126c05581b3069a0df414a8b3104020ce224dc27902660da41238467063d11a61d685af06820c94191821511790a2e482883e80530a2c6718a4700522d641ce8aa70c3e22742a88381172a15b425d87e10fd61d443cb874f0366054c04c8469068e06940b781b901a6129c622446996b22cc449f857d17e62e7a171c86109362172014caa70c3e2e5444e8551070212ec3f5877d0762026410691f7068208cc0f085c904d200a411f82a485172a9c579824105620b8c5ac839b0516291c49d9077173e034c47d8b9485172a9c1458af285c72a9c57987d3148e0a2e3078b94810b021414582e30c3611a467181ba88d3186c22c81bb838a29ca076c1bb01da06140c480bb10190eee04c83ba88b31c140ac42e385c60ec4671824501320eec33981c5147229cc5328551195e215c3f384bb015606b47f38c3f14590eee0ce8341041a1eaa171c1c505c509ce83b91230fa61d8c07480e5030a09ca171c70502b2286c15a8a730a9e0de417186030e6a46b2171c7d305c50d5e1dd8efc851702141ab828a87770ee4794408d811a00921d4c48923450d5e67187050d2e18dc00f832185763bf2145c0850d2e18dc14542e3943629cc4158a6485171c1467081c506420a2c17183471e521cd40acc57907660562145c60305ae2ffc1458a8108062c72190c1c50fa6007c4668a6485c72d345488bff101e2b52145c373056a42343db8fb308d22b1c6188b7a810b02141ab427392960092042c28b001e338c1d88673038a09cc5378ce3010a28b40078391048a0ec429c81fb0aea28e415180ab10620c4c807857c85470e441d44273876209cc1908a2c84e72994244841f06ee15440078a39048a0e4416283bb14d61574151878d0fc2116430984bb015606b4171827288b30e4447543bb8d4643fc3a4831287533fcc63c833501ce2032190c82303f90a8e3ca8797054507f61228458801f0ec41228391001e03ac44183a920ae07f410d864511090a2e14583bb0bea2b540e28321143517d61dd8377072207143b9893b0bea28b23b9c7730bea0c862bc907722460ecc49680e5030a1c8c05d83208beb0ad451c8a65066218fc2fa4773968228b45ff8b4920ee03842b480d30f790eee30183770aa20b5c5ff8773161e2b9424481c5143615e449d907722460ecc4968b1901a603940b78185053a02ec2b486a30126204c3cc879d0f361e3c3f187190f720c4c4a783bb162a19342d191a303e20f640284773838a0ddc43287b70f1e1dcc49d8a39062620c62878a6a8ee702643b9857922460ecc496818501760b46253813a85171f4c1688831056a0714516833b075a0a2a168c2d11063071450d42d186ee071453288650f7620cc8ce85fd01320d0411d8773042a0b423b9c37710ca1ed43ca8a6514de18fc47c8a528627057418945f5813207bc1a387251d8e17d43b945b38ada037c06a428b90760a2c64843578b660d5c4188ce3003d20c62a880b7038a187c244841f08721f8c4188ce30c3e0aec4308a52901b026409946ab866646421abc8d70af224ec83b8fc501a603941bb835715022b0c54d856901aa1aac3fb435786ee154483b80d3076624ec2bc81a7083e02dc15d861f09761f843f587e70f2a1df45288be916320d5c2b488ff101a253c58a84b30c7a157429e85d51f56109a46bc01f119b0ddc2a880b70c3e12ec0e287eb14361df452845b38b66338c46645b3919a15e47e28abd161e2dbc30180b70c3e16cc3bb87b711f923360e28a6490bb125c42e48658666038227dc4fb24051c8e0b0816500490c4e3428864854709141d885690d460c4c1008885119a0a8a339c24517fe208c22cc67311ad0c860f7834708b10b46357819106820bac19282cf042602ec35783ad07220d0419082eb04260b440fe46b789f61c8c35b489d816e2a9a145c28b0592092444e443d8696361a18cc529087a237438085f1137a0c64358475b896a1d6a483c7b7120b1fec45c4903871a337a480c33119b523fe2b491e891fb0cc48c848fb8ad2107c2448c408443088452844358a92107c24284348443088446f45a9871e16a247cc569083e12144b648f591ea06ca307c4890ada183a47bc3910c561714373462d872218b2477d03f1bc6313a316c62b03e50ea612283a90c59017602e85f907a11ef63de80d490832aa440d44438d462102194c3ad0df6110c19448ed8f6a3ef487246b396a60fd45a7467f8d6619fa19cc339128120ee1c8883a91d709d45fc86e690770b2441d47d18af20ecc3e8428b85920eb4145483b90760a2e19c828b0b361ab410a905485db1b0c33d82ec8dab0da41af82f88d4f29fc5258b1a8a6317fc78d452d81d600920fdc3b10aea477c32188730dee1a9c3228391039207ca042c39107620914411852d0a62000463c8613017e3eb4373808503f61a2c2d6452d8762091429691111f5a02fc0fd86d48543187c15048c78c7e0ac4240435986b21f023d9cc7d0afd10ee1c186d310ae1de421d477b89320e6c2b2841f0c7e231a2a1c381016e187c24c85430ef6294234dc63f14cd183e1588241073e107c31f918e8a87150c3ff87b30d350a160e6898285030a041428ded0506379a2ddc60f084d08d630d861f141907f605d81c904f209dc12485bb03fa08d245ec2d10391183e307836e85033ba475782811bf5)) (q (ReplayFast.packedGroup 6 0x55e2b481558702187c05b80d5203e294209ac1bf20ed03860148341084500460088ce302ad004609a81570ec60ecc2bc801115362a0415a839704e62adc1bb893b20ee448c4968ac3157a034c072816f030a18fc14e842101261a8c0708a9102aa1dfa070cac30d460cb4409879b0f7203820abc011027f0ed400f413580220ed43e9801e81b7123c3084011838a0ed401480db19c6004431c8a390e6a46443db87b90f1e1c5c09f83c9026904fe6718a39145a0c4c535850f0e6a28e409aca6f0d4616d2008c0db076a00a408282d3002104162af833b026a04146384135871e0ec4347821a8023036c67181c514de0ed401482bb145a0ccc00886ab069e0374535829901ce03ac2d181750682383c3f2813e81bb22e48da84688023036c67181c5145a29bc1da80290abe1edc3fd88b914d6037407380eb02ea168c3f28187004a024c1f380510546140c2318bdd0a661a242e9801081bb07142d780db81b61f4c49d83b50052448c83b80e5053a024c1d98579125a061421087630c0605bc06980dd02aa46443dc81350e2e2c6457286a309a62bf20aac3b30af20cac7dc81f513b243bc62d41358f6a1ee47de87170a71037630182bb076a2ffc8c887b51f7a1e5c06e81d116322b948dc8ad481bb2f145b791b91681036e0e282bb06ee22d450d8397048210dc1948a3902aa0e3c287873514ca29ac34c863f0a9a1ed43db87bb1f7a1d1c41981d1052212fc06980dd01b6080c04c8347026a02ac11082170366185c30c835502b6055a0aac1c506ee0aec50d8241086e0ca451c83b5005228b41628241072e22d415d86990f6a1edc3dd8fbd0ede1d1c3bb88330a361b1c3648a650c7e12fc0e884b90522037406d81b303c6080c0aa43298aea0e5c0c886af11e2143c5168a6b066621943da87b71f7a1e3c19482c308d110de0e28a1b06ee29bc21b8a390e6a1a8c34c87b90e2e16d62698a52886f07145378a1b04820e5c1da8029057610dc1c7868d06760b2453584b514ca18fc2b485b5105e12fc04c889105561f940c3818f026a00940d580a318a50aae19d838f055516d61d68fbd0fe60a441008727113e415221bc1c5145a286c1cb86ab038a286c1208397076a00a415d87b50f6e1eec3dc8fbd0eee20cc38b8a650c7e074414880d3040218fc516824105760ddc19984bf0682026425c813504c21f940f0832504721a7441b42a38c520a8c21b83410b5a22a22d7cce3057628b419982988a730aec0e88bc516de0cc460b867b119112fe2418fa90bfe294a25cc0ab097e184c12f84b9111d12fe33084b9891e294a24dcc4508a220321e4c49b0c4618a43f687370d160f2224dc55f18e2140c416868f0c8a21a2169c19102e9086e34582d30b5a4154126821b0b3505d61a0817485330d0414c8ecc85570aac0d2436b8bfe123c33140618cce157c32186450e9616b42da842b0972431c376815f09d20dac03044238132083462e823b046617242d6824d0b1e22a20bac17506ba026410691e7047608cc2e482d2867315ac2b68bc485a7157c3a5824d0b1d0b46055880c820b0a8c08242ab875a157c0b48161067625048a885f90d521d2c15184c10dca1c8437584231f4d0a8e31186290b1d09ce1da8429005108861ba8220848f0aac123872284470da416682a8842f1ed43db876f0e8e1ddc16188f483fb039404c8723034907ee0768458805300a45c681fb14ba07f41bb80ed160e0ad41cb893b20ee448c3e98bc101a605bc5de8b690c7e0cc47e541fd956e0aec1ba8ce320ee1f4c58380d3177a180c5b482410c7e0a4c3c287bb0d3107ee01481b5004502161a381fd02c222ea014c085172a07ec5d1861b0a9e00a41118217048a2d645d1861b0a9e0bc442b87e7097602ac0d68fe716622ffc61f42179746153c30d822316b22e54579845904e6085c52383470ada2cc406a90311819088e04c8b950fa60eec5238af30ada085c16880d483f7021401481fb172a122419c8b5907220a8c12283b113463fcc31681ef01562cc45ff82c5069a2e6c2ae86e70d1216b444291dd04462132151cb950912107c19c8b5915e609cc195834705462cc2139cb9515e618fc04c8489083e09cc24d8a47173e15b406f847d0fde1f8c2878b9b170a129c8a28434842f034c06f9077148d07ee3098b950912107c19c8b590aa20e44000821706560d1c59882c505a60a8c579824519c60ec4045819d148e072433b84bf03f62e7a25fc2c5127e467c3cc80d30fc620a440642a3858a18fc1518b9f1276291c2b680df08fa1fbc3c7846917e50a8e35182a285a718ac31283910d3a1cdc5cf82a30a722bca151c569073618fc51e8a4720ee448c069816f08fa405418a42178c2600043158625172a122420f833916b215441c885af0bea091467183b10116067416181c90cd60b4c33b8bff042e07ee2ba81fb20c61b6c151917d097d085e5238b59173e1a8c0bd919f1c7a034c10b81948beb02645ca8489083e2bcc139863f148e15b406f847d05a31fbc3f184bb01560b422d7c613000218ac31283910e6e2e7c24d85398116067433a81c8893715a457982730c7e291c06f847d2066311a234c37d18010d361be857d0d0a2fba19cc55107220eb43e9800f148e2bcc1cf8b950c7e15b406f894f0fde1fdc3a387590f1206e40b7846915e6291c5ca80df073e) (ReplayFast.packedGroup 6 0x34c2538138859f0aac44682a28557198c2ff8086854b2f6430042a3856a0ac44ff42998926290214ac07d12e907f60fe807d038e283a148c099237d07f688181fc84e71514369849d1f4907f603e81c7039e28420eec493142901f60ee9123039e01f40fe8acb035e2b4c3e98ac90d4605bc567856502b2124c37f8ad70a8a15fc40d87f30e1e2b320fec8e903f9095e2498aec83fb24ec57881fd15b21a8c2b1912302de2bb42a384930afe206c3f9870f15d107760e7807d03ba07344cd41dd83ba1b441d29171035e09f41a2826f04ae07344c242578a8e158c0e689a9102221643ff857f093a267a0eec1cd133901f60e7807d04ae09cc0ac86ff0da241dc06987d30522077459f8b270ef62a4a0eec4930aca151446381dd15110a462d08a8b168610ec59e4273a24605bc83b80d30fa624ec13941d18562074212bd12320ee05bc06987d3127601f40e782730da215e449d912320ee21bc0b780d30fa6151c12b8b4316962c9c59d863f09260a4212bc2570c7e124c4638a8f150a2a1c148c6a31082086a139cb2f163e2cac2b186a30c7e124c2a38a4c84af2a2c59b82b10da6187424e85ff1f69093e33b82d483270f8429f407d832601f20d4c0531fb617520c9c1fd20ee1d8c89180e5185e0a720a2d0770af20ecc12781071f56175203ec3b31f5e06a40e7807c820741cc0b4838d032501f61c6807d02d224ec2bd8103028a064e1a384b6828b0e34382810280fb24ec0948563071a064c0e689bb139a273c351849320da206c3f9807d028906a647481a8842f251416c41a9839e19fc49d81290ac606a41c7819304ae2f7c3098547039a085c4e642578252095c2a38563039a262c4dd89cd07361a8c249857f10363ef43f981d10fae3f820d4c1cd0352273212bc1cd139d093631f8a4c84930ac431f84930aca0e6c0e8821f0f0d040e1d981a701a244cc08185f104920fe20d4c9d50352262a110c3db086a06b4266421f8ffe1fa47d8857e84371594246857e84230cc410841fda3b60cec0c5821f03f9085e249863f0f6619820c9c2c906760ae40c58193063a408200dc01b2041084635188e4840724ec09441e3892618fc3518a4c837f015c35b41a98c7e12020cac37b03660b6c134419185ca078411e85fd0d8505fe162839b0e5a11920bbc6830d7e20f441f87f31f662f6a0bac39f231905c631382a4820b1f94082842082c70714516415b8a961d6a031c00d00120652014c39306dd004605f85da801f00a40078011018618bc65b8011072218bc0618ff300ee1bfc579806316b20e6c5ca863f064e19ec5ff8b3102e20df41628a47147a15b406f8b9f0aea05b413b823f06ca09240f085d318221ea439b878d0a4e1bec3a88fbd0f2a11f432381b905260a5432d89d9061e334a031c0110c5e030c65b8011072218bc0618ff300ee1bfc57987d3148e0e7c5ca80df064e058c19c8b9f075a2cc40b6827706d209240f085d30b1e056c5cd80630855056e1be88b903221fe419587511849018e1a0821502fd00a600880630051003e007815b02e341dc891818508f600443178c08801f003c0ad80110722030c3178ff306ee071451c8a65143605c434c400f8fa6003a0b1c89b11e2143c0b1400f82b6004431780c3001e071450d8a6502ea32dc516417586ee21940b8c7bb10660f3c5294163a3c23e7c323415b876a00a20a8c0e723e10416167816302a103860d48420802338540b88ce302e203840148011148e04141e48b9506722d645cf817b0d46056c31e817501a6311c0bb875282eb09342af849b054e0844390415b87922e7c19c8b9502b6034c0ba415b988e1d5438c815a82eb0f2424d8bdf0a2905c60088aa715e605c45ac817507360ac449d907722462e545cf80d302de07442b486a30f0605de80c81be82eb004457988250022291c0b88b59154e2bcc1cd82b1172a037c0e88fbd105e0dac5c24171802205c43e98a4682e30044070802901322bcc1cf8aa7056223c41558339172a05bc06f8a1303a103860ba8ce30022291c0ba8b31154e0e0449083b1172a03845ac8bff073a0b140f1863d04062e7c2ba850f0df62e6c34e815d0d0a11a41a6878d0f1e02d40568797107e0c5435e817702e2194410b4203858a15b40bd86a3127e467c3cf8475101613e20f1c011166203845ac82c5148e0e745ff8b950ada2a9c1c082030132078c5cf850f173611a41a6878d015609543ca880d02761dbc06984830a4e11f2101c011166203845ac82c5148e0e745ff8b950ada2a9c1c089210406034c8cf8b9f0a1e2e6c0ae868508d20d343c680b5015a1d440dc817702e2085e07f809909f62acc6898d5304ae0bcc696420380222cc40708b59058a2ffc1018b9f0a1e2e6c168834c84072cc45ac8a47172a078e2b6817b0d4624fc3cf880b037f1c3c5c240e181c205d20c8c15d0d0a465c45c417580222a9c579817505622cc449d87d320ee448c5ca8b9f16b2034c0b78bff07360b140e886a3200a1e0a0bac01115e6291c1cf8aa704820ac4598838102ea2d641628b950ada18fc06f8e010a4e11b42478b8482eb00445798a47073e2a9c15883ad02ea064428786af173605742a68685172a037c0e887810ff60d0419182c30e5a1494267417580222bcc523839f154e0ac45cf856b172a18fc06f90e50f0e1fa40adc0db1709))) (q (q (ReplayFast.packedGroup 6 0x275c0a5c50f0fa6178c0bf4061a24602a42ad83b30af201440d3857b032e01843b387d50a7a137426b84af194101860309123032e15e41d9886b0152077c0d7805120ee1f4c09a855b017a15ec39884af07ce04dc7d585e321be18cc1f041378baa0a7c44340618152143c03041178cfe12bc3828eee80c3014408b81e3026e02f4030839300a2448c1d981a70296236a0f1c0bd00a20be403081370a8e158c05490770afe03bc078881b0b461fcc891869d0ab605bc0c5829d09ea178c1f384b321be13a209bc061026d07460c58bf0826f424c899406180a2045c891805100c2014c05480bd0af6062c0a588490bc607442ad83b30af2069c3b385dd0c6a17c409b80d083a31cc41f3817f8af6077c5f184af200219f2030c0a900a202f42bd91330baa0ecc2bc91230fa6061403085dd137a0b5409b4061a26617542ad87310c8a190c0b383e70856018427486dd095e14da0aac32f0d46134a09bc425034e3eec3ea80a3221a1182088cf1d04b63b0a028c11120ee034c67187d30152143c0288ae316da2a642b288c7039e05545bc8b57026e2d9a028c0a90222338c03e912302de41dc06987d30a1e0b14028832f02fe0e6c0e8813504920df436291d7109e1e543cb876f062209041448ab50b822aea0e8c1e3039e0a945c5417f99c602a4287811100a2151c53f8b05161a02dc30f81cf09762bc43f3813510ae1a9a028cce300fa02a4088912320ee039414e8093076615e449685a30a1e061406987d308420f9c02881e1065e05fc0e8813506fa092434183f123ad078e0e78aa483a307442b281cf172507460e781d082ff02a4088850f19c629fc5868565039e2bc409a8b1b04e62bea088cce304ae158c03e87d302fe078c10f81350a8e044413688d9153909b62b188d90a862daa10fc21f039e2a5210fc1cf0a862d420f1c17f19c6095c2b1807d0fa6151c53b8adf15ba121c46c81cf054204d456c417f99c641dc891807d02de034c136821f026a151c0bf82a903c5087e0bf81cf043d09b6671825700fa09b409a82a915060a862a3856316122c4424c861f016e1632136c26d039e29e2136c5470ac6073c47184d50541095e2b1912320ee039414e8093076615e44968ce300fa061421082570a8a04ec24188d884af095c3e981cf04da2a5409a8a9c84db02a43e983b30af224b4891818519c641dc07285a3053a024c1f3842100a2095c17f81cf0a8e143c03c8339026a2dc45b2863f05620fd4639826d1dbd0ce62b180d316a6124c31f857f10361e5406d8b4e85ff2b9c09b81cf15b1095e671807d0552338c83b80d3224605bc03e81cf0a8e095c17f821f026a078e0f18abe843f0e6c162856315460cbc351863f09260c5410f879e85ff2a0c09b8a7884af338c891816f00fa095c0bfc39b058a158c19786a302fe0c54292901684af151c05487d319c60ecc2bc892d20ee034c891816f030a01f4072829d0b4602f404983e7084201440e781e104ae04d45888aff065e1a8c10d884709a5095e03e837d0a8e0b142b186cd15da1a8c12b857f1036207440f879715521ddc38b83150d820d44324865104c50a865758aed016e0a8217cc129026a0312177c57f0d2a0c52152cb930aca0552054c547017a0a940e681cf0fa624ec1e080a91366273c4e08135055227ca054c2a5039a073c49d83c10fa602f417f8135096a158c177815d0b4e037405442ef817a0bbc17c8fa485ff0f044d580dd13750be624989b085df26e44088986854b0bbc152424996f22b141248bc685df06bc165c57b0a29078e2b181e285530cbc221429b8baa26f414d42a599c601f405e81cf20ee448c3e9893b01a605bc15282a90ac61692154c1d105522e440f18b5483a32d5c5c9839b0c7e124c10f878703a22a92154c0dd11721ff440f84f716a50376162832f01b90a9656c8aef15e21b34073c2c501b902f607380bd05ae338c03e40e785ae039c19c4151839e28c2073c57b2206007c05e81c70af6021c07382790aca09cc11c83c902a21452073c087093a15ec073822b0a2a158c0a882730471039e04c8347076215d4287888b094e1c3462282ef0cfa039c39189d905490a560e78a4284f3073c5204239839e2922115c1cf148902f688182d7052a440c2bd89750fa61cc41d88577119202f438283b701a219b45e540bd8e62025c1a381f511920594891857907621a2c34785ad0baa3eac05e822b0471092e0e6897c83ef124c50240d98a4611e2012c3470592083438489a1185e0094073824b01b105f65d0817b16b505461a381690d222f7c0be82ff11aa1b541b182cd059607dc2d682a902a214b2111d177147d077e0cc9122817b0e3c2bc83af13b2077c17c40a9839a271a045c3b110460e3406180a918f2022a054c38d048a030c054836b04f2173c11180248153092c0738425017a02a2111c0eb044507962b181e487c329ec27443d58272114409942f9875e069c89e859b05f10dae122890280f301e40d443558cbe3fa435d434d855e439219cd103059d0ca638a86d2811b024c046431d8156090415886070da50b9604f802485a728044088a54859f07f403e8295039e0b3c0e38a4911c2290414c88c7196a32244ff8a430cf60d1c1ea42cf838e0b3a168c0c304ed0b3e47085470af6290414c863f0afe206c4108795106602641678023129e) (ReplayFast.packedGroup 6 0x3d42bd8827127604a42b19123030a05bc0a58051072241dc1d985790fa60b5c62882c50d460cbc0b6855d112a0104193867102aa04d2020cc5100a20e442bd88270082060407781550ce2053c0fb41818a8e07344e5899d09320e6c177416d839a03744e7414b81ea0084028860d029604a407a80210af6209c3e981cf055231420a5c1cf01ea00840e689d4826b448c0c28579125a41dc0d387d1021a0dbc2ec81d703a103d68ba805081e33fbc320884e81db17bc19240e9855e401a065c60b0a7902a603a81328117468423f4053985a190c4394031853a00c2010c02100a60144076808680a701448ba80210a8e021c0e79077224624ec3e98ae916fe2e0c5a780d302de04d40a54021838e014402981b100a2014c0768021015208e41c2805101da151c0e780f50196022c40e8c1b04450086028805301da0084054c05100a603b4122857b072205b424e8099033a18b40c0405380a245d402982d7059d014e0e381cf00a203d40548a1100a60086010823880a71b2c078805101ea071c0e7854704f2032c31f881b103a1e543fd88f903ca014c2878294815301442bd845920ee448c05480e901ca061414e84a70176024c09d41f7866a1b9a0f2c15d07b610620c0c087094e060430088ef0cf9078e1bc91ae83bb02641a3842c8043008413c41a98ad21c3a06dc56901b501762cf805c803b1a0c00e4195868e0a420c8c37310c905560d3873a82a307f456a414f829e093a078c0510af6151c0e780f1004603b4575893b0fa641dc8918b8b1712238c5a880d302de052e3518563049903c60e381cf00a215ec07880a903f62922054c05101ea030c0e385470c5e0e441938ff30cf6052c04c813302da02a41b4836501460cac197803108ce0c7c0a840f180a2030c16b80f110fa08e20a5c0510c5e030c1c88ff3064e052c83b912301ca03a414e85a307ce024c2dc414b9f3e0ecc8f0893b0fa615e432390470df503d603080f181da01f2028c1c701ea06a4078854700a228345018a05029632ba08cc3f50a2d03d60788051038e02f408c80f5140227ec2a3855b140a008410d8a0d103e1c5c2ff847713fa0cbc17640f1838e03c2089c113011103c6078815502320144043834904de064430e86d30d06065442a8857018a1c5c419820a832b158c139415582aa04641a480f500a2151c04c80f103c607740f0823d0bfa021c36988590e36215c3bc88550e2e187424e832904b2094c0ca86830d85077636988570ef220d42878a190ac6077446c41e382aa046427286ff01ea014450e82b109ca1bfc04381e30bfe12742a385630afe2084419869b0cc5055608c84e5074e0d241df919b01ea014437f854701e2021c0aa850f03ca09ca0aaca3b010e05540f1c50f14e1055624e8563238a0552078c11900a202f42a38e1501e228ba07ac0f503c601440e38a0683c7071c02880f5017a27ec0ae81a9141a07dc10e40f580a203d40f181c70495087e30e8a5e843b164410e41e3839a078c07a8051017a087c0e38973130600844bd41e383c60144043421f838e25da0f1c0f5023215ec0f1849f0dfe145443f855f096203340578dc883c704642a080f500a202f42bd82cb074e1bfc43f85750abe1bdc25889d7019a1a746e48c550ace15fc40f871703c61a142fb41e3838e25ca0c8c1c7050903d60f18383023206a407a80510692026410f868323ae21543c887170322071c8eb88571066215438b8683074e0efc1ae82eb0b32082c043421f838e078c2a28051017a03c636988590ffe03c4513420b8bfe127435d845b0cb9078e028811901ea06a405e863b03c6071c536820b14760cfc10bc2eb06ba1ce2105c68502ba0dec19782c505ce1e4c3c78791069202643fa883f10aa358c26886c3082a0b4a0f1c1c7145d064619782c5032103d605e81a9023201440f181c701ea29b453486830ac60aa46448a3509ca1ce41a480990906466c09d831d142d03d60ae820b14e2475c2d388590a3a1c6c3ff80990afa03d48a2420b8ac622e43fd881d041641b20f1c1c7145e28ac5148563196a124c51341a99c2a04620bfc74d0d55059e68f8a2e829721643ff80f08233073c02881c7023201444ba81c7039e151c065881f0e2e20743c780bd00c2021c0a581371461052e0e382c5065e055423480530a1e290a09bc099068208343d586450d5a22a209ac49d09262dfa08cca110546151c13c8299019618fc410811790660aaa078c56509ed032e47082990afd02a604382790bfe222410d4061839e071c5104053838e08aa028c1a7015201442bc806100a604d483b83b301e21774052857b095a275c0e684db019503c6029805100c202a406681350af61cc425689d702ce032c04b811c819718dc066821680a7014403080a90af20ecc435805303be41dc2bd84a90af2069c05e89d70c6e1c1408b8f8d01a203bc4a285a10c16046426e80cb008e324a029c0f100fa15ec0288061015212a42bc83b310d602f44eb867f1d86014c02784e109c630cc04440538152143c2bd80bd00a2018425482f9019a275c078867f026e014c0a541378af20ecc4358ec320ee077c2ea84e70fa6047476d8b2107ea412a078c0a900c2077c83b8579076621ac287813701de15740d380f109ae138429e842710921824373835d017103c6054850f20ee03c40d4806100a2)) (q (ReplayFast.packedGroup 6 0x94e0108ac6849f0084505424d80422af2125c021156d09260108aa6848f0084560424380422f2211cc02116dd08ae01089ec844700844fc422180422c1a10ec0211631086e0108b0e83fb008457941fb804229920fbc0211681075e0108a72835300845dd417d80422ec20b0c02113b904ae0108b388233008457e40db80422ab2065cc4d1f8101fe04f812b180d00660108ba3003214445d0401980422e1c5d180191492069c2b9852915ea01fc5c78b9707ea15a431f88f90fe21f7480c811907b62e742aa9077224605bc0d484f30d3a12cc06585d480ff00845d18019149212942948af50ae62e1c2ff83b30e0e2e5c1fa848f0c7e3d6c7af907913b2165464b401980422e1c5d185ff0a262e745cb83f5091e075c5c784a500322ccc350863b02ba388c7c08f611892411200cc02103ee2e8c5cb81d7171e12945c3848f07ea17fc2898b9d09d6006403f83fd032e066c7ad8e1917b213243008c4d1ec101fe7218c7b1c9100660108b970032202438c8b8707ea123c5d185ff03ae2e3c25281fb083601fc0fb83d90aae15ac275816f02fa06dc164833b01b611e40d2863f083a058457a845d23aa108200cc021170e0fd45d18513173a12d42b584eb031a13c40b7817d0d3a00620fdc021170e0fd45d18513173a12d42b584eb0fb21f6c3f987fb031a13c445c816f02fa1a7400c8b3283ef00845d18513173a2e1c5cb854d07ea12d42b584eb02321f643ed87f30ff6063427884cb02de05f434e80190d41075e0108ba30a262e7425a8b8707b6152408c81d70fb50466247811883af1f8c3fd8220839b0ec43b441bb83de0e347f3824721d506461ad90f2831300840e58b58820700848ba88a52246062483b8167071a07bc07f88070e0a040c36b89a321a1040e081857920ee0e340f78347064e232417b872b219609ac13d80a50db622b20c6c569096a0fd4279417f8042307a0b3c93b1149045e00b80bb00422bcc5238021173e003c5d18b31172a037c31f8fef109e1e5406d8b848177338c010800f08b10076580852914ad005e0108017017600740078b49179a0ccc7f7885b0f7e071446f8a6f19c62c6200ec0bb002e09440c68571003a200437e8483094a144c0b3819123be18f408b839914c605fc52d411785761aac08b87ba832307140fb8086803b059c00e81fa82cf071451540bb8042005c0b3800f017600840078163003a06ea0b1c02102c5059e00b825102ce06367b98529224605140c28191031a0e4a0c8d0770766069c1b78c2b0535059e00b81670666144c00e8191094a20040e28087039a29b414588d083230ccc0e280870bfe064445c91990485064652c817f14c1007619982bb0d9e187400e81ad11cd059e2b882bb06ea144c0eb84a5100207145148a23145e07340b385ff0c3a084442a88570322287a0ebc513057607145128a29016e187c1718a2283231c5c41983ad06a905fe15d83750aa2122405b861f083e10e43f587bf0efa05fa015c0751fb5005e010801703ae00ac05d81c514dd00ae0eb802b002e0644294821b16362f1c0fe8bb88437005c01581d7032214a47b984bd0666154c1e682b50a26086a0c8c19103f7071453841919fde071450481910a2629a20c8c85b0f7e07140c88a1910aa1e4418983bb146d075e010801703ae07ec05d81ba83f7075c015801703f63dcc294912302de144c10e8191162e0374573421d8f6a1edc3cb87fb237222e45ba41fb83ae00ac00b851303f607145068a6d01ba0eec51d41fb838a287453689070321075e015801703ae02ec34183331fde215438b88d10042071452941d780561a0c1998fef109e215442d87970ffa1c5c3df88b9032223440eb8f730a52448c0b791b90a262b820ebc1c5238502ee67184588057008400b802b169a2d2c1bb81c5145e3dcc294912320ee2c9c4578ad7168605bc06986a306621a6415a863f0e3d00ae010802b1692154c0e28a2b1ee614a459184bd15a60cc415a8cdb0a2619e2015c021002e00ac54881c503f628b2015c017005614a405d858902b102ee7b988630a26448c83b818508f6024c05d8a8d04222a1205dc0bb027500ae0158483094a144c0e28a29144e2894511861b083e0f4a015c1d70a26154c1bc86c5038a28a40e684b51a3e213c42a87fd09960f6451388ff083a107c51285570055086e5898b1b199a2b8a00bc0170042003c289820b80420e4400788670722156437e86e50dc618948f083c70d4a0f420fec3cf0d7206420fbc5ff066629a450c82432326064200bc01703ca075e0e289fa802f0084007801703ae0796010818d001d075e010800f0ab2071450188010dfa144c24185d1140e280434283db0bfe32cc3d68f4c839f00845488ac71f322b020e6c1cd14521a0451741cd8d0622c20e3c32f165502ce0108aa701662e8a0d8c021154e2e8c5c6884315e50606226918482db0084159415b8042201a0a5c02110f104d62b9842e81eb15ac362815a817b1c14030407d8c3a186c55040618042201c4e94041972a008602080f50af6018405e8021034e01f445f8ce307c60b34306814b00c202f40108041026a01f2010c02101ea25d2030c04101ea018403e8ce3039e07344d54061808203d40304135848a0e341d8813482971c141db8bcb01a104d60d380518bf60e340f7819d0392268a020c021039e) (ReplayFast.packedGroup 6 0x9b40aa819d0cd630aa19ac33506fb385411143358af23f1418e81af0782092c474828484971a8c1978bd683cb154c0f2424586fa0ddc13c40b181fe02c20e0c2e3065e05420b8c1cb052902de0e181d6814f029c1b740b1816202dc125414f876216b40b840ef86d22f42030c5530b6d01463e98579075e01e4190824907ae01841ec839102aa09140d39077038203bc0288391048a19c40a78327066a142a1ecc579075e0c8412483d7181e05521ebc0790179060e04a818287a708f489b8232879f40f481f42e785ce0a2a1e4c33d078f1ce48cd83c487773bc43258ef2876f156400742e78c3a09ca05bc0af016e0b9a1cbc5e11a650d967818f0f08123572190c07905de0af4030893b22461f4c09482cf06421ba407486a303363b2a190c0791276448c3e985d501d2178c0cd807905de010424a8291095e400429843198aa602dc0f241778ad205da10cc21905e10c2e0fd863f05fd0c0e00e808682ef1a8c0bb42cb8a1a0fba15dc35b118106362ac88f6806b063433e88750069079630d830b195d06d60e281d6831b19f40c68413080a35ea0c6cd6d081a3cc20bec2251c5e0f420acc0170d41055e38087c481cb1564465408b8116092415a831081ab086c17c8311091e187410c8810811b1874190408b85620aec0fe40798af20ecc67187d30ec600c60ef886b112d00760be801d00f241dc069803116fe24ec0f28b830ad2022c0468b7d01aa1fbc7d98158811b448c0c2907701ca02348d4408b82fa01e40188b7f003a3dcc5a7839b03ca2e1c31f907701a62a7c04590e50f023ecc408403183ca05f401884a505960ddc29481b50ec600741cb82b5224641dc07280d300f224ec0c2808d002e055c31f830316ca063455788ed0d310c0e1cb82b50632152c181868112022d8218cc39710a2469c5554303872e08444288195152d00c616581b5127600c40abcb5f17662ebc1088bac806305f449d8079002e41dc07291230a5200c40c2808d059606d4069801d03361c340fc830317722abc0ab8baa860720ac5ae8ba904222e9a165c51302f906d67b9817c831b05f4294876300f206d20bec17d19c604620bec00f0fa606a4165818d02f90b2e00781a9070a1f4c169839b0d8a0a4415a82cb01b609042018811109e3ef43b783030af2228c07142cb85221f4c13f8763036b24ec0ca8016831b448c0b7907701a60e94169839b10a2036c1c483bf065606347d7812a831b154c16287c117ea213c16587970a1e0c5435182aa82b32e1c6578b7c81170ad41588a9e80f3327443b8318803b14a400e80790a262be203cc01d0a52079457f852902b21c0403c801d1ee62ba41088ada80f3007449d852915f50076891818520ee0394046893b10c60d9403c801d094a108409d401d8a5206d400e83f5160901e61b2912302de41dc069893b0a5206d403c89270a26034400e8b05160618f424785690116063203cc3650a52448c0f2893b00f23dcc3808513076e123c5768adf161a2c441088b0a876f3dcc29483b715e22c1457184a50662066c78743b7830a218c7b98529076e129421081971b7a06b470c43b795ba2c24575821116050d960f2852906ca0edc2898b16876f0d9424b8429224614a40f2893b00f23dcc2b9861b02b20edc1dd851316260fd458543bb8b123d721dbc3b310da1a942ea8fab0bc618c21b2c529127641dc069912302de125c0f283b70c360f6c7b981590e020eec5788aed0d0212d420f83648777186c2a48cc110ae1f9c8d18adf04222c321dbcb1b10a62c421ccc253001e09b21c9c1c305410e0e0e1824e869b20441114235849e18740eb421f9f6a0bc20d8c6ff02b506260d68e2a82db164c48a4165846a087c501411f8d02094a074c0e902071f4c41340e98666062441380b3a24624ec0c280b3023e232405e86910a2902ce16780b30ec630bc1778103049224ec15480af059e1a8c83b90e100820bbc0b681fd017a18fc1c7855f1b6e1d2c6da40b385de448c0c2810301d2047c0b282ef2246061408180e9023e025c05940e985de0a540668249015e0e041d981a703fa06c40b6814507360e3c1b782c30c3e301407440b385de24ec15482950aa2040c0668249015e0e04351907701a6448c0b783b3034e02cc0fe81b102da05141cd8241071e0dbc16183830c7a0d3470087830a42149459a43838766069c2fd829504920bbc2ea887b18ea187c66740b3852a24ec1549123030a05bc081811f1192318402080b30cf61a441ec856909160acc26f88051fc10626198818906390dee007870486eb075c0e2829883f302fc0fc437389462134329865b1f290dae010837923590d962a483d6804300843d3400f8042003a1aac021168d0ce60108696866700845ff4329804218e2192c02112110c7e0108968863b00844e243138042269a188c02115010bfe0108a1a85f3008458e42f780422f0a177c02113a50bb60108bbc85cf00844f242e380422b9216ac02116490b4e0108b62859f00845ac42cd80422dea165c02117690b260108b72856700845cd42af80422b0a155c021176d0aa60108b9e854b00845e642a3804228e2150c02114590a760108a46853700844c0429980422e8a14ac02117190a460108b84851700845484285804226da13dc021169109e60108b3084e700845a6426d8042265a12bc0211535)))) (q (q (q (ReplayFast.packedGroup 6 0x25c2b98f73027a178c43583d2827b00a41d781350ae6245c7b985d5027a21ac4a54155857e1a82014c8d3198e15cc10190410aae0ebc28c8135122e3dcc093811b0242082c74580970336065c0e383d3047a00a42f185c50b1205520e3c1f5008e33d467980d50772071c3594029875e069c11983d3047a0a5c2cb844917b20744014415582aa357435a8d8a841703fc094827d09c9080e07f80cd0ae60ebc28c8199095604720c5c087171105c6220842682c3062c4bd4093812604ac73140938126397c0b08d2d040605c4044822b0f4639720b8c171040705846968203013212ba101c1611a5a08c40b08d2d0126397c044822b1cba43ec73287291c0e082c72d82fb05be143c13d80d503ed05860b080890126397c1358e5d220236ac39481ad1c0d05c62c48e6882c3024c1378e5e829700241f740938126089473340939d0a34b484e8e2d0bda024c11390ef1ca63974017873f1bc204242824093a21208ca041d009112604e2008c315076a00440b081ef068e026411e808307a5004605d851301763dcc0e583b5002226fc4f182110405004618a912320ee061423d80110b9a024a05dc171076a052c03080bb0045052e1da86cb029505c618a83b505ee01740b88060862b0c540e5898e862b071403c8a0286271a7409586ba861703540958f5a85df144400b41e38a9e078a0d4c2ef035225f2177c1c305dd05860ec81cb02c10c1e0e181c518b101f603e80188607072c52042ef8396290a05ec0e301790b8e8ba8fef0515007620d801c85a7105400e42b987ba0072156c48500390aae250801c8537104c00e429188220072142c40f003909be206801c84db102c00e426b88120072133c407003908ae202801c8447105c00e41bb868e06ea0fcc2231149024e04981f8802f0ed400b42218562228202fc05f072d087600c89d48417171c84b40e581ca038a103c5a901c5036e06d8c70839304a48c580c4838309e41678ccd0565036606c81508363050c01a4123824637dc0848d848247048c68341a9838a273a0c5c1c5139905860e18a3e81ef16ec29e40b189220072038c0ff00e2007405880ff019a18dc19c84b10942371a052c373109a0eec426864f0caa3bda02ec099001e0edc1c891a5001e03dc25283b7072216242c086e50c26189400080a500ba14f2052c447084e0294099405d801e03dc2c483b707221b9426c866f0416072402e8724825717fc00e40f79002003a04dc09b003903be24b801c81c7003c03840db876e156403840d587ea0072068c0d505f102ce37f8272814715cc435409b86ca20546ac840d1e0100d601a801c80e30e3c04d80b306760eac15c91db0316028c03880ef01ed02ce04d80d100c2072c05940d18362018204dcbeb104d021e1ed801c80f70bfc156800f03ae07ec185884b00ef123c00ec01d02c201dc5c383850522021c891816f0fa624ec0e08b830d46144c5c08d1f096a213c3f984f50ad22dfa03bc161003a0a442b886fd0ab2229c03b8b7d010e038c2c5912301a244cc069860b090605bc31e869d0a0e2dfc29e8b83083e15a4259847d234213d203bc161003a0a442898161003a2dfc14886fd00ee2a7c2ac8571170222042c589c900f6120c05785a90ed21be4594869d0c7a15f43a280870136327c2bb80d302de2aa45c140c9840e304a00ec4e50dfe06a40438701070a06bc10e81c101b60074155861d102201844278857015e0af43cb877904ce0d441a988e9224604ac0b780c881b745d406d41a98e0206a20b0c087003a05840438f73038224ec1da8129039608844ef82110a26276a110cf7303820ecc2d48513135a03744ed41618606072c0b0421d8fa6021a0e0c3030381086e2ab84a50e7907061698fcf169e021c2b983a50dc105fe0e282fe81b3035416b80d903fa005c0e2893b05fd036606a86cb02960c4a06ac0d5062645d418882d701b2070434186cb02330d2408c40d5a2ea0c4406c82e30d9e01e442784e501aa0bfc3cb8575127e087206ccc4305ae036406a411984a2187415e85ca81ab1bfc17c83a71f5e054434186ff05f245d4188881110aa1c5c1d381190bfe1aec7f480d481b3054437f82f9074e15842bc85750dd6086c10e833d22ea0c44367831902fe213c11083130f2a1fcc04c873906ba0c8c08c816f0fca0fd4247813309e6034c06c4223a2ea0e0a0aac1550242048c77641559aaa049c6c64107874e3fea030c061104e0df403088270692018441383a7070a0a6c083831d073a0efc36586c507120e1c1368285069a1874162832f0d06215442d87b10f220c1c2e5410780c2209c19f83c700c2209c14d8107062609b419f815504de088a0aac2b11022213c7de88a10455041e0308c85104d018619a810312be0cd418e893b07821a8c891818502de41dc1d9857905de0e5407481a700c21754899813d0e0a05543da87b90f2e1c5c8dc8315050a0b0c1c7836f020e305c461862082ab0bbc18e839506ee1a648c8831304da252c3984061863a24ec1e086a32246061483b83b30af20bbc1ca80e91f56178c0aa82230e0a100c068826d0be21a1c358866d00c220641424155863a24ec1e086a3224606140b7907707660bbc1ca81a702aa1ed43dc87970e2e46e418a828505860e3c1b780a3182e2f9c135415587660bbc18e839506ee069c34c91910626) (ReplayFast.packedGroup 6 0x28e63d8501044a1cfc11380870176028c1d880cd0ded040611885c70202162410141018462171c257820301b7003c066c3490e09028e007815f0961021e2c482250399004e01e8429044e08c400c85c90b8612ac044808704a20814455803f0eba03ec066810101b603243a083b103e602ec00980a32189036e2ca859301b504062ca85931a9609ac76d80db98f640fc65384fc819b0064118803d010e063445584290956164c2aa8013207e042c214803d095617142e382310b2622ac009903f02ca172400c808904a200fc3ae80fb044e170c064874103e60e3405d90a90e220552064c0c91af234fc8858d88819309ac17a85eb1d4d021e2e484290956021c2e185c50b26032419a8431085212ac4a28101019a036a085cd4b04d63b6a080cde3207e2f9408040c99dce361c0ef8c7b1bc640fc2868df917ca042c0898992807b0d1c2e180190462086c064803d00f2003c0ef861b03ae07141a4829881931444064403d8462164c01e421b8852032428884a6819303242e285c3066a003a0efcf5d04d6361a06dccf704d636f2064c34901b603fc11880190b92171c2e185c50b26165c1a08c7b0d62032430d80170439032607f819b0342032407a8e21011210f40b240f58b12023a06dc4290032170c3828a3300f203fc30d81b504390326693826b1c8903163418358811f0f440e68740811b3a041358d38807b378c09c4019890617242e385c30b8a0064365803d011a14ac237845f05a202ac0478553018a000c17888590e360cdc0a98c1301920d1c17d40c986aa026415b8f50818b01dc30e824c811f172401e85930b86171c03b8019011a0b44062848301921874551859511de023c64b81c51409032624188ef01320c0a062c03d04360232047c6590c960c72046c0190d9603bc2e180c5011e0a5404f87050119023e01e84830b8e170c047809902720c0c2888898811f031401e801900ee03bc2e185c50c3a03245c4808f05dd032618a8aa0818f31bc7d740c580ee03bc74582ec807b01dc07782ab13c20aac030801900ee120c2e385c30b8a164c835841d007a27341bc80610d96144c28887c713d2031434080f502ca077c4bd403d8556120c36f8060803301dc15585c5003200f4030870313dd00f6077803d018e003c17b40c7807a006403b80ef0b8a1c0c5df403d803201dc10d803c803301dc155801900c200f60078242803301dc07782ab0906171c2e185c50b260064188852b08de41ac22f853b084a27bc19380db018e31dc06489b1007a40fc4f4868502c90c462e185c5066a279a00cc07701de120c2e385c30b8a00648578310803300642e385c30dfa02642c9848311de01dc19d874119c60714533433b860619643258ed50536354200cc5c30b8a006419ac6fd215d0c7676a822b1dbd0c465df852b11010c0e181822b04de35ba181cf33053635f217cc26b1ed90bd6135829b1ebd039634880e485bf09ac72142bd857a08ac1378d76857b360c14d8f3882cb05947b08d8b04d63d0215bc29b1b350ab67be829b1b210a5e14882d31b0d07ee3a09078838f367c7ba826b1ea9029e053853c837703547ba416981122f5401d8d6a82cb059479a826f1ae5059614d81c6826f07140b241039eba1f3c7254043a30a010c09d40df84d6359a06cc0d905f101ee09b810300c21f4c007807b01be0dd40e2802303f620ac17f413781be040c030800f026d040e0e580de80f7040c06f800f00f604de42f8025002d01ee00780df00f6030c42f81bb002d01ee06f87d3038a01ec00f40df8206003c06f885f026e045a06fc02502d201043e9829d03fa0e7c007829901be0a5c4288248852f030c0dd41698fa60a740fe88f1055215ac00782990aa60e1436282950082037c20f80f5056605a414b838d126a19ec3e6884f0ea21e543d7817509da0ab423c4297801e0a6447882a90fa60a7414a8041083e07f406f856b0492292c4278795055a035423c427b801e0a64657884f0f2a16cc020424b82561b02105c00f00c10216042801683f707140fd42039db23b8c1358d5683eb363c1358f64831704ac635412780f2018208ec12b1de9046e40b893e81770d6c88a409f81760a5203acc0b225d01ae7d7838706c631bc17a81690195011601482bd03f100ae015804522ea00a415e8382808b3a2c015c02901fe046c09a85110252048409381f5040601146c3864d1b1200ac0c54045823a027c1fb820b006a459403a804500d608da105c0ff025222640c5c18b1af1080e08d81350a2207d42c48029024203fc094813d112603546c141f5824e043c0908d050b1234320e8cd75045636020b8cf431ec609ac6c640a1814205c20e3cd7f0456362a0d8c5e32001065e11d823d22ca06c209ac0291149046e01480ff104e046c09a80ff0a2204a4014818b1956043c2c48df4826b046c07f8511025202440149041021e049c0c58df28237144409a80910052049c08d80ff025241048628dbd0317035409ec1c3060504d601480910a2614443b680ff0b0a16242c083b10ed2410c805909b0b5502e60c58b90805302e47b980290ec600c61d98573006102e601480b922ea0afc15b81fc817300a405c40d181a2054205cc2b7057a0c42014c029057a0afc0289175035e23a4105828b23a60d741c580b904a6092c12b4029875e15dc014813503e2)) (q (ReplayFast.packedGroup 6 0x3b5c73b805b03a900b6030800f1e1a35647358ebf0e0a00b40f4864d04b60ed43b08f090f160332046c00f002617242e385c50d6a023412980a305ba096c1738203018e1c12051c0931cf639e43268e74811b004c2e485c50c3a1a0c340824711aa0a2a01cc5b10b8a171c2e48013013a129c21480792212007403085c305a2003c2fe80390e0a031c1d383bf06ba0b9c05180c50176023406482b10c3a0344106832f0599032634183988177096c05d84c3065e14541758256818b018400780c904b60e6481b80c4819334bc1358e6c8177323466440a38126028c16e8d4504d63b02051cee104d6354a04ec0792212007400985c90b8e17142c4809d014600e6884820300aa193405d803904d63ddc14f87408177359c69d8da30772096c664874121f21d82051c2031cf635dc0ea805b1e7102762c485c32212171c0e340878b8617147b8814704d6366a039c02d22ba064c3b24055813a369201cc02f04d637d478c8e8322ba1d7c459401d8b8e021c00e803900aa01cc8848203021e40d2039cd43021237aa02ac039003a021c1148e9f021e37aa00ec0ff095e162404385c70b86007411480551d3d007605185931bc6021c00e8ea904d6350a00ec0ff095e170c2e384ab0aae164c6f18073003a00a410140a38b26378c04385c700723a941148203024235da043c0ff095e1624043409d9eb209ac7bc408781fe12bc2e182010b8e32b40438031813a12bc255855700d200c400e409d811e144400985e306861d040cc8bfc810f080403cc0130b261eaa02ac0ff095e12ac2ab80690052007201ec1c3142100e607f852e803b43148218462802702ec051810f003a032484e85c30026063411385c90b8a38dc75c8e57006e0684706401d8b8a170c2e4823101920634009909d020616c400e802f007208247274039831a16c42e285c30b9208c40648013213a040c05d80a3003a00bc01c83e50f8603ec14385e5040900e60c684c90b6217142e185c904620324009909d020602ec051801d005e00f401c81a11c1500f604e8764807300bc2d8851e803b34d46938d9b0076089400281db0ed6200c824851f07c9004e05d80a3021e007402a81d5019202ec00985c900721624043864d0e823a6201cc18d003a00bc064909d0176028c08782270b9200e472c8e310a0a089474d40398176028c08781de803b032484e80bb0146043c00982310b92170c00e8d3b1a3a162425381b700c20b440078079046900762fe80c907e6006400e87df108a1f6c7d9909d017606340098231065633243ae80fb007a162401c8d2903b61b0201ec18d017633243b287c904b600ec051810f0b92170c2d88061001e00f41f284c306920d1c04f82d1039d028e0c681f3005e0734064873f044e170c0518de9213a376c104c505040b089400240a3831a07cc01781cd01921cfc05d82270b92028c6ef8cc9213a1d9417e8dd6814702ec32680c9213a07cc0c680130e7e02ec2e485c30b8a089405187411bca3774702825b041107ce0c680c90e7e02ec11885c90b8617146808d091a1633243b287c9020616f40d08cfe839b004c064873f017608c407f852f2069063605d81cd024206320f6ce710cb906360c680130b12077e06d806083ab00b48c481e8839b004c06480bb0462171c2e185c51ade19340e68d70831b063400980c90176171c2e185c50c9a3d5c0e6c0a30e8106362e385c31ea9033606682c0819300cc0c68012806700cc11885c71aee3ce42e185c7006603247aa419388022ae2064c0330b92171c73d85c70176004c01980c9005a07a43ae80fb03a617ac13f87411ead0326113818d1d4900ce0098227006609ac064818d1d510326019826b002602ec2e485c3031a016401781d5019106362c480db095d03267418cc91ee900e61188227002616246a14033834202ec11382310b92170c2e280c9007200cc0468d7f1a82366c0f490b50eba03ec0e9911304fe1d046d040c99a2a34446878d1900ce00ec0f4875d01f6074c889827f0e82346a019c0330992004c05d82310b92170c6988d7d05c2096c06481ec8067132401c80bb044e08c42e485b102060f943e187cb01f61c4c0198d2b00ce074c889827f0e8234da081c013019310a401e84aa802702ec1138231003217242e385c3011205a4081815f03d21d7407d80c90b8e006411882270176172404481a1020617140b281690b86057c0f4875d01f6064c3b287c904d6386426485bd031a011400941939ad63a8c79785eb03a6033479f41038342172400c8089017608c42e385c5213a040c6b58f411c2e3904015834a82070fcc0d085c9003202242e185c50b26064c7c48103006e38820c9c019044e42740c981cd0b9208c42e38169011202ec0f481d58eca10048474013807a004c03041cd80b2015c71a41938342172400c8231011217146c58d17006e34920c6c5c90032022405d82310b8e05a42e1815f03d21d943e485b100260f920afc1df1e790556751826b1d4d044e17a8f3e819335ac6bc8d3f019204060e980cd84fe1d0205dc227046200642e485c70b8617142d8809301763b447758e9d1a96042c84e8e391dce3b440ea82251dda19a42f2820903b6185c0c94037899200da05dc5c30b8a040463d82250a02028c3a080bb0b1212bc00783bc817717142e1810101461d0411288cf18f5) (ReplayFast.packedGroup 6 0xe44167839b00e20b140d3827f05ae091409a80ff092a035c31f801b0166198430986e70ce2306411f82931c021e1c29385210db102ce3e981cb01fe03a40ad82cf073601c4162882f0f2e03fc0b3912308e609f2058c1cb059e01c415980dd02ce0aa2038c1cb01fe031c05e80c701661b2c07f917500e2070c070827f201a093c1d2876701c6184c05888570f9a19ec83b88c9023e4384230824681631c64063917503860384059900d049e056c07f81af04fa093406b863f0161038e063917503860384059900d049e1f4c12b839b02b603fc0d7827d074a069c13f8385008a0e1c36282f1109e215c7de8797106641dc891814506de034c0b782c30d460c5c3b782890cc2125412640e1868a23a463682fe818f02cc36581cb04f201148ba828b05ce0e4c8068811015e054442b877903ee099424a81e1043e1cc42fe80970d2502ce0e580b301c60a6447480b68167072c0ad80b304f1006e0c2801a8147075c3e982cc809708cc11d804b23c5027628887d30f8a028c10b809c80af0d04007805681470cfc03d409d86f6209a040c03500b3050c11e4057806e03b43004037801e4002008c037135e00444e591d900c100461da801103b100de0088979006e07144e5403780c200dc28989e2806f018401b89bf2382279c1bf8d1f10aa1ff445c8157078100de030851101ba0f02008c0110102272a008c061006e0ecc0308057131e0f2c4f3912302de00444d7857703923fbc40b91b880230ecc0308057131e0f2c4f38577002202740e440578766015c4d7820700b1004607289e700b2020400889ca813b08444f1408180c2053402c898f076615dc7b989bf03920e248ec80a30a2626bc19580e713c5016603083b30aee3dcc4df81c900b2272c8ec8513135e03744f1405980c2279c7b989bf072a0cc4201405780ae018402c89e708060cb401b4059829a018202bc061072a00de7b989be8067012409d402b9b0600ac7b282bd04463db42e390ef200217a41e8402b8a26360c2c0803700563ce40c080c7022a370a015c2d3005e00cc7b68f19001e40043008f7b0bde3aa402c91490ee21004040802b1dc500de2c08d83006e015c79c82d3019a3db202bc3c50b0222042c285130a2211ac219809d02b23de201bcee301fe144c6c1819b1c8e015c0198f390896050c7ba81d51d0500ce0d08e1d0336391c28982d31eda08b47418033068e00dc30091e11ef1031e0958f6d0302112c0a18e831b863dd412f80c70576414c37c40cd81be003c1d8900103f61bca063c061018e14441e040c7818e262c03080cd23b2261a06fc00f1245031e3998061018e26647b989890422037a063c0c7130e07144b783b3040d031e066898b00c2031c4c480dd01bd033603080cd13323fbc42a87fd1172037e2898992819b462c03040c780c23dcc39940c582fe07f205dcee304ce3b6202ac63b06aa0152053cf1901be3c32051c7010f490276289870c811b029c07b40879e9a0be46cb40738d02260a035c30302bd019e6a38d4904ce353202fc321049100ee2f48039801e1802018c45501c1009e87e837a80333d5c7bb826b1b45004e326803e801f006400785c7004e442411485c302be00fc01c801302e21ba4326802982263622009c019001e17142e38027221208a40b280130d6a0072013c0390b92006400780890026171c2e185c50b26009c78e8f3d1f123ab401d915d0eba03ec01483ff1bc6361c6fc914900be1ba400240298026006400785c3004e3c742e28f890b9202242e38f3d007645743ae80fb1d5a3d7403381d300e6444c03540278072003c00980190b8a00a401386e91d863bac35a8eec804f00a42e48019001e022400985c70b8a164c2d8803107fe378c84e8169004e021c02f8df11bf633146ec40879d423ac4112809c80bf017c6c48f1f229208947c740278ed641240f587710802021c7908ea11e3e37c471d8605051a009c1128f22810f0b746c588b31bf900c62e480190112004c2e385c30b8a021c3b5904900623b42043c013003201ca03cc1551a7d01ce7618e9d1db6019c3a18e09218238e41808eed0a0e178a014c0390b92006400780890026171c2e185c50b2616c412d823307fe01cc3ae80fb010e03fc03c808d04fe0a0401480f8811b096c039875d01f6023203cc59307fe1d04374827f00f23a84758809d8d6a3aca043c5b10b8a170c2e380190026003c2e4808904b601cc3b0878b0eba03ec2c9823307fe00e432680871ebe3abc78f874303323932046c64d1ebe074c75740878e821ba413f82c100f20ee4750407983a63d8c78786b51ec101ce01881e719323c0a01cc5c90032003c04480130b8e170c2e28593007208cc1ff8f8d1e8a3ad47778f6500621d7432680fb02023e42035c27f0e823e1a01cc019001e171c1149109007100fe0858ed0807307d47a24031807600fc088915d1dd6096c7c4401d9e063c3c1358d5c801f007400782290072018403585c70b8615c4018406b803a00e42c4806080730264007402d81320182007c01d002617242e385c30b6201e4884809d00c2129c0078429005a071c043806b098600e46b08f1304d63c1a01cc073191e00e2039ce7f1a6a09ac739406b8e0a01ac1aa40399e6601cc6b7402d803a027403085c30b92129c16880792212004c2e385c5007200b40468f351ae6))) (q (q (ReplayFast.packedGroup 6 0x36341488d9480430b4c14d8f82803f3d2c6ba82231e85004615580ef0021006e2f98017a07e01bc0544005802e440c0288017003645d4105801f07920014129824f04ae0a2c17182c5065e213c5fa8797048e24fc28782ae800b005c00f8021003601841e482d500a20a8410582731022213c42b877910aa1c5c3a886c5073a45d417383810746001404c8349004e474c107823d06be078402781f70ada008c3b7812b1022215c4198005003601841e78077006a199410c82550c7a477467c8dbf04d636ea011c01b00c20e741a9826901562034069812b03720c1418686c080430e0400b801f003601841e4805122ea0014105802105460c94166855310221874341884f10aa21643a887910e3602641a4823d03c208e42b6802303660ba405580b5015a0d3c163880d01a604ac0dc816f037e06941798d928047006c03080050692026411e820b059a1a0c8ba805102a605740d282c90a1e018c095871d06363e5a010c017003e008c010835f23a5008e002801b00c20d242624021802e45d4027801b065e007c1d18061000a02641a48027041e04ac7828d5f079e09ac788401f80a2005c00d8061000a082c068801f01320d24013823d040207841d383bf06e2008412082b107be075c1668273058a0cbc640872e804345d400d820b04a6095c14582e3058a03241978910803f005c00d873906ba082c04e83a1067e03440289175003e094c127828b05c6032442788550ea21c5c010816f02ea0932010c3130645007e00b917500360184002833f013208f402781e1004e0854100873906e2014410583df04820ac40eb831f054a0e7c2b5801f06720084069828f0f021e1c3bb875704c206e405a80ad02f205cc27d8de300cd0086109801b00c2026409981050a29007e028801b0416075c158824103c2098c3ba8fbd0442090a00bc07b0096014400f8333002e008409f805106520ccc00d820b08060dd2010c01b0416087428781c0802f007c028801b00c2005c0108023053a0b3c13c82a90236204200fc053003e0094002801b00c202641a38452803f00b401080231022007c42a82cf05521c5c351824a805b006c030837b00a60014028832b0132114c11d802f22ca00b401080230662204430e829d00820aa4427839d0ada0c640bd8751052a06e406983d50375014e00d806106f60014045811c809701ec028801b0416012c029832900aa03640da82b50aa60f340b1405580f6006c030804b00a6005c2ba837b07621bdc34e805104160dd42a98051038a16dc150405380960ccc00d80510416087414e82cf04f207047f7884f0f2e24fc28782a88097006c030800503b900b602882a3038a0b3a013c0050036018404c88b6800b00142f78038803f01441948403003d009600d806106f600ba002c005003600b2010c051003d00160258025000a0cac02880210116008c00f8553018a0d041a3861d06d60904167809504f1008e028801b04160dd2010c0510036082c1ba800500a6009419580210c26008c028829d03fa170c00d8061032a045c13d90d9107214d414a40238aa601441b582b501890086195801b00c2008411682d08043014401380210046031415a81e2804f014400d806103fa0a7413d8294804b0014028801b00c2082c012800f045a009c1688277134602ac1c48053005e0dd4011808503ca0102013c0510036082c013804b06e9014e00d837b00c1012e1a48004804f001400d8061004e036c028824f001e0cac2fe801b06820d1c12b828b019200bc15786a3127e1e8435e402f8762014a013c005045a003c012861d004e3bf474b82591ba6006c03086010bd217b4153812d00e1009e00d806101b60012012c5c3004e06743004005800a170c012802f004f006c105816d004d00be012819d0f55009e00d820b0de2053a012c0250036018411980050b86009c13891bf03e204ec0998c7f0e7e006c030837b0c0200dc05385e920ba0cca013c0250036082c11981e100a20dd400f83df0189009600d80050416041c0b687aa800b08cc00d80610b9200bc00280c30322009430080370bd21bd2012c01b00c2030c01340058096440c00d806106f6012c0f0803700a2006c030820b06ea007c1ef861d018a3ca475e8357000a009418482ce809700bc2e480510036018402781ff0096002c00480c10266411407e8871013e006c105806106f63ffc5ee8054813f0e8c06f402f8b92006c030809f005e0e9c1df838703fe129c0c1402f813e17f400d820b067201841bd8ebd1dfa367c1ab821d052a09242a78a4b10ae1f9c419804100360ea4244802f03d9027e1288107013e006c030837b00a2082c8df807b06663ca430d8374812b0e1436280f080e3367c7c6826f1ee9017e8978033812a00ca028c01b024d01161158d228037006c0ad86ff0386006c02287d3060245d4051805f049d011600d815b0dfe006c022807102b603fc02880af00be0b3412180b7065e12540d7827d0d4615e40d781a7074e0d246018ec31b5e3b2c1af84ad089e11043ea88490bc6231431a405f815e006c022807105ae154c408861d10ae21643bc871b04ca0cdc16d82e10231014600d815b22ea01c407f825304ae09340fc832f035e448c13e816f02ed006e0e580ff003607f40288826803703fc41383b3039601040ad87050fa602c42ae81cb00be) (ReplayFast.packedGroup 6 0xaa009c0992246004c00d805500c201040378031025240240128039012e02442cf8c370042410c84d88f28043026402a900900260104891801b02520094114803b0bfa0a9c04e807700420a0401e40258036007e05680770139004e04c80552012448c02a801b0252004c0958f6d003b00dc01d80848037013c272401381aa0272004c055002a0022005c00b1c820b7c692400b801609bc14d8e3e80230ff401a400b808a3482004cc7b1d76007a003c00100aa001c04f806100be004400481b100720264009800b0d6a05940388c4c803300040cb4017800200cc1f74011801200040038057001e02640c7818707a604ec09c804705c9001e0088061000200cc8dd80068023002404c8055000200d48b2823a8013018400080090086068c02a806500c2002401c802d000d002600081a30276030c02a800907ee0194000803900e205b2004c001034604ec0608061002244bc00440118346000c0008055010619640084013802608ac14d8d5a802735641378f0080230044115829b1a9100466a3826f1d9d002600186550cb200040528d4d053609bc7698edd001238ba003c0990002001c052813909ce00d40a18237002208f2004c00100110046000834122dd002609c804309ce0092003c099000200ec01c85ed00be004a001c0070012005c0358061225e0124026800305b209bc6e081ad1c35000e0048017000e01ac001806100bd000e00b800700d6002439480030022367c03780191a3206b467d4019809201d2008c0070022361a004c007002e00246be8d8704da3642004c009044609bc7b340099efa0a147ae4007802e000400c8009000e12ac001801d00361134013812b1ecd009e14281ad1b950076017806722ae0134271843f07da14f42cb814900aa130200dce25050a386a004c01700121ca40208189220201046e940198082367a00bc01700fa00640208d9f05a601047cd401980fa005c14b82ac802f0054095807d1e8d005602a806100f641042c9814a800f001c7a38d6f050a3cca003c00705a6099c6be400d82e2002e0e8829b04de3cda000c0610001002602081c6800f3d9c1358d908003002401d8001009600b401c8008800301040068efd001a002c025800707d2002400082031dfe3b646dc8ee3025e08c42188def078a11d45c48015045e2ac412f8092802b019c000804b03223eec2eb400d8016012c00383e900120004006864d003237547ab823104ba10c41e28f2b07721c2c550400d8016012c00383e9001200340e38f751eaa04bc1188e03078a0d5c23a80b8801b002c025800707d200240008f6f1e9e373c1358d99025e37fc114822f1d6e179c748400b80120004742873f02650026004800b002a010400d800c802b002c004804b000e0fa40208015013201a46c88f4704d63d9a00ac04100123bd2005c04b005a005c025800707d2007400280010012012c00e8dcd035a067c71340098096001c1f48009003a00b400a80170176194400540158096131c02e91468013002404c804100360012004c0150082002200ac0411f42194477e400d80123e6a005cf5704ce3dda004c0090c92195c77f40099f3a193477a4007804e001c020808f068601542f14007808200bc3a0800701d6012c04780150762009c2cb8001026601b41b4835f06da023427f84c0800f185402080070076001401d80410002067c0958dcd035a389a003c0270002012c1f5800b00121424003800d005e14f2006c04b07d600342cb84c109fe025200dc0010035005e00b800180ce00bc00080a10b3a01ec000804101421674098805300720012000c00100820332034c657010d0006000805302620104034859f00f60012034c05500c201040298131098200548208005800a01a413382851aed00ae06a8004800314f400086130a7a00041b08367034e012c02083c30dca01fc05f802a80ff018429e836106da06ac02580cf04ea0104372836106ce01041e1805503de056431d8cea80a7012c23891850d3e01241fb859500a6028403384d70a7a0d841b6814104ea0492034cd9704d63d32009c33b005201ac19d8012803b00740208061033217341fe80a680cb020c01a401d815601040518011015201a403f85c3200200ec0b580390bde094443680650dae1b740578171005201e40b286b5003a08b401f8ce702d216fc04440af8d3e3f1c1fb904f021901fe01a80610b9901a6054807f014601a40cf80110082062a034c06902d600e4117886d00fe1b7482785de814f029c01a40a9808202ac051801100de06f402a827d0152013c056c30b013902a602080a7815200e2051c0a3015601040538099006902ae020805507f602a6038886c807b00f44b881c5133900f615f803c814f00cc7e340a3805a00e204fcffd113204e204ec13d02c101f62f6803880e70c1c03981a8805704dc03e40058056001204ac0f50009023e0478004811705f4002408587a2001203dc7c7000901c6400800480df160c00240678b020012030c51300090156288800480a7155400240518dfa0012027c7010009012e25280048083162400240318b0e0012017c585000900b663a805d10d9009e2b88004804700142b88022804b00142b784a50276030409c80350596115c22285930b2a0294079803080470ec406f40219bda3b6c772847500763ba200fc01f0042)) (q (ReplayFast.packedGroup 3 0x8c8918051008231340018007002e00fc005800d00f20594014830f05062b843408ae68007004c0308055003604a407c809d00ee03547b08df31af2042403940018006000400991230041000e0958003000e448c004400380aa000c11280830dde0022001c01b00aa000c0948f5b00c200547c184ef1c9206640cd8080802b000c03080550026002401a87d30286178c891819b07a5000e7ad806101fe3b940098d85006a04ec02d814307ee02240ea8002802706640094009803601840d48055025204ac04e801f00ee40248b28893002a0ff40048e491b0a3aac0918f3b05721412010c04100360154094809d0116) (q (ReplayFast.packedGroup 2 0x184009819b00b2001e00080030082004c0cd8061000e00dc03e80cb001a026c35a8164800f0004001804100260042002c003008201bc000819b0026018402a87d3075a037c00c8008800700040cd801300c2007402c801d0006004c002400387fa000600080390bde01f400780370076015c0098061003a) (ReplayFast.packedGroup 1 0x2014400140018002018402a8005000e002401d8037225e175403140098002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30897 : (runProg 6 (evenMask 217) (s30897,get4 s30897 0) p30897).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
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
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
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
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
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
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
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
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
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
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6667 := (m.poolC false [51, 58] [60] 0 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h56 h60 h64 h76 h78 h80 h84 h88 h100 h103 h108 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s30897 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3715,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z936,(R Z5212 u100 100),Z936,Z936⟩,⟨(R Z1815 u100 100),Z6050,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z7165,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z4024,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1154,Z5426,Z1154,Z1154⟩,⟨Z2003,(R Z6451 u88 88),Z2003,Z2003⟩,⟨(R u60 Z2958 60),Z7536,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z354,Z4463,Z354,Z354⟩,⟨Z1360,(R Z5551 u103 103),Z1360,Z1360⟩,⟨(R u108 Z2220 108),Z6734,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u127 Z3300 127),Z7688,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z536 u12 12),Z4779,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5710 u100 100),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u108 Z2466 108),Z6854,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3538,Z7805,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3761,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1018 84),Z5236,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u45 Z1886 45),Z6126,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2754,Z7267,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z227 65),(R Z4215 u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1194,Z5455,Z1194,Z1194⟩,⟨(R u56 Z2049 56),(R Z6530 u64 64),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u60 Z3003 60),Z7580,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u16 Z370 16),Z4533,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1408,(R Z5588 u100 100),Z1408,Z1408⟩,⟨(R u45 Z2304 45),Z6769,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3351,Z7709,Z3351,Z3351⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z4817,(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨(R u93 Z1580 93),Z5741,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2513 113),Z6878,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3579,(R Z7845 u64 64),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3860,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 Z1044 29),(R Z5260 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1954,Z6214,Z1954,Z1954⟩,⟨Z2803,Z7354,Z2803,Z2803⟩⟩,⟨⟨Z286,Z4314,Z286,Z286⟩,⟨(R Z1222 u20 20),Z5489,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2133,Z6606,Z2133,Z2133⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z7634 u88 88),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4590 u103 103),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u84 (R u76 Z1447 76) 84),(R Z5627 u103 103),(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨(R u45 Z2330 45),Z6815,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3422,Z7745,Z3422,Z3422⟩⟩,⟨⟨(R Z774 u80 80),Z4842,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1655 u80 80),Z5802,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2532 49),Z7004,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3983,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1116,(R Z5285 u103 103),Z1116,Z1116⟩,⟨Z1974,Z6378,Z1974,Z1974⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7504 u88 88),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z321,(R Z4382 u100 100),Z321,Z321⟩,⟨Z1327,Z5525,Z1327,Z1327⟩,⟨(R u108 Z2176 108),(R Z6687 u64 64),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z3206 u125 125),(R Z7657 u88 88),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨(R u76 Z488 76),Z4667,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1487 93),(R Z5666 u100 100),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2382,Z6834,Z2382,Z2382⟩,⟨Z3491,Z7773,Z3491,Z3491⟩⟩,⟨⟨Z883,(R Z4868 u103 103),Z883,Z883⟩,⟨Z1735,(R Z5982 u88 88),Z1735,Z1735⟩,⟨(R u49 Z2588 49),(R Z7083 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3721,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z960 u20 20),Z5216,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1822,Z6062,Z1822,Z1822⟩,⟨(R u113 Z2713 113),Z7207,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z4032,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1161,Z5434,Z1161,Z1161⟩,⟨(R u56 Z2033 56),(R Z6470 u88 88),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z2978,Z7542,Z2978,Z2978⟩⟩,⟨⟨(R u16 Z358 16),Z4493,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1369,Z5557,Z1369,Z1369⟩,⟨Z2235,Z6743,Z2235,Z2235⟩,⟨Z3318,Z7693,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z543 76),Z4801,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1528 93),(R Z5717 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u108 Z2478 108),Z6859,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3543,Z7809,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3767,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1025 84),Z5240,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1924,Z6146,Z1924,Z1924⟩,⟨Z2777,Z7285,Z2777,Z2777⟩⟩,⟨⟨Z244,Z4220,Z244,Z244⟩,⟨(R Z1198 u88 88),(R Z5464 u100 100),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R Z2078 u100 100) u103 103),Z6546,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u127 Z3038 127),(R Z7604 u64 64),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z376,Z4546,Z376,Z376⟩,⟨Z1412,(R Z5598 u100 100),Z1412,Z1412⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6778 u64 64),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3357,(R Z7726 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4824,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1590 93),(R Z5755 u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2517 113),Z6893,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3864,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1077 93),Z5266,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1961,Z6254,Z1961,Z1961⟩,⟨(R u56 Z2841 56),Z7371,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z295 u78 78),Z4328,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u93 Z1281 93),Z5509,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2156,(R Z6626 u64 64),Z2156,Z2156⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7640 u88 88),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u65 Z441 65),Z4603,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u84 (R u76 Z1456 76) 84),Z5638,(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨(R u45 Z2334 45),(R Z6820 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3454,Z7756,Z3454,Z3454⟩⟩,⟨⟨(R u16 Z786 16),(R Z4849 u100 100),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5830 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2552 113),(R Z7015 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3992,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1120,Z5292,Z1120,Z1120⟩,⟨Z1984,(R Z6402 u88 88),Z1984,Z1984⟩,⟨(R u49 Z2895 49),(R (R Z7511 u64 64) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z331,(R Z4392 u103 103),Z331,Z331⟩,⟨Z1332,(R Z5532 u100 100),Z1332,Z1332⟩,⟨Z2187,Z6702,Z2187,Z2187⟩,⟨(R u127 Z3242 127),(R Z7663 u88 88),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨(R u76 Z501 76),Z4701,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1493 93),Z5675,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2393 45),Z6839,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3498,Z7784,Z3498,Z3498⟩⟩,⟨⟨(R Z906 u20 20),(R Z4876 u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1759 u100 100),Z5994,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2602 113),Z7102,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3737,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z969 84),Z5224,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1830,Z6082,Z1830,Z1830⟩,⟨(R Z2731 u125 125),(R Z7235 u88 88),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z4194,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1170,Z5438,Z1170,Z1170⟩,⟨Z2037,(R (R Z6490 u64 64) u88 88),Z2037,Z2037⟩,⟨Z2991,Z7557,Z2991,Z2991⟩⟩,⟨⟨(R u16 Z362 16),(R Z4514 u100 100),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1381,(R Z5564 u103 103),Z1381,Z1381⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6751,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3327,Z7699,Z3327,Z3327⟩⟩,⟨⟨(R u76 Z548 76),(R Z4805 u103 103),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1535 93),(R Z5725 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2505 49),Z6869,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3566,(R Z7814 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3827,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1035 84),Z5247,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1943,(R Z6166 u64 64),Z1943,Z1943⟩,⟨(R Z2781 u120 120),(R Z7319 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u14 Z262 14),Z4231,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u56 Z1205 56),(R Z5473 u103 103),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R (R Z2082 u100 100) u120 120),Z6562,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R Z3049 u124 124),Z7609,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z392,(R Z4556 u100 100),Z392,Z392⟩,⟨(R u60 Z1420 60),Z5603,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2317 109),Z6797,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3373,Z7735,Z3373,Z3373⟩⟩,⟨⟨(R u16 (R u14 Z686 14) 16),(R Z4830 u103 103),(R u16 (R u14 Z686 14) 16),(R u16 (R u14 Z686 14) 16)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z5763 u100 100) u103 103),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨Z2522,(R Z6974 u88 88),Z2522,Z2522⟩,Z3596⟩⟩,⟨⟨⟨Z87,Z3874,Z87,Z87⟩,⟨Z1095,(R Z5271 u100 100),Z1095,Z1095⟩,⟨Z1966,Z6274,Z1966,Z1966⟩,⟨(R u56 Z2847 56),Z7390,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4338 u103 103),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u93 Z1293 93),Z5514,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2160 u44 44),Z6666,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R Z3181 u64 64),(R Z7644 u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z455,(R Z4623 u103 103),Z455,Z455⟩,⟨(R u29 Z1474 29),Z5654,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6825 u88 88),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3460,Z7760,Z3460,Z3460⟩⟩,⟨⟨(R u16 Z797 16),Z4853,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5935,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2556 113),Z7029,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4002,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1140,Z5301,Z1140,Z1140⟩,⟨Z1994,Z6418,Z1994,Z1994⟩,⟨(R u113 Z2928 113),Z7523,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z343,Z4426,Z343,Z343⟩,⟨Z1348,Z5536,Z1348,Z1348⟩,⟨(R Z2210 u44 44),(R Z6719 u88 88),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3255 127),(R Z7673 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z524,Z4770,Z524,Z524⟩,⟨Z1500,(R Z5685 u103 103),Z1500,Z1500⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6844,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,⟨Z3505,Z7788,Z3505,Z3505⟩⟩,⟨⟨(R u84 Z921 84),Z4883,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1763,Z6014,Z1763,Z1763⟩,⟨(R u113 Z2612 113),Z7120,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3756,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z979,Z5229,Z979,Z979⟩,⟨(R Z1839 u44 44),Z6106,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u56 Z2747 56),Z7257,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z4210,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1187,Z5448,Z1187,Z1187⟩,⟨(R u56 Z2044 56),Z6510,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R Z2996 u124 124),(R Z7563 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z366,(R Z4523 u103 103),Z366,Z366⟩,⟨Z1396,Z5572,Z1396,Z1396⟩,⟨(R u45 Z2299 45),Z6759,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3335,(R Z7704 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4811,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R u29 Z1556 29),Z5732,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2509 113),Z6874,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3574,Z7835,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3835,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1039 84),Z5253,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1948,Z6194,Z1948,Z1948⟩,⟨Z2785,(R Z7335 u88 88),Z2785,Z2785⟩⟩,⟨⟨Z270,Z4236,Z270,Z270⟩,⟨Z1215,Z5479,Z1215,Z1215⟩,⟨(R u109 Z2115 109),Z6582,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z3067 60),Z7624,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4567 u100 100),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u84 Z1441 84),(R Z5612 u100 100),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2324 109),Z6803,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3385,(R Z7740 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R Z750 u13 13),Z4836,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u16 Z1623 16),(R Z5777 u100 100),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2528 49),(R (R Z6981 u64 64) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3878,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1107,Z5278,Z1107,Z1107⟩,⟨Z1970,Z6362,Z1970,Z1970⟩,⟨(R u56 Z2856 56),(R Z7500 u64 64),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z314,Z4352,Z314,Z314⟩,⟨Z1309,Z5521,Z1309,Z1309⟩,⟨(R u108 Z2165 108),Z6678,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3197,(R (R Z7651 u64 64) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u14 Z476 14),(R Z4643 u103 103),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5658,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2358 109),Z6829,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3467,(R Z7767 u64 64),Z3467,Z3467⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4860 u100 100) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1712,Z5962,Z1712,Z1712⟩,⟨(R u49 Z2576 49),Z7060,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4015,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1145 u88 88),Z5420,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1999,Z6438,Z1999,Z1999⟩,⟨(R Z2942 u125 125),Z7529,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R Z350 u103 103),Z4443,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1356,(R Z5544 u100 100),Z1356,Z1356⟩,⟨(R Z2214 u44 44),Z6725,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7679 u88 88),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨Z530,Z4775,Z530,Z530⟩,⟨(R u29 Z1504 29),Z5696,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6848,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,⟨Z3531,(R Z7795 u64 64),Z3531,Z3531⟩⟩,⟨⟨Z926,Z4896,Z926,Z926⟩,⟨Z1789,Z6030,Z1789,Z1789⟩,⟨(R u113 Z2616 113),Z7147,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3716,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z954,Z5213,Z954,Z954⟩,⟨(R Z1817 u103 103),(R Z6054 u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2681,(R Z7166 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R Z163 u12 12),Z4026,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1155,Z5429,Z1155,Z1155⟩,⟨Z2030,(R Z6454 u88 88),Z2030,Z2030⟩,⟨(R u60 Z2959 60),(R Z7538 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u16 Z355 16),Z4470,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1362,Z5552,Z1362,Z1362⟩,⟨(R u108 Z2223 108),(R Z6736 u88 88),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3306,Z7689,Z3306,Z3306⟩⟩,⟨⟨(R Z537 u12 12),Z4782,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1509 29),(R Z5711 u100 100),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u108 Z2467 108),(R Z6855 u64 64),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3539,Z7806,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1019 84),(R Z5237 u100 100),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u109 Z1905 109),Z6130,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2768,Z7269,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z232 65),(R Z4216 u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1195 u88 88),(R Z5456 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u56 Z2050 56),(R Z6531 u64 64),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u60 Z3009 60),Z7589,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u16 Z371 16),Z4534,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1409,Z5592,Z1409,Z1409⟩,⟨(R u45 Z2306 45),Z6770,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3352,Z7710,Z3352,Z3352⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R Z4818 u103 103),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨(R u93 Z1581 93),Z5745,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2514 113),(R Z6880 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3581,Z7846,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1056 29),Z5261,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1956,Z6218,Z1956,Z1956⟩,⟨(R u127 Z2828 127),Z7362,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z289,Z4316,Z289,Z289⟩,⟨Z1254,Z5494,Z1254,Z1254⟩,⟨Z2136,Z6610,Z2136,Z2136⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z7635 u88 88),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4591 u103 103),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u84 Z1450 84),(R Z5630 u103 103),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2331 45),(R Z6817 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3427,Z7746,Z3427,Z3427⟩⟩,⟨⟨(R u16 (R u14 Z779 14) 16),Z4843,(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5809,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2549 113),(R Z7008 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3984,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1117,(R Z5286 u103 103),Z1117,Z1117⟩,⟨Z1975,Z6382,Z1975,Z1975⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z7506 u88 88),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z323,(R Z4384 u100 100),Z323,Z323⟩,⟨Z1328,Z5526,Z1328,Z1328⟩,⟨(R u108 Z2177 108),Z6690,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3207 u125 125),(R (R Z7659 u64 64) u88 88),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R u76 Z489 76),Z4675,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1489 93),(R Z5667 u100 100),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2383 45),Z6836,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3493,Z7774,Z3493,Z3493⟩⟩,⟨⟨Z901,Z4869,Z901,Z901⟩,⟨Z1736,(R Z5983 u88 88),Z1736,Z1736⟩,⟨(R u49 Z2589 49),Z7087,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z962,Z5217,Z962,Z962⟩,⟨Z1824,Z6066,Z1824,Z1824⟩,⟨(R u113 Z2719 113),Z7210,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z4042,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1165,(R Z5435 u103 103),Z1165,Z1165⟩,⟨Z2034,(R Z6474 u88 88),Z2034,Z2034⟩,⟨Z2979,Z7543,Z2979,Z2979⟩⟩,⟨⟨Z359,Z4495,Z359,Z359⟩,⟨Z1374,(R Z5559 u103 103),Z1374,Z1374⟩,⟨Z2241,Z6745,Z2241,Z2241⟩,⟨Z3319,Z7695,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z544 76),Z4802,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1530 93),Z5719,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2485 u80 80),Z6860,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3547,Z7810,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3774,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1029 84),Z5241,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1931,Z6150,Z1931,Z1931⟩,⟨Z2778,(R Z7286 u64 64),Z2778,Z2778⟩⟩,⟨⟨Z247,(R Z4223 u103 103),Z247,Z247⟩,⟨(R Z1199 u88 88),(R Z5466 u100 100),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),Z6550,(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,⟨(R u127 Z3042 127),Z7606,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z380,Z4547,Z380,Z380⟩,⟨Z1413,(R Z5600 u103 103),Z1413,Z1413⟩,⟨(R u109 Z2313 109),Z6793,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3359,(R Z7729 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4827,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1591 93),(R Z5759 u100 100),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2518 113),(R Z6947 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1082 93),(R Z5268 u100 100),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1962,Z6258,Z1962,Z1962⟩,⟨(R u56 Z2843 56),Z7372,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z296,(R Z4332 u100 100),Z296,Z296⟩,⟨(R u93 Z1286 93),Z5510,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2157 u44 44),Z6654,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3158,(R Z7641 u88 88),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z446 65),Z4604,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1469 29),Z5641,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2335 45),(R Z6821 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3455,Z7757,Z3455,Z3455⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),Z4850,(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5845,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2553 113),Z7022,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3994,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1121,Z5293,Z1121,Z1121⟩,⟨Z1987,Z6406,Z1987,Z1987⟩,⟨Z2916,Z7512,Z2916,Z2916⟩⟩,⟨⟨Z332,Z4403,Z332,Z332⟩,⟨Z1333,Z5533,Z1333,Z1333⟩,⟨Z2189,(R Z6706 u64 64),Z2189,Z2189⟩,⟨(R u127 Z3243 127),(R Z7664 u88 88),(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨Z505,Z4703,Z505,Z505⟩,⟨(R u93 Z1494 93),Z5678,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2395 45),Z6840,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3500,Z7785,Z3500,Z3500⟩⟩,⟨⟨(R Z907 u20 20),(R Z4877 u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1760 u100 100),Z5998,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2603 113),(R Z7106 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3738,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z970 84),(R Z5225 u100 100),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1831,Z6086,Z1831,Z1831⟩,⟨Z2734,(R (R Z7237 u64 64) u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u76 Z178 76),Z4196,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1172,Z5441,Z1172,Z1172⟩,⟨(R u56 Z2038 56),Z6494,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R Z2993 u124 124),Z7558,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z363,(R Z4515 u100 100),Z363,Z363⟩,⟨Z1382,Z5566,Z1382,Z1382⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z6752 u88 88),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3328,Z7700,Z3328,Z3328⟩⟩,⟨⟨Z555,Z4806,Z555,Z555⟩,⟨(R Z1552 u78 78),(R Z5726 u103 103),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2506 113),Z6871,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3569,(R Z7816 u64 64),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3829,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1036 84) u88 88),(R Z5248 u100 100),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1945,Z6178,Z1945,Z1945⟩,⟨(R Z2782 u120 120),Z7323,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z263,Z4232,Z263,Z263⟩,⟨Z1209,Z5474,Z1209,Z1209⟩,⟨Z2083,(R Z6566 u64 64),Z2083,Z2083⟩,⟨(R u60 Z3054 60),Z7610,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4559 u100 100) u103 103),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u60 Z1426 60),Z5606,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2319 109),Z6798,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3375,Z7736,Z3375,Z3375⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4831,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z5766 u100 100) u103 103),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u49 Z2524 49),(R Z6977 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3613⟩⟩,⟨⟨⟨Z88,Z3875,Z88,Z88⟩,⟨Z1096,(R Z5272 u100 100),Z1096,Z1096⟩,⟨Z1967,Z6278,Z1967,Z1967⟩,⟨(R u56 Z2850 56),(R Z7489 u88 88),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z300,(R Z4340 u103 103),Z300,Z300⟩,⟨(R u93 Z1299 93),Z5515,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2161,Z6667,Z2161,Z2161⟩,⟨(R Z3182 u64 64),(R Z7646 u88 88),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z459,(R Z4627 u103 103),Z459,Z459⟩,⟨(R u29 Z1477 29),(R Z5655 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6826 u88 88),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3463,Z7761,Z3463,Z3463⟩⟩,⟨⟨(R u16 (R Z802 u12 12) 16),Z4854,(R u16 (R Z802 u12 12) 16),(R u16 (R Z802 u12 12) 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5939,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2557 113),(R Z7030 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4006,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1142 u88 88),Z5305,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1995,Z6426,Z1995,Z1995⟩,⟨(R u113 Z2933 113),Z7526,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z347,Z4436,Z347,Z347⟩,⟨Z1353,Z5537,Z1353,Z1353⟩,⟨(R Z2211 u44 44),Z6720,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 (R Z3258 u125 125) 127),(R Z7674 u88 88),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨Z525,Z4771,Z525,Z525⟩,⟨(R u29 Z1501 29),Z5688,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2412 109),Z6845,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3506,Z7789,Z3506,Z3506⟩⟩,⟨⟨(R u84 Z922 84),Z4887,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1765,Z6018,Z1765,Z1765⟩,⟨(R u113 Z2613 113),Z7137,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3758,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z980,Z5230,Z980,Z980⟩,⟨(R Z1843 u44 44),Z6114,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u56 Z2748 56),Z7260,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u1 Z195 1),Z4211,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1190,Z5449,Z1190,Z1190⟩,⟨(R u56 Z2046 56),Z6514,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R Z2998 u124 124),(R Z7566 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u16 Z367 16),Z4526,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1402,Z5575,Z1402,Z1402⟩,⟨(R u45 Z2300 45),Z6760,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3337,Z7706,Z3337,Z3337⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z4813,(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨(R u29 Z1564 29),Z5733,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2510 113),Z6875,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3575,(R Z7836 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u84 Z1040 84) u88 88),Z5256,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1949,Z6198,Z1949,Z1949⟩,⟨(R Z2786 u120 120),Z7345,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z276,Z4246,Z276,Z276⟩,⟨(R u56 Z1216 56),(R Z5482 u103 103),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u109 Z2116 109),Z6586,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),Z7625,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z4572 u100 100),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u76 Z1442 76),(R Z5615 u100 100),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2326 109),(R Z6805 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3395,Z7742,Z3395,Z3395⟩⟩,⟨⟨(R Z771 u80 80),Z4838,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1628 u64 64),(R Z5781 u100 100),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2529 49),Z6995,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3879,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1108,Z5279,Z1108,Z1108⟩,⟨Z1971,Z6366,Z1971,Z1971⟩,⟨(R u56 Z2859 56),(R Z7501 u88 88),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z316,Z4362,Z316,Z316⟩,⟨Z1321,(R Z5522 u100 100),Z1321,Z1321⟩,⟨(R u108 Z2166 108),Z6682,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3198,(R Z7652 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u14 Z477 14),Z4651,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u93 Z1484 93),Z5661,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2360 109),Z6830,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3471,Z7770,Z3471,Z3471⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4861 u100 100),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1723,Z5966,Z1723,Z1723⟩,⟨(R u49 Z2578 49),Z7063,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4016,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1146,Z5422,Z1146,Z1146⟩,⟨Z2000,Z6442,Z2000,Z2000⟩,⟨Z2946,(R Z7530 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z351 u103 103),Z4447,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1357,(R Z5545 u100 100),Z1357,Z1357⟩,⟨Z2215,Z6726,Z2215,Z2215⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7680 u88 88),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z531,(R Z4776 u103 103),Z531,Z531⟩,⟨(R u29 Z1505 29),Z5700,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2435,Z6850,Z2435,Z2435⟩,⟨Z3533,(R Z7796 u64 64),Z3533,Z3533⟩⟩,⟨⟨Z927,Z5209,Z927,Z927⟩,⟨(R (R Z1812 u100 100) u103 103),Z6034,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2617 113),Z7148,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3718,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z957 u20 20),(R Z5214 u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1819,(R Z6055 u88 88),Z1819,Z1819⟩,⟨(R u49 Z2682 49),Z7168,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z164 u20 20),Z4030,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1158,Z5431,Z1158,Z1158⟩,⟨Z2031,(R Z6458 u88 88),Z2031,Z2031⟩,⟨(R u60 Z2962 60),Z7540,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z356,Z4471,Z356,Z356⟩,⟨Z1363,Z5553,Z1363,Z1363⟩,⟨(R u108 Z2224 108),Z6740,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R (R Z3316 u120 120) u124 124),Z7691,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨(R u76 Z539 76),Z4799,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5712 u100 100),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u108 Z2472 108),Z6857,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3540,(R Z7807 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1023 84),Z5238,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u109 Z1906 109),Z6134,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2769,Z7278,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z233 65),Z4218,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1196 u88 88),Z5458,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2071,Z6534,Z2071,Z2071⟩,⟨Z3015,(R Z7596 u64 64),Z3015,Z3015⟩⟩,⟨⟨Z372,Z4535,Z372,Z372⟩,⟨Z1410,Z5593,Z1410,Z1410⟩,⟨(R u45 Z2307 45),Z6771,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3353,(R Z7711 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4820,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u93 Z1582 93),(R (R Z5753 u100 100) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2515 113),(R Z6882 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3585,(R Z7848 u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3862,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1070 93),Z5262,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1957,Z6222,Z1957,Z1957⟩,⟨(R u127 Z2831 127),Z7365,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z292,Z4318,Z292,Z292⟩,⟨(R u29 Z1255 29),Z5497,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2145,Z6614,Z2145,Z2145⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7638 u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4592 u103 103),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u76 Z1451 76),Z5632,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2332 45),(R Z6818 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3451,(R Z7747 u64 64),Z3451,Z3451⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),Z4844,(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5823 u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2550 113),Z7010,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3990,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1118,(R Z5287 u103 103),Z1118,Z1118⟩,⟨Z1976,Z6386,Z1976,Z1976⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z7509 u88 88),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z328,Z4388,Z328,Z328⟩,⟨Z1329,Z5527,Z1329,Z1329⟩,⟨(R u108 Z2178 108),Z6694,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3208 u125 125),(R Z7661 u88 88),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨(R u76 Z499 76),Z4676,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1490 93),(R Z5670 u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2384 45),Z6837,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3495,(R Z7775 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R Z904 u20 20),Z4871,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1737,Z5986,Z1737,Z1737⟩,⟨(R u49 Z2590 49),Z7091,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z967 84),Z5220,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1825,Z6070,Z1825,Z1825⟩,⟨(R u113 Z2720 113),Z7222,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u76 Z172 76),Z4043,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1167,Z5436,Z1167,Z1167⟩,⟨Z2035,(R Z6478 u88 88),Z2035,Z2035⟩,⟨Z2989,Z7544,Z2989,Z2989⟩⟩,⟨⟨Z360,Z4496,Z360,Z360⟩,⟨Z1376,(R Z5560 u103 103),Z1376,Z1376⟩,⟨(R u108 Z2269 108),(R Z6747 u64 64),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3320,(R Z7696 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R u76 Z545 76),(R Z4803 u100 100),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1531 93),Z5720,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2490 49),Z6861,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3563,(R Z7811 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1030 84),Z5242,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1937,Z6154,Z1937,Z1937⟩,⟨Z2779,(R Z7308 u88 88),Z2779,Z2779⟩⟩,⟨⟨(R u14 Z255 14),Z4226,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1203,(R Z5468 u100 100),Z1203,Z1203⟩,⟨(R (R Z2080 u103 103) u120 120),Z6554,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u127 Z3043 127),Z7607,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z383,(R Z4553 u100 100),Z383,Z383⟩,⟨Z1414,Z5601,Z1414,Z1414⟩,⟨(R u109 Z2314 109),(R Z6794 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3368,Z7730,Z3368,Z3368⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R Z4828 u100 100),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z5761 u100 100) u103 103),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2519 113),Z6951,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1083 93),(R (R Z5269 u100 100) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1963,Z6262,Z1963,Z1963⟩,⟨(R u56 Z2844 56),Z7373,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R Z297 u78 78),Z4334,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u93 Z1287 93),(R Z5511 u100 100),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2158 u44 44),Z6658,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z3179 u64 64),(R (R Z7642 u64 64) u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u65 Z447 65),Z4615,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1470 29),Z5645,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6823 u88 88),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3456,(R Z7758 u64 64),Z3456,Z3456⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),(R Z4851 u103 103),(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5855,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2554 113),(R Z7026 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3996,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1127,Z5296,Z1127,Z1127⟩,⟨Z1989,Z6410,Z1989,Z1989⟩,⟨(R u113 Z2921 113),Z7513,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z334,Z4404,Z334,Z334⟩,⟨Z1342,(R Z5534 u103 103),Z1342,Z1342⟩,⟨Z2204,(R Z6710 u64 64),Z2204,Z2204⟩,⟨(R u127 Z3245 127),(R Z7665 u88 88),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R Z510 u78 78),Z4704,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1496 93),(R Z5681 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2397 45),Z6842,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3501,(R Z7786 u64 64),Z3501,Z3501⟩⟩,⟨⟨Z908,(R Z4878 u103 103),Z908,Z908⟩,⟨(R Z1761 u100 100),Z6006,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2604 113),(R Z7110 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3739,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z971 84),(R Z5227 u103 103),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1834,Z6090,Z1834,Z1834⟩,⟨(R u56 Z2737 56),(R Z7247 u64 64),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R u84 Z179 84),Z4200,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1174,Z5443,Z1174,Z1174⟩,⟨(R u56 Z2040 56),Z6498,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R Z2994 u124 124),Z7559,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u16 Z364 16),(R Z4516 u100 100),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1383,Z5567,Z1383,Z1383⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u124 124),Z6755,(R (R u108 (R Z2289 u100 100) 108) u124 124),(R (R u108 (R Z2289 u100 100) 108) u124 124)⟩,⟨Z3331,Z7702,Z3331,Z3331⟩⟩,⟨⟨Z564,Z4807,Z564,Z564⟩,⟨(R u29 Z1554 29),(R Z5727 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2507 113),Z6872,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3570,Z7833,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u84 Z1037 84) u88 88),Z5251,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1946,Z6182,Z1946,Z1946⟩,⟨(R Z2783 u120 120),Z7324,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u14 Z264 14),Z4233,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u56 Z1210 56),Z5475,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u45 Z2084 45),Z6570,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z3056 60),(R Z7611 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4560 u100 100) u103 103),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R (R Z1434 u12 12) u20 20),(R Z5608 u100 100),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u109 Z2321 109),Z6801,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3378,Z7738,Z3378,Z3378⟩⟩,⟨⟨Z724,Z4832,Z724,Z724⟩,⟨Z1606,(R Z5769 u100 100),Z1606,Z1606⟩,⟨(R u49 Z2525 49),(R Z6978 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3876,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1098,(R Z5275 u100 100),Z1098,Z1098⟩,⟨Z1968,Z6350,Z1968,Z1968⟩,⟨(R u56 Z2852 56),Z7493,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z308,Z4350,Z308,Z308⟩,⟨Z1304,Z5516,Z1304,Z1304⟩,⟨(R Z2162 u44 44),(R Z6670 u64 64),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3183,(R Z7648 u88 88),Z3183,Z3183⟩⟩,⟨⟨(R u14 Z465 14),(R Z4631 u103 103),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u29 Z1479 29),Z5656,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2356 109),(R Z6827 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3464,(R Z7762 u64 64),Z3464,Z3464⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4857,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5954,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2558 113),(R Z7033 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4008,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1143 u88 88),Z5418,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1996,Z6430,Z1996,Z1996⟩,⟨(R u113 Z2934 113),Z7527,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4438 u103 103),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1354,Z5540,Z1354,Z1354⟩,⟨(R Z2212 u44 44),Z6722,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R (R Z7677 u64 64) u88 88),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨Z528,Z4773,Z528,Z528⟩,⟨(R u29 Z1502 29),Z5691,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6846,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,⟨Z3527,(R Z7790 u64 64),Z3527,Z3527⟩⟩,⟨⟨(R u84 Z923 84),Z4889,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1770,Z6022,Z1770,Z1770⟩,⟨(R u113 Z2614 113),(R Z7144 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3759,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z988,Z5233,Z988,Z988⟩,⟨Z1871,Z6118,Z1871,Z1871⟩,⟨(R u56 Z2749 56),(R Z7264 u64 64),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R Z218 u13 13),Z4212,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨Z1191,Z5452,Z1191,Z1191⟩,⟨(R u56 Z2047 56),Z6518,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2999,(R Z7570 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u16 Z368 16),Z4527,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1406,Z5579,Z1406,Z1406⟩,⟨(R u45 Z2302 45),Z6765,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3339,Z7707,Z3339,Z3339⟩⟩,⟨⟨(R u76 Z605 76),Z4815,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u29 Z1565 29),Z5736,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2511 113),Z6876,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3577,(R Z7839 u64 64),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3858,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u84 Z1041 84) u88 88),(R Z5258 u100 100),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1950,Z6202,Z1950,Z1950⟩,⟨Z2787,Z7351,Z2787,Z2787⟩⟩,⟨⟨Z277,Z4247,Z277,Z277⟩,⟨(R u56 Z1217 56),(R Z5483 u103 103),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u109 Z2121 109),Z6590,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7626 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z406,(R Z4583 u100 100),Z406,Z406⟩,⟨(R u84 Z1444 84),(R Z5617 u103 103),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6809,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3413,Z7743,Z3413,Z3413⟩⟩,⟨⟨(R Z772 u80 80),(R Z4839 u100 100),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1639,(R Z5791 u103 103),Z1639,Z1639⟩,⟨(R u49 Z2530 49),Z7001,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3881,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1111,Z5280,Z1111,Z1111⟩,⟨Z1972,Z6370,Z1972,Z1972⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7502 u88 88),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z319,Z4364,Z319,Z319⟩,⟨Z1322,Z5523,Z1322,Z1322⟩,⟨(R u108 Z2174 108),Z6683,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3199,(R Z7654 u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u14 Z478 14),Z4655,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1485 93),(R Z5663 u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2361 109),Z6831,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3488,Z7771,Z3488,Z3488⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4863 u100 100),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1727,Z5974,Z1727,Z1727⟩,⟨(R u49 Z2579 49),Z7064,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3654⟩⟩,⟨⟨⟨Z139,(R Z4019 u103 103),Z139,Z139⟩,⟨(R Z1147 u88 88),(R Z5423 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2001,(R Z6446 u64 64),Z2001,Z2001⟩,⟨(R u60 Z2949 60),Z7531,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R Z352 u103 103),Z4451,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1358,(R Z5546 u100 100),Z1358,Z1358⟩,⟨(R u108 Z2217 108),(R Z6730 u64 64),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3293 127),(R (R Z7681 u64 64) u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z533 u12 12),Z4777,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5708 u100 100),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u16 Z2450 16),Z6851,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3534,Z7803,Z3534,Z3534⟩⟩,⟨⟨Z928,Z5210,Z928,Z928⟩,⟨(R (R Z1813 u100 100) u103 103),Z6038,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2628,Z7149,Z2628,Z2628⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3719,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z959 u20 20),Z5215,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1821,Z6058,Z1821,Z1821⟩,⟨(R u113 Z2708 113),(R Z7203 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z4031,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1160,(R Z5433 u100 100),Z1160,Z1160⟩,⟨Z2032,(R Z6462 u88 88),Z2032,Z2032⟩,⟨Z2965,Z7541,Z2965,Z2965⟩⟩,⟨⟨Z357,Z4487,Z357,Z357⟩,⟨Z1368,Z5554,Z1368,Z1368⟩,⟨(R u108 Z2225 108),Z6742,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3317,Z7692,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z541 76),Z4800,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1527 93),(R Z5715 u100 100),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u108 Z2473 108),Z6858,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3542,Z7808,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z35,Z3765,Z35,Z35⟩,⟨(R u84 Z1024 84),(R Z5239 u103 103),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1920 u103 103),Z6138,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2770,(R Z7282 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z239 65),Z4219,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1197 u88 88),Z5459,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),Z6538,(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨(R u127 Z3037 127),Z7597,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R u16 Z373 16),Z4536,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1411,Z5596,Z1411,Z1411⟩,⟨(R u45 Z2309 45),Z6774,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3355,Z7725,Z3355,Z3355⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4821,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5754 u100 100),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u113 Z2516 113),(R Z6889 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3863,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1076 93),Z5263,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1960,(R Z6246 u88 88),Z1960,Z1960⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7369 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z294 u78 78),Z4326,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u29 Z1260 29),Z5501,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2154,Z6622,Z2154,Z2154⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7639 u88 88),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u65 Z440 65),Z4599,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 (R u76 Z1453 76) 84),Z5633,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6819 u88 88),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3452,Z7754,Z3452,Z3452⟩⟩,⟨⟨(R u16 (R u14 Z781 14) 16),Z4847,(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5826 u103 103),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2551 113),Z7011,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3991,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1119,(R Z5290 u103 103),Z1119,Z1119⟩,⟨Z1983,Z6390,Z1983,Z1983⟩,⟨Z2893,(R Z7510 u88 88),Z2893,Z2893⟩⟩,⟨⟨Z329,(R Z4390 u103 103),Z329,Z329⟩,⟨Z1330,Z5530,Z1330,Z1330⟩,⟨Z2182,(R Z6698 u64 64),Z2182,Z2182⟩,⟨(R Z3209 u125 125),(R Z7662 u88 88),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R u76 Z500 76),Z4687,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1491 93),Z5674,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2386 45),(R Z6838 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3496,Z7782,Z3496,Z3496⟩⟩,⟨⟨(R Z905 u20 20),Z4874,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1756,Z5990,Z1756,Z1756⟩,⟨(R u49 Z2591 49),Z7099,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z968 84),Z5222,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1828,Z6078,Z1828,Z1828⟩,⟨(R u113 Z2726 113),(R Z7227 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u84 Z173 84),Z4044,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1169,Z5437,Z1169,Z1169⟩,⟨(R u56 Z2036 56),(R Z6486 u88 88),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z2990,(R Z7545 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R u16 Z361 16),Z4507,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1380,(R Z5561 u103 103),Z1380,Z1380⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6750,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3321,Z7697,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z546 76),Z4804,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1533 93),Z5723,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2497 49),(R Z6862 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3564,Z7813,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3826,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1031 84),Z5245,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1940,Z6162,Z1940,Z1940⟩,⟨Z2780,Z7312,Z2780,Z2780⟩⟩,⟨⟨(R u14 Z261 14),Z4227,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1204,(R Z5471 u100 100),Z1204,Z1204⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),Z6558,(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨(R u127 Z3044 127),Z7608,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z386,(R Z4555 u100 100),Z386,Z386⟩,⟨(R u60 Z1417 60),Z5602,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2315 109),Z6795,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3370,Z7733,Z3370,Z3370⟩⟩,⟨⟨(R u16 (R u14 Z685 14) 16),Z4829,(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨(R u93 Z1593 93),(R (R Z5762 u100 100) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2521 113),(R Z6971 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3873,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1091,(R Z5270 u100 100),Z1091,Z1091⟩,⟨Z1965,Z6270,Z1965,Z1965⟩,⟨(R u56 Z2846 56),Z7389,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z298 u78 78),Z4336,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1292 93),(R Z5513 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2159 u44 44),Z6662,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3180 u64 64),(R Z7643 u88 88),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u65 Z452 65),Z4616,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1473 29),(R Z5653 u100 100),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2337 45),(R Z6824 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3458,Z7759,Z3458,Z3458⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),Z4852,(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5879,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2555 113),Z7027,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3998,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1138,Z5298,Z1138,Z1138⟩,⟨Z1990,Z6414,Z1990,Z1990⟩,⟨(R u113 Z2927 113),Z7514,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z340,Z4415,Z340,Z340⟩,⟨Z1347,Z5535,Z1347,Z1347⟩,⟨Z2209,Z6713,Z2209,Z2209⟩,⟨(R u127 Z3246 127),(R (R Z7666 u64 64) u88 88),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z512,Z4769,Z512,Z512⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5682 u103 103),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2409 109),Z6843,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3503,Z7787,Z3503,Z3503⟩⟩,⟨⟨(R u84 Z920 84),(R Z4881 u103 103),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1762 u100 100),Z6010,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2605 113),(R (R Z7117 u64 64) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3741,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z972 84),Z5228,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1837,Z6094,Z1837,Z1837⟩,⟨(R u56 Z2738 56),Z7249,(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z4203,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1186,(R Z5444 u100 100),Z1186,Z1186⟩,⟨(R u56 Z2042 56),Z6502,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R Z2995 u124 124),(R Z7560 u64 64),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z365,Z4520,Z365,Z365⟩,⟨Z1386,Z5570,Z1386,Z1386⟩,⟨(R u45 Z2298 45),Z6756,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3333,Z7703,Z3333,Z3333⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4808,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨(R u29 Z1555 29),(R Z5730 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2508 113),(R Z6873 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3572,Z7834,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3831,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u84 Z1038 84) u88 88),Z5252,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1947,(R Z6186 u88 88),Z1947,Z1947⟩,⟨(R Z2784 u120 120),Z7327,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u14 Z267 14),Z4235,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u56 Z1211 56),Z5476,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u45 Z2089 45),Z6578,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u60 Z3061 60),Z7623,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4563 u100 100),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1440,(R (R Z5609 u100 100) u103 103),Z1440,Z1440⟩,⟨(R u109 Z2322 109),Z6802,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3382,Z7739,Z3382,Z3382⟩⟩,⟨⟨(R u16 Z729 16),Z4833,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u16 Z1620 16),(R Z5774 u100 100),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u49 Z2526 49),(R Z6980 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3877,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1101,(R Z5277 u103 103),Z1101,Z1101⟩,⟨Z1969,(R Z6354 u88 88),Z1969,Z1969⟩,⟨(R u56 Z2853 56),Z7496,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z310,Z4351,Z310,Z310⟩,⟨Z1307,Z5519,Z1307,Z1307⟩,⟨(R u108 Z2164 108),Z6674,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3195,(R Z7649 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u14 Z466 14),(R Z4632 u103 103),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u29 Z1481 29),Z5657,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2357 109),(R (R Z6828 u64 64) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3465,(R Z7765 u64 64),Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4859 u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5958,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2575,Z7055,Z2575,Z2575⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4011 u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1144 u88 88),Z5419,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1998,Z6434,Z1998,Z1998⟩,⟨(R u113 Z2939 113),Z7528,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4439 u103 103),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1355,(R (R Z5543 u100 100) u103 103),Z1355,Z1355⟩,⟨(R Z2213 u44 44),Z6723,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u127 (R Z3260 u125 125) 127),(R Z7678 u88 88),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨Z529,(R Z4774 u100 100),Z529,Z529⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5693,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2421 109),(R Z6847 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3528,(R Z7793 u64 64),Z3528,Z3528⟩⟩,⟨⟨(R u84 Z924 84),Z4892,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1788,(R Z6026 u64 64),Z1788,Z1788⟩,⟨(R u113 Z2615 113),Z7146,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3760,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1017 84),Z5235,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u45 Z1873 45),(R Z6122 u88 88),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u56 Z2750 56),Z7266,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4214 u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1193,(R Z5454 u100 100),Z1193,Z1193⟩,⟨Z2048,Z6526,Z2048,Z2048⟩,⟨(R u60 Z3002 60),(R (R Z7577 u64 64) u88 88),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z369,Z4531,Z369,Z369⟩,⟨Z1407,Z5587,Z1407,Z1407⟩,⟨(R u45 Z2303 45),Z6766,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3341,Z7708,Z3341,Z3341⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z4816 u100 100),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R u29 Z1567 29),Z5738,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2512 113),(R Z6877 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3578,Z7844,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3859,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1042,Z5259,Z1042,Z1042⟩,⟨Z1951,Z6210,Z1951,Z1951⟩,⟨(R u56 Z2797 56),Z7353,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z285,Z4248,Z285,Z285⟩,⟨(R u56 Z1221 56),(R Z5486 u103 103),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u109 Z2122 109),Z6594,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z7633 u88 88),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4584 u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u76 Z1445 76),Z5623,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2329,Z6810,Z2329,Z2329⟩,⟨Z3417,Z7744,Z3417,Z3417⟩⟩,⟨⟨(R Z773 u80 80),Z4840,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5794 u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2531 49),Z7003,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3982,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1114,Z5283,Z1114,Z1114⟩,⟨Z1973,Z6371,Z1973,Z1973⟩,⟨(R (R u56 Z2862 56) u64 64),(R Z7503 u88 88),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z320,Z4379,Z320,Z320⟩,⟨Z1323,(R Z5524 u103 103),Z1323,Z1323⟩,⟨(R u108 Z2175 108),(R Z6686 u64 64),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3205 u125 125),(R Z7656 u88 88),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨(R Z483 u12 12),Z4656,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1486 93),(R (R Z5664 u100 100) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2363 109),Z6833,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3489,Z7772,Z3489,Z3489⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4866 u100 100),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1734,Z5978,Z1734,Z1734⟩,⟨(R u49 Z2587 49),Z7082,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3656⟩⟩,⟨⟨⟨Z141,(R Z4020 u103 103),Z141,Z141⟩,⟨Z1148,Z5425,Z1148,Z1148⟩,⟨Z2002,(R Z6450 u88 88),Z2002,Z2002⟩,⟨Z2952,Z7534,Z2952,Z2952⟩⟩,⟨⟨Z353,Z4452,Z353,Z353⟩,⟨Z1359,(R Z5549 u100 100),Z1359,Z1359⟩,⟨(R u108 Z2218 108),Z6731,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3294 127),(R (R Z7684 u64 64) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z534 u12 12),Z4778,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1507 29),(R (R Z5709 u100 100) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6853,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3536,Z7804,Z3536,Z3536⟩⟩,⟨⟨Z934,Z5211,Z934,Z934⟩,⟨(R (R Z1814 u100 100) u103 103),Z6046,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u60 (R u56 Z2645 56) 60),Z7163,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩,Z3713⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30897 ok30897)
