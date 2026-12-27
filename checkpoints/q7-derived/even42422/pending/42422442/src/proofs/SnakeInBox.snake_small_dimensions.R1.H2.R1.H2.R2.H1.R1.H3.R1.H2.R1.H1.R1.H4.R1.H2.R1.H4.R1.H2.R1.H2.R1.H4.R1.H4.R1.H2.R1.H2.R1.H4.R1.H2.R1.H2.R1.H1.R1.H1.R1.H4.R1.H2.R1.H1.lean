import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s32021 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293509) (lf 57349) (lf 57349)) (node (lf 128104447402149) (lf 12214255632) (lf 128104447402149) (lf 128104447402149)) (node (lf 16309215443) (lf 9298167918430513791028) (lf 16309215443) (lf 16309215443)) (node (lf 141303419363561) (lf 1152999579327774732) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 11342520455) (lf 3391869) (lf 11342520455) (lf 11342520455)) (node (lf 16107552940) (lf 109961766567966) (lf 16107552940) (lf 16107552940)) (node (lf 2056395) (lf 1135043453861691456) (lf 2056395) (lf 2056395)) (node (lf 69827109511255) (lf 8560226081394077073430) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 7748434236364146507923) (lf 900815587817930787) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564843) (lf 98967589650476) (lf 1564843) (lf 1564843)) (node (lf 107598678076773038304034852) (lf 9372063005305799114848) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 141304224719069) (lf 9076843033735778336848) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1835166) (lf 17046683715) (lf 1835166) (lf 1835166)) (node (lf 125357748953220) (lf 9371765740242601426990) (lf 125357748953220) (lf 125357748953220)) (node (lf 16040943819) (lf 16846323828) (lf 16040943819) (lf 16040943819)) (lf 3408145))) (node (node (node (lf 1335443) (lf 3440987) (lf 1335443) (lf 1335443)) (node (lf 11745452171) (lf 1117002666804314128) (lf 11745452171) (lf 11745452171)) (node (lf 1098999269653364884) (lf 117659958689846) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7852679251) (lf 9076734909961325903884) (lf 7852679251) (lf 7852679251))) (node (node (lf 1155085) (lf 94560953065488) (lf 1155085) (lf 1155085)) (node (lf 64324987412501) (lf 9298167906335885885470) (lf 64324987412501) (lf 64324987412501)) (node (lf 8523620447) (lf 9298167929425630068808) (lf 8523620447) (lf 8523620447)) (node (lf 140204444672183) (lf 8707908128071660404772) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 30238650327059) (lf 1135006073083625524) (lf 30238650327059) (lf 30238650327059)) (node (lf 499765) (lf 109962706092076) (lf 499765) (lf 499765)) (node (lf 7449927719) (lf 1130533257969762312) (lf 7449927719) (lf 7449927719)) (lf 140204310388927)) (node (node (lf 88255274378863047984037892) (lf 1144037461594194016) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729259970569) (lf 8265096203806836424750) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127639725) (lf 1130533264412213352) (lf 139104127639725) (lf 139104127639725)) (lf 3408159))) (node (node (node (lf 10000375941) (lf 3539301) (lf 10000375941) (lf 10000375941)) (node (lf 11611185293) (lf 1117010363385823248) (lf 11611185293) (lf 11611185293)) (node (lf 6510272597) (lf 9298167919530025418806) (lf 6510272597) (lf 6510272597)) (node (lf 66528305913909) (lf 107761669537806) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 25839664226311) (lf 810737553727979550) (lf 25839664226311) (lf 25839664226311)) (node (lf 1098981675319459988) (lf 109962437656616) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1585320401457348688) (lf 138552827412566) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9372058511608756486326) (lf 130855037943876) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12282224791) (lf 116559171977280) (lf 12282224791) (lf 12282224791)) (node (lf 8523341879) (lf 8855392013067104190508) (lf 8523341879) (lf 8523341879)) (node (lf 62129453998121) (lf 936833944174329870) (lf 62129453998121) (lf 62129453998121)) (lf 1157564759124410608)) (node (node (lf 1368103) (lf 1116985074618007568) (lf 1368103) (lf 1368103)) (node (lf 1663115) (lf 819754092523339828) (lf 1663115) (lf 1663115)) (node (lf 69826572574767) (lf 8707538817509052563464) (lf 69826572574767) (lf 69826572574767)) (lf 3244331))) (node (node (node (lf 11208302727) (lf 3375473) (lf 11208302727) (lf 11208302727)) (node (lf 16040452267) (lf 7895990176750040891422) (lf 16040452267) (lf 16040452267)) (node (lf 1007709) (lf 17046683712) (lf 1007709) (lf 1007709)) (node (lf 136905641205973) (lf 8781388850795878055956) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 44531361898509) (lf 954855490918711336) (lf 44531361898509) (lf 44531361898509)) (node (lf 1107989974220161174) (lf 8265105207707556298792) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1925351) (lf 9298167936022699835476) (lf 1925351) (lf 1925351)) (node (lf 140754200461544) (lf 17181802604) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 1269899) (lf 14227767363) (lf 1269899) (lf 1269899)) (node (lf 565315) (lf 6715425586424339398702) (lf 565315) (lf 565315)) (node (lf 136905372803241) (lf 1130537657895387172) (lf 136905372803241) (lf 136905372803241)) (lf 3514795)) (node (node (lf 6715398561535624495238) (lf 1080959575597105168) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 62127843385361) (lf 9371846808334429126708) (lf 62127843385361) (lf 62127843385361)) (node (lf 140203773452463) (lf 1153029265873731592) (lf 140203773452463) (lf 140203773452463)) (lf 3473719)))) (node (node (node (node (lf 155659) (lf 3293515) (lf 155659) (lf 155659)) (node (lf 15637749925) (lf 1135007169977434128) (lf 15637749925) (lf 15637749925)) (node (lf 1744981) (lf 12214337590) (lf 1744981) (lf 1744981)) (node (lf 141303419347177) (lf 8560027917512914272268) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13490266249) (lf 3539325) (lf 13490266249) (lf 13490266249)) (node (lf 3691421747) (lf 9371846796239801221150) (lf 3691421747) (lf 3691421747)) (node (lf 6510321749) (lf 131954818023496) (lf 6510321749) (lf 6510321749)) (node (lf 69826975260727) (lf 8560036937906308562980) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 3556941829) (lf 1008901984982138926) (lf 3556941829) (lf 3556941829)) (node (lf 1466523) (lf 9371756731943835041836) (lf 1466523) (lf 1466523)) (node (lf 15638241445) (lf 698134917183275016) (lf 15638241445) (lf 15638241445)) (node (lf 9445872513900345000124) (lf 1153055658985029712) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 352291) (lf 1135023665269669972) (lf 352291) (lf 352291)) (node (lf 1892553) (lf 1008901980485582894) (lf 1892553) (lf 1892553)) (node (lf 68727060930667) (lf 2097403) (lf 68727060930667) (lf 68727060930667)) (lf 3277077))) (node (node (node (lf 1409359877) (lf 3375457) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 14362001424) (lf 1417261) (lf 1417261)) (node (lf 7986667603) (lf 138550679928886) (lf 7986667603) (lf 7986667603)) (node (lf 16443662547) (lf 1153049057351761932) (lf 16443662547) (lf 16443662547))) (node (node (lf 24740152582149) (lf 109955994902544) (lf 24740152582149) (lf 24740152582149)) (node (lf 11363716799950764785684) (lf 94569274638376) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 8523603999) (lf 9298276015816687157320) (lf 8523603999) (lf 8523603999)) (node (lf 140204310421719) (lf 107763280150566) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 47830836371463) (lf 12214362166) (lf 47830836371463) (lf 47830836371463)) (node (lf 1024061) (lf 9150485875051465343020) (lf 1024061) (lf 1024061)) (node (lf 1908967) (lf 10403020812) (lf 1908967) (lf 1908967)) (lf 9445881521099197104318)) (node (node (lf 95119098552453) (lf 1135043456478969976) (lf 95119098552453) (lf 95119098552453)) (node (lf 7047028745) (lf 9371900848231422787630) (lf 7047028745) (lf 7047028745)) (node (lf 139104127590573) (lf 1130538762775740532) (lf 139104127590573) (lf 139104127590573)) (lf 3178789))) (node (node (node (lf 13221666949) (lf 3309929) (lf 13221666949) (lf 13221666949)) (node (lf 130303739076749) (lf 1135039055815114768) (lf 130303739076749) (lf 130303739076749)) (node (lf 8120967255) (lf 13422362688) (lf 8120967255) (lf 8120967255)) (node (lf 112434676557187077582258228) (lf 135249460641806) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 9961376916589078724614) (lf 10603749406) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 65424633159703) (lf 8855337967672552390696) (lf 65424633159703) (lf 65424633159703)) (node (lf 17248821469) (lf 138553498501216) (lf 17248821469) (lf 17248821469)) (node (lf 8121147497) (lf 129756331606096) (lf 8121147497) (lf 8121147497))) (node (node (lf 14429905047) (lf 123151745310784) (lf 14429905047) (lf 14429905047)) (node (lf 12819292335) (lf 8855401020266358947884) (lf 12819292335) (lf 12819292335)) (node (lf 108807751488355205487591464) (lf 140747891392526) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 1157563659344281824)) (node (node (lf 56628540153895) (lf 11543085072) (lf 56628540153895) (lf 56628540153895)) (node (lf 1827025) (lf 12080119860) (lf 1827025) (lf 1827025)) (node (lf 13503584177088541540398) (lf 91268592222216) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 3391789))) (node (node (node (lf 11208417415) (lf 3228021) (lf 11208417415) (lf 11208417415)) (node (lf 12819226767) (lf 810734798640676894) (lf 12819226767) (lf 12819226767)) (node (lf 1827037) (lf 1117009263874179136) (lf 1827037) (lf 1827037)) (node (lf 139104664461493) (lf 17181081620) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1225023080250851340) (lf 819749701120606252) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 516157) (lf 9371954888128416448552) (lf 516157) (lf 516157)) (node (lf 1925283) (lf 9372026969911710318676) (lf 1925283) (lf 1925283)) (node (lf 2072827) (lf 17181884534) (lf 2072827) (lf 2072827))) (node (node (lf 1302559) (lf 15033172003) (lf 1302559) (lf 1302559)) (node (lf 55531042021381) (lf 8855247898978539700270) (lf 55531042021381) (lf 55531042021381)) (node (lf 9150666052579048063144) (lf 1130531060959739942) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3178761)) (node (node (lf 8486322024707295297670) (lf 819754091852234768) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15101206729) (lf 131953475846196) (lf 15101206729) (lf 15101206729)) (node (lf 1974385) (lf 9002947931467330224136) (lf 1974385) (lf 1974385)) (lf 3350935)))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 1138821) (lf 1138821)) (node (lf 3154485291) (lf 116553870213136) (lf 3154485291) (lf 3154485291)) (node (lf 64327135043605) (lf 1116992771199598646) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175177937) (lf 114358605185036) (lf 16175177937) (lf 16175177937))) (node (node (lf 2885787659) (lf 3441023) (lf 2885787659) (lf 2885787659)) (node (lf 12148170899) (lf 131951999451166) (lf 12148170899) (lf 12148170899)) (node (lf 761941) (lf 8265096218100487585864) (lf 761941) (lf 761941)) (node (lf 65427854778423) (lf 114360215797796) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 12147925139) (lf 819754099167117364) (lf 12147925139) (lf 12147925139)) (node (lf 2056347) (lf 7822239236948668891180) (lf 2056347) (lf 2056347)) (node (lf 16443547845) (lf 10402988040) (lf 16443547845) (lf 16443547845)) (node (lf 14093884496544902529086) (lf 1153051262549065832) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1400995) (lf 1135024762163740739) (lf 1400995) (lf 1400995)) (node (lf 1761415) (lf 8265042160611307880494) (lf 1761415) (lf 1761415)) (node (lf 68727060930605) (lf 1130533261996294212) (lf 68727060930605) (lf 68727060930605)) (lf 3293463))) (node (node (node (lf 4630618117) (lf 3514795) (lf 4630618117) (lf 4630618117)) (node (lf 11068532865973856059428) (lf 16912449552) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 65427317907479) (lf 9150539923744552026166) (lf 65427317907479) (lf 65427317907479)) (node (lf 16309182643) (lf 82472901722126) (lf 16309182643) (lf 16309182643))) (node (node (lf 9463480452) (lf 548880) (lf 9463480452) (lf 9463480452)) (node (lf 103915996881045) (lf 7822230227550390878248) (lf 103915996881045) (lf 103915996881045)) (node (lf 1827031) (lf 123159530176596) (lf 1827031) (lf 1827031)) (node (lf 140204310323383) (lf 134151559610406) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10256777031044682629126) (lf 1080963977066709046) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 138551150149804) (lf 117659287601196) (lf 138551150149804) (lf 138551150149804)) (node (lf 16040911015) (lf 1130533258238197772) (lf 16040911015) (lf 16040911015)) (lf 141304359002337)) (node (node (lf 99517413499013) (lf 810734797835190288) (lf 99517413499013) (lf 99517413499013)) (node (lf 15638077641) (lf 9150593962542034059310) (lf 15638077641) (lf 15638077641)) (node (lf 1135039063399415980) (lf 9076428662987640897544) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3162407))) (node (node (node (lf 1006706695) (lf 3244397) (lf 1006706695) (lf 1006706695)) (node (lf 61026049810471) (lf 756691603112132638) (lf 61026049810471) (lf 61026049810471)) (node (lf 8120868937) (lf 1117002666804314176) (lf 8120868937) (lf 8120868937)) (node (lf 136905641320661) (lf 8560226076996030562318) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10671480971) (lf 1116979577059827742) (lf 10671480971) (lf 10671480971)) (node (lf 11437512780695877238806) (lf 131952670539816) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 876645) (lf 139654083887216) (lf 876645) (lf 876645)) (node (lf 136905775554793) (lf 17181573200) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 118209782210711) (lf 139648916504640) (lf 118209782210711) (lf 118209782210711)) (node (lf 17114325167) (lf 9150593961442522431532) (lf 17114325167) (lf 17114325167)) (node (lf 136904835915977) (lf 10403102742) (lf 136904835915977) (lf 136904835915977)) (lf 3219847)) (node (node (lf 88859811084653856798556166) (lf 1144008871808172048) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663119) (lf 1116991671687970868) (lf 1663119) (lf 1663119)) (node (lf 16175194343) (lf 107761266884616) (lf 16175194343) (lf 16175194343)) (lf 3457327))) (node (node (node (lf 22541129293831) (lf 3252619) (lf 22541129293831) (lf 22541129293831)) (node (lf 131403384938639) (lf 9150395795362336374814) (lf 131403384938639) (lf 131403384938639)) (node (lf 1810587) (lf 1080981565829988416) (lf 1810587) (lf 1810587)) (node (lf 9298276040563618513076) (lf 90170020102166) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1543675923) (lf 11543273516) (lf 1543675923) (lf 1543675923)) (node (lf 417835) (lf 7822203208151649861676) (lf 417835) (lf 417835)) (node (lf 7315726437) (lf 9298167937122211463254) (lf 7315726437) (lf 7315726437)) (node (lf 2072701) (lf 1153035866970128452) (lf 2072701) (lf 2072701))) (node (node (lf 1288081174635470870) (lf 16107462768) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 97926681115941660810297348) (lf 7379517380278345973806) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9150666052578913616040) (lf 13154607172) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3178765)) (node (node (lf 57727112241161) (lf 954862082686615568) (lf 57727112241161) (lf 57727112241161)) (node (lf 131956429430984) (lf 8265096207105371308084) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129722695761) (lf 9003056017858387312648) (lf 62129722695761) (lf 62129722695761)) (lf 3473729)))) (node (node (node (node (lf 1204359) (lf 3277145) (lf 1204359) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 139646432968720) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510330671253) (lf 8265042165009354391606) (lf 121510330671253) (lf 121510330671253)) (node (lf 17248952529) (lf 1153029266142167052) (lf 17248952529) (lf 17248952529))) (node (node (lf 13624254603) (lf 10939293712) (lf 13624254603) (lf 13624254603)) (node (lf 16308920467) (lf 9150539910550412492830) (lf 16308920467) (lf 16308920467)) (node (lf 16980353237) (lf 8855401035659521736776) (lf 16980353237) (lf 16980353237)) (node (lf 136905775538391) (lf 135250937036836) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 14295670933) (lf 954862087988478004) (lf 14295670933) (lf 14295670933)) (node (lf 4362575917) (lf 1008900880973955116) (lf 4362575917) (lf 4362575917)) (node (lf 7449944167) (lf 936833943771676680) (lf 7449944167) (lf 7449944167)) (node (lf 141304358953199) (lf 1153052362329145452) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 29139809902597) (lf 1117015860944044099) (lf 29139809902597) (lf 29139809902597)) (node (lf 5436416069) (lf 131953073193006) (lf 5436416069) (lf 5436416069)) (node (lf 13429788191944845590572) (lf 140750642700356) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3473693))) (node (node (node (lf 9463472261) (lf 3228003) (lf 9463472261) (lf 9463472261)) (node (lf 11611234469) (lf 1080980466318344208) (lf 11611234469) (lf 11611234469)) (node (lf 135804116164759) (lf 8855401025763917086774) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727597867109) (lf 9076536752677232869390) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1171471) (lf 131952334995472) (lf 1171471) (lf 1171471)) (node (lf 1098981675319574692) (lf 100066832859176) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1826975) (lf 139652204838996) (lf 1826975) (lf 1826975)) (node (lf 9372063017957968363702) (lf 8707908129171172032550) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10671546515) (lf 109962102112320) (lf 10671546515) (lf 10671546515)) (node (lf 4362592287) (lf 138550008840236) (lf 4362592287) (lf 4362592287)) (node (lf 1908841) (lf 140747891376140) (lf 1908841) (lf 1908841)) (lf 141304224751857)) (node (node (lf 8412526040113757855906) (lf 819747494782369808) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 128107132035209) (lf 9298239972726016966702) (lf 128107132035209) (lf 128107132035209)) (node (lf 69826572574827) (lf 9076437670186895654920) (lf 69826572574827) (lf 69826572574827)) (lf 3326247))) (node (node (node (lf 2617368583) (lf 3162479) (lf 2617368583) (lf 2617368583)) (node (lf 11142328842320922066958) (lf 94568603549726) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1549304248956272724) (lf 15033172032) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 134706483601589) (lf 1153049057485979662) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 11745222791) (lf 783718705078321192) (lf 11745222791) (lf 11745222791)) (node (lf 135802505322647) (lf 7896161319033439420456) (lf 135802505322647) (lf 135802505322647)) (node (lf 1892581) (lf 9298122900026426048596) (lf 1892581) (lf 1892581)) (node (lf 1153058410315284712) (lf 135255500439656) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1220745) (lf 963880277192015939) (lf 1220745) (lf 1220745)) (node (lf 175926223028284) (lf 9298239971626505338924) (lf 175926223028284) (lf 175926223028284)) (node (lf 136904835899593) (lf 11006861348) (lf 136904835899593) (lf 136904835899593)) (lf 3318163)) (node (node (lf 127005338443943) (lf 900815587817930768) (lf 127005338443943) (lf 127005338443943)) (node (lf 1071978771065159822) (lf 8265042163909842763828) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 17114718443) (lf 17180983304) (lf 17114718443) (lf 17114718443)) (lf 3424565))) (node (node (node (lf 9740205138888510980100) (lf 3449251) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16174669993) (lf 9371765731446508404766) (lf 16174669993) (lf 16174669993)) (node (lf 1826971) (lf 1117015860944044096) (lf 1826971) (lf 1826971)) (node (lf 9298276040562678857908) (lf 7674593214670058078230) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14161191059) (lf 1135001675037114412) (lf 14161191059) (lf 14161191059)) (node (lf 1548459) (lf 9150368781461153497132) (lf 1548459) (lf 1548459)) (node (lf 7852630117) (lf 9372062999808240975958) (lf 7852630117) (lf 7852630117)) (node (lf 14020088513050675216444) (lf 1153055658179723332) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14966579351) (lf 16912769148) (lf 14966579351) (lf 14966579351)) (node (lf 125907571875973) (lf 8264961095818015064110) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449960523) (lf 16846225512) (lf 7449960523) (lf 7449960523)) (lf 3244303)) (node (node (lf 1333122667058085896) (lf 1135006070465789968) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 5839151123) (lf 9371900851529957670964) (lf 5839151123) (lf 5839151123)) (node (lf 132507192107241) (lf 1153055654153191432) (lf 132507192107241) (lf 132507192107241)) (lf 3178821))))) (node (node (node (node (node (lf 155655) (lf 3342661) (lf 155655) (lf 155655)) (node (lf 11342766217) (lf 954863182198259728) (lf 11342766217) (lf 11342766217)) (node (lf 14430134419) (lf 9371954894725486215220) (lf 14430134419) (lf 14430134419)) (node (lf 16175194345) (lf 6051198665889813790732) (lf 16175194345) (lf 16175194345))) (node (node (lf 13490004103) (lf 3416479) (lf 13490004103) (lf 13490004103)) (node (lf 16107552936) (lf 8855337962174994251806) (lf 16107552936) (lf 16107552936)) (node (lf 1663131) (lf 116561655005256) (lf 1663131) (lf 1663131)) (node (lf 69827109511223) (lf 1153035863883120662) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1220629) (lf 11678277678) (lf 1220629) (lf 1220629)) (node (lf 1564827) (lf 7822230229749414133804) (lf 1564827) (lf 1564827)) (node (lf 15906709733) (lf 9372081019704308629600) (lf 15906709733) (lf 15906709733)) (node (lf 139104664527069) (lf 1153049061915164752) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1335331) (lf 963886874261880899) (lf 1335331) (lf 1335331)) (node (lf 1026937276696404100) (lf 900815587818078254) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16040943787) (lf 16846340214) (lf 16040943787) (lf 16040943787)) (lf 3457297))) (node (node (node (lf 729663413244969092) (lf 3490139) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 15772016811) (lf 1135017065582231568) (lf 15772016811) (lf 15772016811)) (node (lf 1098995421161226388) (lf 123157516910646) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7986896947) (lf 1153035863212032012) (lf 7986896947) (lf 7986896947))) (node (node (lf 1140957195) (lf 98959536447504) (lf 1140957195) (lf 1140957195)) (node (lf 64324987297813) (lf 9371954882630858309662) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510338079) (lf 9371954905720602493000) (lf 6510338079) (lf 6510338079)) (node (lf 136905775440087) (lf 9076843009546522525732) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 47830836371475) (lf 1144013272338382900) (lf 47830836371475) (lf 47830836371475)) (node (lf 8389107765) (lf 7822320301741961707564) (lf 8389107765) (lf 8389107765)) (node (lf 7986798631) (lf 140747891343368) (lf 7986798631) (lf 7986798631)) (lf 9445881521099734106334)) (node (node (lf 88255274414891845003001860) (lf 1117024659922944112) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047094345) (lf 8855392014166615818286) (lf 7047094345) (lf 7047094345)) (node (lf 139104396091621) (lf 140753058881640) (lf 139104396091621) (lf 139104396091621)) (lf 3440927))) (node (node (node (lf 11074117765) (lf 3178857) (lf 11074117765) (lf 11074117765)) (node (lf 15906218149) (lf 1117015860944044048) (lf 15906218149) (lf 15906218149)) (node (lf 5839167561) (lf 9371954895824997842998) (lf 5839167561) (lf 5839167561)) (node (lf 68727329300533) (lf 114358739402766) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 25840603766799) (lf 819744752982736926) (lf 25840603766799) (lf 25840603766799)) (node (lf 1499191) (lf 7822320299542938452008) (lf 1499191) (lf 1499191)) (node (lf 17248821471) (lf 139652339056726) (lf 17248821471) (lf 17248821471)) (node (lf 2039929) (lf 135253084520516) (lf 2039929) (lf 2039929))) (node (node (lf 14429708439) (lf 117658683621440) (lf 14429708439) (lf 14429708439)) (node (lf 4228243487) (lf 9150539918246993887276) (lf 4228243487) (lf 4228243487)) (node (lf 108807751488355205487820872) (lf 1044920335231418382) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 1157564759124410592)) (node (node (lf 30239724216359) (lf 1134999473395925008) (lf 30239724216359) (lf 30239724216359)) (node (lf 15772246155) (lf 8264961099116549947444) (lf 15772246155) (lf 15772246155)) (node (lf 69826438324271) (lf 90169080578056) (lf 69826438324271) (lf 69826438324271)) (lf 3309867))) (node (node (node (lf 1122439) (lf 3457393) (lf 1122439) (lf 1122439)) (node (lf 12819226791) (lf 8264925058224903012382) (lf 12819226791) (lf 12819226791)) (node (lf 1007711) (lf 963886874261880896) (lf 1007711) (lf 1007711)) (node (lf 136905641205941) (lf 91269397528596) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 44531361898505) (lf 1008898681950724136) (lf 44531361898505) (lf 44531361898505)) (node (lf 1107986125593821334) (lf 8855446054063609479208) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1990887) (lf 9371954912317672259668) (lf 1990887) (lf 1990887)) (node (lf 1024123) (lf 17181818990) (lf 1024123) (lf 1024123))) (node (node (lf 156134677839884) (lf 14362001443) (lf 156134677839884) (lf 156134677839884)) (node (lf 614467) (lf 98967723868206) (lf 614467) (lf 614467)) (node (lf 132506789159081) (lf 11141341222) (lf 132506789159081) (lf 132506789159081)) (lf 3547567)) (node (node (lf 8486322024707362447522) (lf 1116988373152940048) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 62128917192721) (lf 116560312827956) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040911023) (lf 8560226073697495678984) (lf 16040911023) (lf 16040911023)) (lf 3359035)))) (node (node (node (node (lf 548875) (lf 3342667) (lf 548875) (lf 548875)) (node (lf 15637749897) (lf 1144014369366392848) (lf 15637749897) (lf 15637749897)) (node (lf 7852433477) (lf 954863182198341686) (lf 7852433477) (lf 7852433477)) (node (lf 16175177961) (lf 7231871351402665394188) (lf 16175177961) (lf 16175177961))) (node (node (lf 900812293645844612) (lf 3359103) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3691405331) (lf 116558836432926) (lf 3691405331) (lf 3691405331)) (node (lf 8389402717) (lf 136352864600136) (lf 8389402717) (lf 8389402717)) (node (lf 69826975162455) (lf 8707610890496253411364) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 5704425477) (lf 1080959579020197934) (lf 5704425477) (lf 5704425477)) (node (lf 2056371) (lf 819749694476828716) (lf 2056371) (lf 2056371)) (node (lf 16443613413) (lf 698136016694919176) (lf 16443613413) (lf 16443613413)) (node (lf 9445872513899808129212) (lf 1153056758496673872) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 417827) (lf 1135023662652096579) (lf 417827) (lf 417827)) (node (lf 1646727) (lf 1135002771931004974) (lf 1646727) (lf 1646727)) (node (lf 68726792478765) (lf 1130517868833275972) (lf 68726792478765) (lf 68726792478765)) (lf 3162391))) (node (node (node (lf 2483101701) (lf 3408225) (lf 2483101701) (lf 2483101701)) (node (lf 59926403964941) (lf 15033171984) (lf 59926403964941) (lf 59926403964941)) (node (lf 5839151127) (lf 139650191573046) (lf 5839151127) (lf 5839151127)) (node (lf 16443662515) (lf 1153055654421626892) (lf 16443662515) (lf 16443662515))) (node (node (lf 3020038157) (lf 109962102112272) (lf 3020038157) (lf 3020038157)) (node (lf 99517816152213) (lf 8264916056523206393896) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101321431) (lf 9372062992111659581512) (lf 15101321431) (lf 15101321431)) (node (lf 140204310421687) (lf 114360350015526) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 47832447049751) (lf 954863187500105782) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685058221) (lf 9298059827641410191404) (lf 12685058221) (lf 12685058221)) (node (lf 15638257831) (lf 16845471756) (lf 15638257831) (lf 15638257831)) (lf 9408965512754617893054)) (node (node (lf 125905692598437) (lf 1144050655733727352) (lf 125905692598437) (lf 125905692598437)) (node (lf 14027399365) (lf 8855401021365870575662) (lf 14027399365) (lf 14027399365)) (node (lf 1135039063399416036) (lf 76974940848136) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3195173))) (node (node (node (lf 13221798021) (lf 3342697) (lf 13221798021) (lf 13221798021)) (node (lf 8707709974640019669132) (lf 1144046255204073488) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8120885321) (lf 954873077803057216) (lf 8120885321) (lf 8120885321)) (node (lf 112434528969722038816768052) (lf 17181032462) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 9961448974183116652550) (lf 954852741804097566) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11437260579116744491030) (lf 116559507521576) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 17248821457) (lf 139653010145376) (lf 17248821457) (lf 17248821457)) (node (lf 8121131113) (lf 130855843250256) (lf 8121131113) (lf 8121131113))) (node (node (lf 100615985488019) (lf 131952334995520) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819292319) (lf 9150548925446248644652) (lf 12819292319) (lf 12819292319)) (node (lf 108807751488355205353373736) (lf 10403086356) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3162371)) (node (node (lf 30239724199943) (lf 954857684640038928) (lf 30239724199943) (lf 30239724199943)) (node (lf 1958097) (lf 954862082686713908) (lf 1958097) (lf 1958097)) (node (lf 140203907735787) (lf 7674593206973476683784) (lf 140203907735787) (lf 140203907735787)) (lf 3457325))) (node (node (node (lf 1237127) (lf 3277173) (lf 1237127) (lf 1237127)) (node (lf 16040583343) (lf 98966650126366) (lf 16040583343) (lf 16040583343)) (node (lf 1810643) (lf 1135023662652096576) (lf 1810643) (lf 1810643)) (node (lf 139104664330421) (lf 1153035863748902932) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1225023080250851336) (lf 94568939257900) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 499755) (lf 9298275998224501112872) (lf 499755) (lf 499755)) (node (lf 1990819) (lf 9372062998708729348180) (lf 1990819) (lf 1990819)) (node (lf 2089211) (lf 8560226106682844512324) (lf 2089211) (lf 2089211))) (node (node (lf 34636696838159) (lf 15033720928) (lf 34636696838159) (lf 34636696838159)) (node (lf 11953940565910847266882) (lf 9297969756748374245422) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 8855486620552901755048) (lf 1130533259983028262) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3211529)) (node (node (lf 1384489) (lf 98960341893136) (lf 1384489) (lf 1384489)) (node (lf 16174948553) (lf 136351522422836) (lf 16174948553) (lf 16174948553)) (node (lf 62129856946281) (lf 9076734907762302648328) (lf 62129856946281) (lf 62129856946281)) (lf 3375425)))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 1204357) (lf 1204357)) (node (lf 7181017131) (lf 123151745286160) (lf 7181017131) (lf 7181017131)) (node (lf 134704470319301) (lf 1144014369366474806) (lf 134704470319301) (lf 134704470319301)) (node (lf 141303419314385) (lf 17181016076) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 2885804043) (lf 3473791) (lf 2885804043) (lf 2885804043)) (node (lf 16308936883) (lf 136350046027806) (lf 16308936883) (lf 16308936883)) (node (lf 1024093) (lf 8855392028460266979400) (lf 1024093) (lf 1024093)) (node (lf 113039213253971786519593046) (lf 127554355527716) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 14295408787) (lf 98966985769012) (lf 14295408787) (lf 14295408787)) (node (lf 9224227824150015983770) (lf 8264961094718503436332) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16443547813) (lf 16845438984) (lf 16443547813) (lf 16443547813)) (node (lf 14093884496544902398014) (lf 1153052362060709992) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1466531) (lf 1080987066810892384) (lf 1466531) (lf 1466531)) (node (lf 1892487) (lf 116559910174766) (lf 1892487) (lf 1892487)) (node (lf 68726792429613) (lf 1130534361507938372) (lf 68726792429613) (lf 68726792429613)) (lf 3375389))) (node (node (node (lf 2483200005) (lf 3539297) (lf 2483200005) (lf 2483200005)) (node (lf 11068532857727317475340) (lf 17046683664) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12618104422856248672278) (lf 9298113876334496874550) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9224480056519836713138) (lf 7674521152677973508110) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 94567463469188) (lf 116553869975568) (lf 94567463469188) (lf 94567463469188)) (node (lf 134702859460773) (lf 8264952085320225423400) (lf 134702859460773) (lf 134702859460773)) (node (lf 17114587351) (lf 131955623329876) (lf 17114587351) (lf 17114587351)) (node (lf 140204310192311) (lf 17181229094) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10256777044239291965458) (lf 1116992774085738550) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1564735) (lf 123156845821996) (lf 1564735) (lf 1564735)) (node (lf 2023655) (lf 1071941932861472780) (lf 2023655) (lf 2023655)) (lf 141304358969585)) (node (node (lf 125906229502117) (lf 900806791724777488) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027399305) (lf 9298167915131978907694) (lf 14027399305) (lf 14027399305)) (node (lf 1135037413930598572) (lf 1152998479547695112) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3211559))) (node (node (node (lf 1543577607) (lf 3260781) (lf 1543577607) (lf 1543577607)) (node (lf 61026049777679) (lf 92369580261406) (lf 61026049777679) (lf 61026049777679)) (node (lf 8120967241) (lf 1135017065582231616) (lf 8120967241) (lf 8120967241)) (node (lf 136905641320629) (lf 9076734911060837531662) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11745222795) (lf 1116982328389730334) (lf 11745222795) (lf 11745222795)) (node (lf 11437512784544503480342) (lf 136350717116456) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 942181) (lf 138555109113976) (lf 942181) (lf 942181)) (node (lf 141303956300009) (lf 129757942218856) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 7896026205551422750854) (lf 13422362659) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 17114325151) (lf 9298167914032467279916) (lf 17114325151) (lf 17114325151)) (node (lf 136904835915945) (lf 16845553686) (lf 136904835915945) (lf 136904835915945)) (lf 3227907)) (node (node (lf 88859811120682653817520134) (lf 810743593928343568) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16040681615) (lf 1135006070465888308) (lf 16040681615) (lf 16040681615)) (node (lf 17114734831) (lf 114358336749576) (lf 17114734831) (lf 17114734831)) (lf 3277107))) (node (node (node (lf 40133315338247) (lf 3342711) (lf 40133315338247) (lf 40133315338247)) (node (lf 8781505959233624260750) (lf 9297969747952281223198) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1827027) (lf 1117010363385823296) (lf 1827027) (lf 1827027)) (node (lf 9298276040563618382004) (lf 8560027923010472411158) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 3422740499) (lf 954857689941966892) (lf 3422740499) (lf 3422740499)) (node (lf 11585104751533025017898) (lf 7895990184446622285868) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 7852597349) (lf 9371954913417183887446) (lf 7852597349) (lf 7852597349)) (node (lf 68727329366109) (lf 9003056050843736145988) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1288081174635470862) (lf 16107044931) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 11953940565910645915652) (lf 100067235512366) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449976939) (lf 16845930564) (lf 7449976939) (lf 7449976939)) (lf 3244301)) (node (node (lf 57727112224777) (lf 1008905279020367888) (lf 57727112224777) (lf 57727112224777)) (node (lf 1728595) (lf 8855392017465150701620) (lf 1728595) (lf 1728595)) (node (lf 1657386792662171728) (lf 1153049057083326472) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3506497)))) (node (node (node (node (lf 1335431) (lf 3342681) (lf 1335431) (lf 1335431)) (node (lf 11745468587) (lf 13422362640) (lf 11745468587) (lf 11745468587)) (node (lf 134704470204565) (lf 9150485880549023481910) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445818464107210014928) (lf 8560226075896518934540) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 11476787339) (lf 1335363) (lf 11476787339) (lf 11476787339)) (node (lf 8929043885775664726162) (lf 9298113863140357341214) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 138553499295956) (lf 9150548940839411433544) (lf 138553499295956) (lf 138553499295956)) (node (lf 136905775538359) (lf 17181212708) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 117110136283269) (lf 963869287243235380) (lf 117110136283269) (lf 117110136283269)) (node (lf 532541) (lf 1080958476085624876) (lf 532541) (lf 532541)) (node (lf 7986815079) (lf 1130517864806744072) (lf 7986815079) (lf 7986815079)) (node (lf 141304358953183) (lf 1153055660864077932) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 55528894308389) (lf 1135030259721961507) (lf 55528894308389) (lf 55528894308389)) (node (lf 57729796874309) (lf 136351119769646) (lf 57729796874309) (lf 57729796874309)) (node (lf 13429788193594314358828) (lf 1044949473161969744) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3490077))) (node (node (node (lf 10000343173) (lf 3260771) (lf 10000343173) (lf 10000343173)) (node (lf 11611234445) (lf 1117009263874179088) (lf 11611234445) (lf 11611234445)) (node (lf 16577716439) (lf 9371909859828724056118) (lf 16577716439) (lf 16577716439)) (node (lf 68727597867093) (lf 1153011674090078222) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 17043571204107) (lf 138549404860432) (lf 17043571204107) (lf 17043571204107)) (node (lf 1098981675319574676) (lf 8264961092519480180776) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 17114587295) (lf 123159664394326) (lf 17114587295) (lf 17114587295)) (node (lf 9372063017957968232630) (lf 1153049059096592422) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 12282159251) (lf 524323) (lf 12282159251) (lf 12282159251)) (node (lf 8523358271) (lf 139649520484396) (lf 8523358271) (lf 8523358271)) (node (lf 66528037642341) (lf 10403037198) (lf 66528037642341) (lf 66528037642341)) (lf 141304224751841)) (node (node (lf 8412490009117514285188) (lf 92363272028176) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1044949476249731208) (lf 9372026949020989390894) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 62129856929839) (lf 1152999579059339272) (lf 62129856929839) (lf 62129856929839)) (lf 3457321))) (node (node (node (lf 2617434119) (lf 3211631) (lf 2617434119) (lf 2617434119)) (node (lf 11142328850567594852366) (lf 8264916051025648255006) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1549304248285167688) (lf 16107044928) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 139104933028069) (lf 6051207677487115059220) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11745353871) (lf 92369916002344) (lf 11745353871) (lf 11745353871)) (node (lf 135801968320663) (lf 8265096200508301541416) (lf 135801968320663) (lf 135801968320663)) (node (lf 1925349) (lf 9371909876321398472788) (lf 1925349) (lf 1925349)) (node (lf 140754200477940) (lf 17181769832) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10067542152) (lf 1080973872671359048) (lf 10067542152) (lf 10067542152)) (node (lf 175926223028284) (lf 9298276000423524368428) (lf 175926223028284) (lf 175926223028284)) (node (lf 136904835899561) (lf 16845668388) (lf 136904835899561) (lf 136904835899561)) (lf 3326211)) (node (node (lf 100616656707719) (lf 11677319184) (lf 100616656707719) (lf 100616656707719)) (node (lf 1712209) (lf 8855337974269622157364) (lf 1712209) (lf 1712209)) (node (lf 140203773485231) (lf 7674728314962298044424) (lf 140203773485231) (lf 140203773485231)) (lf 3359031))) (node (node (node (lf 9740205152082650513412) (lf 3187075) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16174653609) (lf 10603724830) (lf 16174653609) (lf 16174653609)) (node (lf 1728715) (lf 1135030259721961536) (lf 1728715) (lf 1728715)) (node (lf 2023543) (lf 107762206408726) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 1144008874291871788) (lf 12013723795) (lf 12013723795)) (node (lf 1548443) (lf 9297942734051098345516) (lf 1548443) (lf 1548443)) (node (lf 7852564549) (lf 9298240000213807661152) (lf 7852564549) (lf 7852564549)) (node (lf 14020088513050138345532) (lf 1153056757691367492) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12819095695) (lf 16912449603) (lf 12819095695) (lf 12819095695)) (node (lf 125908377182341) (lf 8855256906177794457646) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449960491) (lf 15838961772) (lf 7449960491) (lf 7449960491)) (lf 3260687)) (node (node (lf 1333122667058069512) (lf 1144013269854748688) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 14430150867) (lf 8265105214304626065460) (lf 14430150867) (lf 14430150867)) (node (lf 141303419363565) (lf 1153056753664835592) (lf 141303419363565) (lf 141303419363565)) (lf 3195205))))) (node (node (node (node (node (lf 286727) (lf 3162443) (lf 286727) (lf 286727)) (node (lf 15637749927) (lf 1008906378532012048) (lf 15637749927) (lf 15637749927)) (node (lf 16309182611) (lf 9298239976024551850036) (lf 16309182611) (lf 16309182611)) (node (lf 17248952559) (lf 7674512144379207122956) (lf 17248952559) (lf 17248952559))) (node (node (lf 11342520453) (lf 3441021) (lf 11342520453) (lf 11342520453)) (node (lf 16107536552) (lf 9150485867354883948574) (lf 16107536552) (lf 16107536552)) (node (lf 9224371956932425629850) (lf 117661166649416) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 66528440148023) (lf 8707908120375079010326) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 3556941843) (lf 11677491246) (lf 3556941843) (lf 3556941843)) (node (lf 2056383) (lf 8264952087519248678956) (lf 2056383) (lf 2056383)) (node (lf 16443580645) (lf 9298276037806919712880) (lf 16443580645) (lf 16443580645)) (node (lf 9445872513900345131228) (lf 1153051260938453072) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 303139) (lf 1008922875703066708) (lf 303139) (lf 303139)) (node (lf 125358554259588) (lf 11677466670) (lf 125358554259588) (lf 125358554259588)) (node (lf 9224444023324234301610) (lf 2097307) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3490065))) (node (node (node (lf 1089541) (lf 3539291) (lf 1089541) (lf 1089541)) (node (lf 15771984011) (lf 1144024264971190288) (lf 15771984011) (lf 15771984011)) (node (lf 1098999269653250196) (lf 131953610063926) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 7718199347) (lf 8707908114877520871436) (lf 7718199347) (lf 7718199347))) (node (node (lf 3020005387) (lf 100066497314832) (lf 3020005387) (lf 3020005387)) (node (lf 11363464594523139899412) (lf 9298275992726942973982) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 8523604055) (lf 9298239987019668127816) (lf 8523604055) (lf 8523604055)) (node (lf 136905775440055) (lf 1153049058962374692) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 47832446984211) (lf 100066497396790) (lf 47832446984211) (lf 47832446984211)) (node (lf 499757) (lf 7896107278036934131756) (lf 499757) (lf 499757)) (node (lf 16040927463) (lf 698136016963354636) (lf 16040927463) (lf 16040927463)) (lf 9445881521099734106302)) (node (node (lf 88255274414894044026257412) (lf 1135039058432458864) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5436416009) (lf 9150539919346505515054) (lf 5436416009) (lf 5436416009)) (node (lf 132507057823917) (lf 1130534364192292972) (lf 132507057823917) (lf 132507057823917)) (lf 3473695))) (node (node (node (lf 13221601413) (lf 3211625) (lf 13221601413) (lf 13221601413)) (node (lf 12684992653) (lf 1135030259721961488) (lf 12684992653) (lf 12684992653)) (node (lf 8120885333) (lf 9150666024534118629430) (lf 8120885333) (lf 8120885333)) (node (lf 68727329169461) (lf 127552879132686) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 25840603750411) (lf 89620801388574) (lf 25840603750411) (lf 25840603750411)) (node (lf 65424633258023) (lf 7896107275837910876200) (lf 65424633258023) (lf 65424633258023)) (node (lf 141302345474257) (lf 131956428636256) (lf 141302345474257) (lf 141302345474257)) (node (lf 66528440393833) (lf 17181474884) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12282159239) (lf 123151745286179) (lf 12282159239) (lf 12282159239)) (node (lf 8523341871) (lf 9371900847131911159852) (lf 8523341871) (lf 8523341871)) (node (lf 108807456308923179341512744) (lf 1130531059349127182) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 1157564759124345056)) (node (node (lf 25841275035655) (lf 1144006672784883728) (lf 25841275035655) (lf 25841275035655)) (node (lf 1712331) (lf 8855256909476329340980) (lf 1712331) (lf 1712331)) (node (lf 69826438291503) (lf 8707601867903835865096) (lf 69826438291503) (lf 69826438291503)) (lf 3326251))) (node (node (node (lf 11208351879) (lf 3482023) (lf 11208351879) (lf 11208351879)) (node (lf 11745419407) (lf 9371729702649489375262) (lf 11745419407) (lf 11745419407)) (node (lf 1007691) (lf 1008922871206674496) (lf 1007691) (lf 1007691)) (node (lf 136905641074869) (lf 107762072190996) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 44531361882121) (lf 1134999476013858856) (lf 44531361882121) (lf 44531361882121)) (node (lf 1107989974220062870) (lf 9150593959243499175976) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1892515) (lf 9150666041026793046100) (lf 1892515) (lf 1892515)) (node (lf 1040507) (lf 135256305746036) (lf 1040507) (lf 1040507))) (node (node (lf 156136825651220) (lf 14362632278) (lf 156136825651220) (lf 156136825651220)) (node (lf 680003) (lf 7896017207143898185774) (lf 680003) (lf 680003)) (node (lf 136904835670185) (lf 16845684774) (lf 136904835670185) (lf 136904835670185)) (lf 3358983)) (node (node (lf 8486285992611741450374) (lf 1135002771930857488) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1513271052884049936) (lf 117659824472116) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 17114718383) (lf 8707800026287440527368) (lf 17114718383) (lf 17114718383)) (lf 3391803)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178833) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1044928033423917192) (lf 109955995140112) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5704818709) (lf 1008906378532094006) (lf 5704818709) (lf 5704818709)) (node (lf 141303419347153) (lf 7674593209172499939340) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1138699) (lf 3383707) (lf 1138699) (lf 1138699)) (node (lf 92487031301390908245950482) (lf 117658348077086) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 794717) (lf 138551887888456) (lf 794717) (lf 794717)) (node (lf 69826975162423) (lf 1153012775078117412) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 5704687637) (lf 1135002774548742190) (lf 5704687637) (lf 5704687637)) (node (lf 1400987) (lf 7379517379178834346028) (lf 1400987) (lf 1400987)) (node (lf 15906676933) (lf 1130493675550572552) (lf 15906676933) (lf 15906676933)) (node (lf 9335178535360133824700) (lf 8781713156148537688168) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1351843) (lf 1117010366271782998) (lf 1351843) (lf 1351843)) (node (lf 15503909065) (lf 1144009971319963694) (lf 15503909065) (lf 15503909065)) (node (lf 68727060930661) (lf 1044942876092203076) (lf 68727060930661) (lf 68727060930661)) (lf 3211543))) (node (node (node (lf 4630585349) (lf 3473761) (lf 4630585349) (lf 4630585349)) (node (lf 59926403915789) (lf 16107044880) (lf 59926403915789) (lf 59926403915789)) (node (lf 7986667543) (lf 8265096208204882935862) (lf 7986667543) (lf 7986667543)) (node (lf 16577880275) (lf 8781316789903305113614) (lf 16577880275) (lf 16577880275))) (node (node (lf 3020005381) (lf 286736) (lf 3020005381) (lf 3020005381)) (node (lf 134702322573477) (lf 783718698434543656) (lf 134702322573477) (lf 134702322573477)) (node (lf 1843423) (lf 9372081006510169096264) (lf 1843423) (lf 1843423)) (node (lf 135805995245751) (lf 127554489745446) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 47832446984199) (lf 1008906378532012067) (lf 47832446984199) (lf 47832446984199)) (node (lf 16980091061) (lf 9371846803936382615596) (lf 16980091061) (lf 16980091061)) (node (lf 16577847527) (lf 936833944040112140) (lf 16577847527) (lf 16577847527)) (lf 141304359002361)) (node (node (lf 99517145063557) (lf 1144052854756982908) (lf 99517145063557) (lf 99517145063557)) (node (lf 15638012101) (lf 9150548926545760272430) (lf 15638012101) (lf 15638012101)) (node (lf 9298240007368016167084) (lf 7674476113383164837896) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3260709))) (node (node (node (lf 7231862348606289805445) (lf 3178861) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1433647) (lf 1135043453861691408) (lf 1433647) (lf 1433647)) (node (lf 6510256201) (lf 1008916274136809536) (lf 6510256201) (lf 6510256201)) (node (lf 112434676557187076642734132) (lf 8560172033800502018062) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 9961448981879698046982) (lf 963859941058854942) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11437512784544503578662) (lf 117659019165736) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1153045214564942032) (lf 136355548954736) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 1693419988264583272) (lf 134154378182736) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 118209782145171) (lf 136350381572160) (lf 118209782145171) (lf 118209782145171)) (node (lf 17114325175) (lf 9371909854331165917228) (lf 17114325175) (lf 17114325175)) (node (lf 136905372803303) (lf 16845537300) (lf 136905372803303) (lf 136905372803303)) (lf 3187075)) (node (node (lf 56628540203047) (lf 1008900880973791248) (lf 56628540203047) (lf 56628540203047)) (node (lf 1712271) (lf 1008905279020466228) (lf 1712271) (lf 1712271)) (node (lf 16175194347) (lf 8707610875103090622472) (lf 16175194347) (lf 16175194347)) (lf 3506477))) (node (node (node (lf 1368199) (lf 3309941) (lf 1368199) (lf 1368199)) (node (lf 16040452239) (lf 7822230222052832739358) (lf 16040452239) (lf 16040452239)) (node (lf 1810635) (lf 1144030862041055296) (lf 1810635) (lf 1810635)) (node (lf 134705544077493) (lf 8707908119275567382548) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1225023080250834952) (lf 11543085091) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 516147) (lf 6641611587432091074604) (lf 516147) (lf 516147)) (node (lf 1089999768121016482) (lf 9372081013107238862932) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 2056435) (lf 8707800059272789360708) (lf 2056435) (lf 2056435))) (node (node (lf 52228882882575) (lf 15033172035) (lf 52228882882575) (lf 52228882882575)) (node (lf 11953868501719538221060) (lf 9371756733043346669614) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9150634525732254580904) (lf 1130537658029604902) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3293449)) (node (node (lf 22542605918217) (lf 900818886352863248) (lf 22542605918217) (lf 22542605918217)) (node (lf 16175079633) (lf 138550545711156) (lf 16175079633) (lf 16175079633)) (node (lf 62129856946257) (lf 1153035862943596552) (lf 62129856946257) (lf 62129856946257)) (lf 3408193)))) (node (node (node (node (lf 1335429) (lf 3178841) (lf 1335429) (lf 1335429)) (node (lf 3154468875) (lf 136347495432208) (lf 3154468875) (lf 3154468875)) (node (lf 117112149942421) (lf 109963377180726) (lf 117112149942421) (lf 117112149942421)) (node (lf 17248952553) (lf 7674728317161321299980) (lf 17248952553) (lf 17248952553))) (node (node (lf 5033287691) (lf 3506559) (lf 5033287691) (lf 5033287691)) (node (lf 12282388627) (lf 138549069316126) (lf 12282388627) (lf 12282388627)) (node (lf 15101305045) (lf 9371900862525073948744) (lf 15101305045) (lf 15101305045)) (node (lf 113038991888536552793096246) (lf 130852890460196) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 12147925125) (lf 12080930868) (lf 12147925125) (lf 12147925125)) (node (lf 1548349) (lf 11543248940) (lf 1548349) (lf 1548349)) (node (lf 15369543845) (lf 882790748243132424) (lf 15369543845) (lf 15369543845)) (node (lf 14093884496544365527102) (lf 1153055660595642472) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1351717) (lf 1117015860944044067) (lf 1351717) (lf 1351717)) (node (lf 126458200129670) (lf 117659421818926) (lf 126458200129670) (lf 126458200129670)) (node (lf 13429734148749317144620) (lf 1130537660042870852) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3391773))) (node (node (node (lf 4630683653) (lf 3162467) (lf 4630683653) (lf 4630683653)) (node (lf 11068532865973856059404) (lf 963886874261880848) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16577650899) (lf 9371900852629469298742) (lf 16577650899) (lf 16577650899)) (node (lf 2007157) (lf 6125057700878335901710) (lf 2007157) (lf 2007157))) (node (node (lf 11543879818) (lf 116559171977232) (lf 11543879818) (lf 11543879818)) (node (lf 134702322458773) (lf 9150395800859894513704) (lf 134702322458773) (lf 134702322458773)) (node (lf 14967038111) (lf 136353669906516) (lf 14967038111) (lf 14967038111)) (node (lf 135805189939383) (lf 8560226090190170095654) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10256777044238822162438) (lf 1135007172595253302) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362592311) (lf 131952938975276) (lf 4362592311) (lf 4362592311)) (node (lf 16577781927) (lf 1130537656284774412) (lf 16577781927) (lf 16577781927)) (lf 141304358969569)) (node (node (lf 125905692565637) (lf 10603446288) (lf 125905692565637) (lf 125905692565637)) (node (lf 15638012041) (lf 9371954891426951331886) (lf 15638012041) (lf 15638012041)) (node (lf 1135039063399366828) (lf 78074452492296) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3260711))) (node (node (node (lf 2617319431) (lf 3309933) (lf 2617319431) (lf 2617319431)) (node (lf 11142112669538808283150) (lf 9371702681051725103134) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12691900407449786155080) (lf 14227767360) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 139104664576213) (lf 1153035863346249742) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 96217938911367) (lf 1134996726899245086) (lf 96217938911367) (lf 96217938911367)) (node (lf 100617327796375) (lf 138549740404776) (lf 100617327796375) (lf 100617327796375)) (node (lf 942187) (lf 139654620758136) (lf 942187) (lf 942187)) (node (lf 141303956283625) (lf 130857453863016) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1237141) (lf 13422362691) (lf 1237141) (lf 1237141)) (node (lf 175926223028284) (lf 9371954890327439704108) (lf 175926223028284) (lf 175926223028284)) (node (lf 136905372803301) (lf 1130494776941264932) (lf 136905372803301) (lf 136905372803301)) (lf 3260675)) (node (node (lf 88859811120685952352403462) (lf 819750793317302288) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1826959) (lf 109963242962996) (lf 1826959) (lf 1826959)) (node (lf 140203907735727) (lf 127552476479496) (lf 140203907735727) (lf 140203907735727)) (lf 3309875))) (node (node (node (lf 40133315338245) (lf 3375481) (lf 40133315338245) (lf 40133315338245)) (node (lf 11745468585) (lf 100066161770526) (lf 11745468585) (lf 11745468585)) (node (lf 1827019) (lf 1144031961552699456) (lf 1827019) (lf 1827019)) (node (lf 9150688575524852891828) (lf 8781388851895389683734) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 5570224147) (lf 1008900885470511148) (lf 5570224147) (lf 5570224147)) (node (lf 1564861) (lf 8264925065921484406828) (lf 1564861) (lf 1564861)) (node (lf 7047258181) (lf 9150666042126304673878) (lf 7047258181) (lf 7047258181)) (node (lf 68727329366077) (lf 1153049061109858372) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10671546511) (lf 16644333688) (lf 10671546511) (lf 10671546511)) (node (lf 125908377215173) (lf 7822239238048180518958) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315742795) (lf 16846028880) (lf 7315742795) (lf 7315742795)) (lf 3162383)) (node (node (lf 1333088032240467976) (lf 1080962874132037648) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 5839167571) (lf 9150539922645040398388) (lf 5839167571) (lf 5839167571)) (node (lf 1657386792662138960) (lf 9003074032256896827400) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 3522881)))) (node (node (node (node (lf 1204363) (lf 3359067) (lf 1204363) (lf 1204363)) (node (lf 11611234443) (lf 954873077803057168) (lf 11611234443) (lf 11611234443)) (node (lf 1098999269653364932) (lf 9371846809433940754486) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1990771) (lf 8781587004781436207116) (lf 1990771) (lf 1990771))) (node (node (lf 13624270987) (lf 116559171977283) (lf 13624270987) (lf 13624270987)) (node (lf 1482805) (lf 8855401012569777553438) (lf 1482805) (lf 1482805)) (node (lf 1826911) (lf 9371909869724328706120) (lf 1826911) (lf 1826911)) (node (lf 140204444672231) (lf 8560172045895129923620) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 954862087049461892) (lf 1008905283517022260) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8389140541) (lf 1116987273641459756) (lf 8389140541) (lf 8389140541)) (node (lf 7047274535) (lf 1044920334828765192) (lf 7047274535) (lf 7047274535)) (node (lf 141304358953151) (lf 1153056760509939822) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 55528894341157) (lf 1135030262339436640) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047028805) (lf 138550143057966) (lf 7047028805) (lf 7047028805)) (node (lf 139104396091627) (lf 1130531063778312272) (lf 139104396091627) (lf 139104396091627)) (lf 3522845))) (node (node (node (lf 11074084997) (lf 3309923) (lf 11074084997) (lf 11074084997)) (node (lf 15906218155) (lf 1135023662652096528) (lf 15906218155) (lf 15906218155)) (node (lf 16577650839) (lf 8855446061760190873654) (lf 16577650839) (lf 16577650839)) (node (lf 68727597867061) (lf 91268994875406) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 25839664226315) (lf 139648916504592) (lf 25839664226315) (lf 25839664226315)) (node (lf 1098977826827436180) (lf 11274813480) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1843297) (lf 131955757547606) (lf 1843297) (lf 1843297)) (node (lf 9150697582724241866934) (lf 114362363281476) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429642899) (lf 1335360) (lf 14429642899) (lf 14429642899)) (node (lf 4228309039) (lf 7896161321232462676012) (lf 4228309039) (lf 4228309039)) (node (lf 66528037642313) (lf 16845488142) (lf 66528037642313) (lf 66528037642313)) (lf 141304224686305)) (node (node (lf 8412526037914533249156) (lf 11274616848) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1486246156182241290) (lf 9298276001523035996206) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 69826572574823) (lf 8707529810309797806088) (lf 69826572574823) (lf 69826572574823)) (lf 3162411))) (node (node (node (lf 9666265043505212620807) (lf 3285391) (lf 9666265043505212620807) (lf 9666265043505212620807)) (node (lf 11142328850567594819598) (lf 9150359766565317345310) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1549304248956256328) (lf 16643981376) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 139104933028053) (lf 90169885884436) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 783713206178758790) (lf 900812295390167080) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 855784546461073558) (lf 9150539916047970631720) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1990885) (lf 8855446078252865290324) (lf 1990885) (lf 1990885)) (node (lf 136905708437736) (lf 130857722298476) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1302683) (lf 1135017068199903304) (lf 1302683) (lf 1302683)) (node (lf 21475369022) (lf 9372062976718496792620) (lf 21475369022) (lf 21475369022)) (node (lf 128108474212521) (lf 1130511269615927332) (lf 128108474212521) (lf 128108474212521)) (lf 3449251)) (node (node (lf 100617059360903) (lf 954858784151683088) (lf 100617059360903) (lf 100617059360903)) (node (lf 62128917192777) (lf 9150485879449511854132) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040943791) (lf 8560172030501967134728) (lf 16040943791) (lf 16040943791)) (lf 3408183))) (node (node (node (lf 9740205152083120300038) (lf 3219847) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11678351528) (lf 963857187447767070) (lf 11678351528) (lf 11678351528)) (node (lf 2056403) (lf 1144037459110920256) (lf 2056403) (lf 2056403)) (node (lf 69827109511283) (lf 114359276273686) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 14161207443) (lf 819750800632234030) (lf 14161207443) (lf 14161207443)) (node (lf 2056381) (lf 9371729710346070769708) (lf 2056381) (lf 2056381)) (node (lf 7852564517) (lf 9372026976508780085344) (lf 7852564517) (lf 7852564517)) (node (lf 114852565098911132447113276) (lf 8707908152260916215888) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8191210140077751713934) (lf 17046683683) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125358554284229) (lf 9150404811357684154414) (lf 125358554284229) (lf 125358554284229)) (node (lf 16040960235) (lf 16846258284) (lf 16040960235) (lf 16040960235)) (lf 3293455)) (node (node (lf 11342766245) (lf 100059853537296) (lf 11342766245) (lf 11342766245)) (node (lf 16309199059) (lf 8855446060660679245876) (lf 16309199059) (lf 16309199059)) (node (lf 132507192107217) (lf 78074720927756) (lf 132507192107217) (lf 132507192107217)) (lf 3227973))))) (node (node (node (node (node (lf 548871) (lf 3244363) (lf 548871) (lf 548871)) (node (lf 11342749833) (lf 1080963973643681808) (lf 11342749833) (lf 11342749833)) (node (lf 1089988771796639890) (lf 9372062981116543303732) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16175194321) (lf 7231862344203410636812) (lf 16175194321) (lf 16175194321))) (node (node (lf 13490004101) (lf 3506557) (lf 13490004101) (lf 13490004101)) (node (lf 1466419) (lf 9298059819944828796958) (lf 1466419) (lf 1466419)) (node (lf 1810525) (lf 123158724870216) (lf 1810525) (lf 1810525)) (node (lf 69826975260759) (lf 91270471270436) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 5704425491) (lf 954858789453594670) (lf 5704425491) (lf 5704425491)) (node (lf 1466539) (lf 9297969755648862617644) (lf 1466539) (lf 1466539)) (node (lf 15638241477) (lf 9372063014101892137072) (lf 15638241477) (lf 15638241477)) (node (lf 9445872513900345131196) (lf 1153052360450097232) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 319523) (lf 1117009266760155220) (lf 319523) (lf 319523)) (node (lf 1761481) (lf 963865983540789294) (lf 1761481) (lf 1761481)) (node (lf 1941613) (lf 2097275) (lf 1941613) (lf 1941613)) (lf 3178773))) (node (node (node (lf 872488965) (lf 3318163) (lf 872488965) (lf 872488965)) (node (lf 8633859947400709554314) (lf 14227767312) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1761367) (lf 136351656640566) (lf 1761367) (lf 1761367)) (node (lf 16577896691) (lf 9003056020057410568204) (lf 16577896691) (lf 16577896691))) (node (node (lf 1140957189) (lf 10939269136) (lf 1140957189) (lf 1140957189)) (node (lf 11363716799950764785700) (lf 774711499179786280) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 6376054815) (lf 9372026963314640552008) (lf 6376054815) (lf 6376054815)) (node (lf 136905775308983) (lf 1153055656032239652) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 30238650327047) (lf 12215148598) (lf 30238650327047) (lf 30238650327047)) (node (lf 8389107757) (lf 8855337969871575646252) (lf 8389107757) (lf 8389107757)) (node (lf 16577798375) (lf 1130484879725854732) (lf 16577798375) (lf 16577798375)) (lf 9445881521099733975230)) (node (node (lf 99517413531813) (lf 1144046257687216240) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729796874249) (lf 9298113871936450363438) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104396091565) (lf 1130537662727225452) (lf 139104396091565) (lf 139104396091565)) (lf 3490079))) (node (node (node (lf 11074183301) (lf 3228009) (lf 11074183301) (lf 11074183301)) (node (lf 15906349229) (lf 1144037459110920208) (lf 15906349229) (lf 15906349229)) (node (lf 6510272585) (lf 9372026953419035902006) (lf 6510272585) (lf 6510272585)) (node (lf 112434676557187077582389332) (lf 134149948997646) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 25840603750407) (lf 10940039198) (lf 25840603750407) (lf 25840603750407)) (node (lf 65424633258007) (lf 8265042157312772997160) (lf 65424633258007) (lf 65424633258007)) (node (lf 15101305041) (lf 136354475212896) (lf 15101305041) (lf 15101305041)) (node (lf 8121147509) (lf 127557308317776) (lf 8121147509) (lf 8121147509))) (node (node (lf 14429642887) (lf 123156241842240) (lf 14429642887) (lf 14429642887)) (node (lf 8523341855) (lf 8265105209906579554348) (lf 8523341855) (lf 8523341855)) (node (lf 108807751456828358694338600) (lf 1130533258372415502) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 1157564758855909600)) (node (node (lf 30239321546759) (lf 810742494416699408) (lf 30239321546759) (lf 30239321546759)) (node (lf 14027415695) (lf 900818886352961588) (lf 14027415695) (lf 14027415695)) (node (lf 13503521126143666995246) (lf 1153011673687425032) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3375405))) (node (node (node (lf 1171591) (lf 3178869) (lf 1171591) (lf 1171591)) (node (lf 16040452263) (lf 6715425577628246376478) (lf 16040452263) (lf 16040452263)) (node (lf 12765696389844770111562) (lf 1080980466318344256) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 139104664461525) (lf 114359142055956) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1224988445433233416) (lf 1144006675268616232) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9076653868811560468630) (lf 9298167911833444024360) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990891) (lf 9298239993616737894484) (lf 1990891) (lf 1990891)) (node (lf 1007731) (lf 17181868148) (lf 1007731) (lf 1007731))) (node (node (lf 156136825651212) (lf 14362001475) (lf 156136825651212) (lf 156136825651212)) (node (lf 1613893) (lf 8264952088618760306734) (lf 1613893) (lf 1613893)) (node (lf 9150666052579048063176) (lf 1130511269750145062) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3490055)) (node (node (lf 8486322021408760414342) (lf 1144009971319816208) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12396716473473078722576) (lf 123157382692916) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 9372026984762366017710) (lf 8781587002582412951560) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3506491)))) (node (node (node (node (lf 1106053) (lf 3244369) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 524304) (lf 1400875) (lf 1400875)) (node (lf 7852433429) (lf 1080963973643763766) (lf 7852433429) (lf 7852433429)) (node (lf 17248952557) (lf 107761535320076) (lf 17248952557) (lf 17248952557))) (node (node (lf 1006739467) (lf 3408255) (lf 1006739467) (lf 1006739467)) (node (lf 12282405043) (lf 123155906297886) (lf 12282405043) (lf 12282405043)) (node (lf 8389369941) (lf 139651399532616) (lf 8389369941) (lf 8389369941)) (node (lf 69826975031351) (lf 107763145932836) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10182981059645083369476) (lf 1144009973803499566) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 2056363) (lf 100067101294636) (lf 2056363) (lf 2056363)) (node (lf 15906676901) (lf 1130494775062216712) (lf 15906676901) (lf 15906676901)) (node (lf 2089087) (lf 9003074085033454960744) (lf 2089087) (lf 2089087))) (node (node (lf 1368227) (lf 1135024764781297750) (lf 1368227) (lf 1368227)) (node (lf 1892567) (lf 109962840309806) (lf 1892567) (lf 1892567)) (node (lf 62129722662957) (lf 1130531062973005892) (lf 62129722662957) (lf 62129722662957)) (lf 3277079))) (node (node (node (lf 1409392645) (lf 3490145) (lf 1409392645) (lf 1409392645)) (node (lf 11068316684945203691532) (lf 16643981328) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 65426781003799) (lf 8855392018564662329398) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577880243) (lf 6051207674188580175886) (lf 16577880243) (lf 16577880243))) (node (node (lf 9887652990688889487364) (lf 1335312) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 134702322573461) (lf 98967321215016) (lf 134702322573461) (lf 134702322573461)) (node (lf 17114603743) (lf 117661971955796) (lf 17114603743) (lf 17114603743)) (node (lf 140204310323415) (lf 130853024677926) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10256632915856606773254) (lf 1008906383028650038) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16980091053) (lf 116559775957036) (lf 16980091053) (lf 16980091053)) (node (lf 1958119) (lf 1044920335097200652) (lf 1958119) (lf 1958119)) (lf 141304359002353)) (node (node (lf 125906229469349) (lf 756691601501437968) (lf 125906229469349) (lf 125906229469349)) (node (lf 13490495625) (lf 9371909855430677545006) (lf 13490495625) (lf 13490495625)) (node (lf 1080994218402152620) (lf 9002641686692668473352) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3309861))) (node (node (node (lf 1105927) (lf 3195245) (lf 1105927) (lf 1105927)) (node (lf 25841409253391) (lf 1144052852273938448) (lf 25841409253391) (lf 25841409253391)) (node (lf 8120967253) (lf 1080973869248479296) (lf 8120967253) (lf 8120967253)) (node (lf 139104933028083) (lf 1153029266276384782) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 96217938911371) (lf 1080953531370700830) (lf 96217938911371) (lf 96217938911371)) (node (lf 11437512784544503578646) (lf 123156577386536) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 843877) (lf 138554572243056) (lf 843877) (lf 843877)) (node (lf 141303956300021) (lf 135253889826896) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 100615985488007) (lf 138549404860480) (lf 100615985488007) (lf 100615985488007)) (node (lf 12819226783) (lf 8855446056262632734764) (lf 12819226783) (lf 12819226783)) (node (lf 132506789404841) (lf 1130533258775068692) (lf 132506789404841) (lf 132506789404841)) (lf 3195139)) (node (node (lf 56628003266567) (lf 1135001672419213328) (lf 56628003266567) (lf 56628003266567)) (node (lf 1958091) (lf 1080962874132135988) (lf 1958091) (lf 1958091)) (node (lf 140203907735783) (lf 1153012773199069192) (lf 140203907735783) (lf 140203907735783)) (lf 3359023))) (node (node (node (lf 1122313) (lf 3211639) (lf 1122313) (lf 1122313)) (node (lf 96218744414351) (lf 8855247890182446678046) (lf 96218744414351) (lf 96218744414351)) (node (lf 2056413) (lf 1008923970718318656) (lf 2056413) (lf 2056413)) (node (lf 9298276040563618513108) (lf 1153049057888632852) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1204243) (lf 11544059948) (lf 1204243) (lf 1204243)) (node (lf 516139) (lf 95669054717996) (lf 516139) (lf 516139)) (node (lf 1876069) (lf 9150593984532266614870) (lf 1876069) (lf 1876069)) (node (lf 2056427) (lf 9002947964452679057476) (lf 2056427) (lf 2056427))) (node (node (lf 1288063580368977934) (lf 16107044899) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 11953940559313576148996) (lf 819750793988456494) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9150666052579047833768) (lf 140754334040102) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3326217)) (node (node (lf 57727112241189) (lf 12080021520) (lf 57727112241189) (lf 57727112241189)) (node (lf 132506252353737) (lf 139650057355316) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856913489) (lf 8707908112678497615880) (lf 62129856913489) (lf 62129856913489)) (lf 3440961)))) (node (node (node (node (lf 1138823) (lf 3211609) (lf 1138823) (lf 1138823)) (node (lf 7181033515) (lf 138546787123216) (lf 7181033515) (lf 7181033515)) (node (lf 134705007206597) (lf 7896107283534492270646) (lf 134705007206597) (lf 134705007206597)) (node (lf 16175145169) (lf 8560172032700990390284) (lf 16175145169) (lf 16175145169))) (node (node (lf 9597722763) (lf 3539327) (lf 9597722763) (lf 9597722763)) (node (lf 16308953267) (lf 139648580960286) (lf 16308953267) (lf 16308953267)) (node (lf 16980386013) (lf 8265105225299742343240) (lf 16980386013) (lf 16980386013)) (node (lf 140204444672243) (lf 134151425392676) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 14295408773) (lf 12080144436) (lf 14295408773) (lf 14295408773)) (node (lf 4362575925) (lf 954857684640202796) (lf 4362575925) (lf 4362575925)) (node (lf 9003074085041038983332) (lf 1130511267736879112) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 115457101795695841518534718) (lf 1153056760107286632) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 29140078370853) (lf 1117015863829921888) (lf 29140078370853) (lf 29140078370853)) (node (lf 1646665) (lf 123156980039726) (lf 1646665) (lf 1646665)) (node (lf 13429788193594314407980) (lf 140750642962500) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3440925))) (node (node (node (lf 4630814725) (lf 3195235) (lf 4630814725) (lf 4630814725)) (node (lf 11068532865973856010252) (lf 1008922871206674448) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 14430134423) (lf 8265105215404137693238) (lf 14430134423) (lf 14430134423)) (node (lf 68727329415221) (lf 90169483231246) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 11543879812) (lf 123156241842192) (lf 11543879812) (lf 11543879812)) (node (lf 846776247694688404) (lf 9297969753449839362088) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 2089183) (lf 138552693194836) (lf 2089183) (lf 2089183)) (node (lf 9372063017957968363734) (lf 1153035864956862502) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 10256777044239291965446) (lf 1144014371850010678) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4362592303) (lf 136350985551916) (lf 4362592303) (lf 4362592303)) (node (lf 1892519) (lf 1130538755796418572) (lf 1892519) (lf 1892519)) (lf 141304358904033)) (node (node (lf 125906229436549) (lf 810740295393411088) (lf 125906229436549) (lf 125906229436549)) (node (lf 128107132035269) (lf 9150666020136072118318) (lf 128107132035269) (lf 128107132035269)) (node (lf 1957999) (lf 7674485120582419595272) (lf 1957999) (lf 1957999)) (lf 3309863))) (node (node (node (lf 1543626759) (lf 3342701) (lf 1543626759) (lf 1543626759)) (node (lf 11142328850567594852390) (lf 7379472335485979164702) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1549291054145634376) (lf 14362001472) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 139104664576181) (lf 8707908115977032499214) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10671480967) (lf 1144003926154002462) (lf 10671480967) (lf 10671480967)) (node (lf 135801968418967) (lf 139649252048936) (lf 135801968418967) (lf 135801968418967)) (node (lf 106994141370981130044981282) (lf 139654889193596) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1153058410315284712) (lf 134155988795496) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1237129) (lf 963880277192015907) (lf 1237129) (lf 1237129)) (node (lf 175926223028284) (lf 9150666019036560490540) (lf 175926223028284) (lf 175926223028284)) (node (lf 132506789388457) (lf 11007123492) (lf 132506789388457) (lf 132506789388457)) (lf 3293443)) (node (node (lf 100617059377319) (lf 95661806960656) (lf 100617059377319) (lf 100617059377319)) (node (lf 1958031) (lf 7896107282434980642868) (lf 1958031) (lf 1958031)) (node (lf 16175194287) (lf 134149546344456) (lf 16175194287) (lf 16175194287)) (lf 3391797))) (node (node (node (lf 40134926016521) (lf 3424633) (lf 40134926016521) (lf 40134926016521)) (node (lf 16174669997) (lf 8264961087021922041886) (lf 16174669997) (lf 16174669997)) (node (lf 2056415) (lf 1080987063388209216) (lf 2056415) (lf 2056415)) (node (lf 9298262528114529304756) (lf 9076536757075279380502) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10134659219) (lf 1080958479508570156) (lf 10134659219) (lf 10134659219)) (node (lf 1548467) (lf 8855220876281263800364) (lf 1548467) (lf 1548467)) (node (lf 7047258149) (lf 9372026971011221946454) (lf 7047258149) (lf 7047258149)) (node (lf 14020088513050675347516) (lf 1153051260133146692) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12819095703) (lf 16643981379) (lf 12819095703) (lf 12819095703)) (node (lf 117111478853765) (lf 7896026214343152943150) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315742763) (lf 15570526312) (lf 7315742763) (lf 7315742763)) (lf 3211535)) (node (node (lf 1333122667058085924) (lf 1116991671687872528) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 7718215763) (lf 9298113875234985246772) (lf 7718215763) (lf 7718215763)) (node (lf 1657386792527921232) (lf 1153051256106614792) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 3547567)))) (node (node (node (node (lf 1335435) (lf 3391835) (lf 1335435) (lf 1335435)) (node (lf 15772000427) (lf 1080973869248479248) (lf 15772000427) (lf 15772000427)) (node (lf 990909030104334484) (lf 116560447045686) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986913395) (lf 9002947933666353479692) (lf 7986913395) (lf 7986913395))) (node (node (lf 7453250302387237781643) (lf 136350381572163) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 29140480991253) (lf 9371909846634584522782) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510338135) (lf 9150593976835685220424) (lf 6510338135) (lf 6510338135)) (node (lf 140204444672215) (lf 8781532974780047196196) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1237015) (lf 1116991674574110772) (lf 1237015) (lf 1237015)) (node (lf 4094074925) (lf 1135001672419377196) (lf 4094074925) (lf 4094074925)) (node (lf 7986864231) (lf 1130531058946473992) (lf 7986864231) (lf 7986864231)) (lf 141304358887615)) (node (node (lf 88253503491431971867082756) (lf 1135030259721961539) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4899512329) (lf 139649654702126) (lf 4899512329) (lf 4899512329)) (node (lf 132507057873069) (lf 140751448268880) (lf 132507057873069) (lf 132507057873069)) (lf 3359007))) (node (node (node (lf 13221568645) (lf 3342691) (lf 13221568645) (lf 13221568645)) (node (lf 12684992677) (lf 1144030862041055248) (lf 12684992677) (lf 12684992677)) (node (lf 1108007568553951382) (lf 9150593966940080570422) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528306044981) (lf 1153012773601722382) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 17043571204103) (lf 774708756708950046) (lf 17043571204103) (lf 17043571204103)) (node (lf 9002857884217955877012) (lf 1008898681950699560) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510338129) (lf 136353804124246) (lf 6510338129) (lf 6510338129)) (node (lf 9372063017957162926262) (lf 127556503011396) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10671546503) (lf 548928) (lf 10671546503) (lf 10671546503)) (node (lf 4228309023) (lf 8265096202707324796972) (lf 4228309023) (lf 4228309023)) (node (lf 66528037642281) (lf 882790748645785614) (lf 66528037642281) (lf 66528037642281)) (lf 141303956250849)) (node (node (lf 8412526040113556504708) (lf 1008898681950502928) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1925323) (lf 9372080992216517935150) (lf 1925323) (lf 1925323)) (node (lf 62129856897071) (lf 1153002877594271752) (lf 62129856897071) (lf 62129856897071)) (lf 3195179))) (node (node (node (lf 9597689991) (lf 3309935) (lf 9597689991) (lf 9597689991)) (node (lf 11745452199) (lf 95668115193886) (lf 11745452199) (lf 11745452199)) (node (lf 778333) (lf 16912449600) (lf 778333) (lf 778333)) (node (lf 139104933028021) (lf 8560027921910960783380) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9346855575561) (lf 11275624488) (lf 9346855575561) (lf 9346855575561)) (node (lf 1107989974220161190) (lf 9298113868637915480104) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1876131) (lf 9150593983432754987092) (lf 1876131) (lf 1876131)) (node (lf 140754200477928) (lf 135255768875116) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1269907) (lf 14228414548) (lf 1269907) (lf 1269907)) (node (lf 21475369020) (lf 9372080991117006307372) (lf 21475369020) (lf 21475369020)) (node (lf 136905372803273) (lf 1130531060825522212) (lf 136905372803273) (lf 136905372803273)) (lf 3482023)) (node (node (lf 127005875364007) (lf 1008901980485435408) (lf 127005875364007) (lf 127005875364007)) (node (lf 53331750363153) (lf 9298059832039456702516) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114718439) (lf 8707745983091911983112) (lf 17114718439) (lf 17114718439)) (lf 3424567))) (node (node (node (lf 9740205152083120300036) (lf 3375485) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 131953073684648) (lf 1008893184392560670) (lf 131953073684648) (lf 131953073684648)) (node (lf 1728667) (lf 1117024657037197376) (lf 1728667) (lf 1728667)) (node (lf 69827109511271) (lf 17181098006) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 14161436819) (lf 95668450885678) (lf 14161436819) (lf 14161436819)) (node (lf 1564851) (lf 810742495222071340) (lf 1564851) (lf 1564851)) (node (lf 6778560549) (lf 9298276029010826690656) (lf 6778560549) (lf 6778560549)) (node (lf 141304224719085) (lf 9003056057440805912656) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1843359) (lf 17046986878) (lf 1843359) (lf 1843359)) (node (lf 116561655931012) (lf 9297978763947629002798) (lf 116561655931012) (lf 116561655931012)) (node (lf 15906726091) (lf 16846274670) (lf 15906726091) (lf 15906726091)) (lf 3375377)) (node (node (lf 92919941079177) (lf 900819985864507408) (lf 92919941079177) (lf 92919941079177)) (node (lf 14295916691) (lf 9150593965840568942644) (lf 14295916691) (lf 14295916691)) (node (lf 16175194349) (lf 9076437672385918910476) (lf 16175194349) (lf 16175194349)) (lf 3260741))))))
set_option maxRecDepth 524288 in
private def p32021 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7a629a81e89fe712541c24ff191221f7e43c87de9fdf025c0584fed82c202c27f5c3fd0c653fa60c8821d00453f9e00d84ec9dcb1b2c7724fe58f5a21ae42e886a9fc70a3c1894fe1831e14c42764fdf9fbe27e431d89f09fbf18f43208a3c9fbb21f43b54fdb8f62210a7ecc4ed0dda18b42424fd78a4a15a27eac00d0f5221ec3a54fd385e61fac44687e29fa306143d781a49f9f2dc41ac4fcd866e0d5a43bc31b06b11d763ae887686df0d841b741a1830a068237bc6e30ded3f263768fc89f970d8427a839b06dd3f2631484849f8f13d41ce85469f8b19ac3844fc3828612d40be40b789760d4c39440b5816a004405b4fc18dd612cc3598726800f0cdc0034fbf8cce19542764fbd863a122c24f8fab89823e9e1ad882f10621fca7d1c57d0e153e7e37484990cba1c327cec40f02c93dd61df86ef096e176439483010b091c2e37487090e16189c28584ec9d9f01241bf47518ed61d3e00687510e9d392626087151c7b3ccc4144e3386a21caa100c509040215aa718c4f70341350e1a68724800b001407280531a8639f2716c0490836351628883849a87001471844178826105c2424d3f897a0602586c18f0a5608140f246958d2a134c2a342d58a0a15a2002c00501ca015416a8eaa90db0a5c18947ab8a220df216ac0051c79097e33286dc80e70ec4038c5290729001e18e835a800b097c16d800701ca01c403980511c8614dc0c7804f04ca0f5c0f2820503fa3b2c1b3800500020b542f48e911d8e13dc28c8549108a1d443d580ab03410d9e76386c91d9d0b5600280011d223b1c27b85190a8e2114140875104520d9a12fc00701ca01440278fab1f19001e29b8051009e0f34003825f05aa3e321b3c7ab03410b560278149072a0eac720425f809e097c29b814902823e741ca425f8a6e013c0c781e704ea001c4368073014201440378d3f013f02ac5864007879a14dc0c7804f1f4e0e541e283eb000e3e340f281fd06ce0284037804f02aa04ec026802302c2027c10e8280800f14dc0278fa7072a0ec41f583cb078a0f347d182d503ae0b6c1b3807100e60284028806f009e001c000815502763924719825f09ea3dd428d85471c5a211420687510ff60dc212fc25f031e350c6a2809f1f3e008c026823f05093e9e050804f1f4e05247c64fa7870e05247d34e338d923912395c6eb0e5521b6072886d0586014c02a8051009e38c473c8e331f1938c602980511c613ebe0c6804b004521b616180e500aa0144027886d1f1a3aac1618fae90db0154072886d1c7a3aaa7ddc50706f93eb6286837c9f4314341c24e3d80aa014471e486d81ca01447d08faa90b321ec42c47598eb221b27d4c3c5079210dc2424fa18586013c0c7853703ce02847d6827904ca014403783c5079234fc1ca8fa9086e34f469d84849a7f0f14132815507d20eac69f8fa1027206027dcc51500960e027d8c82710013eb67d682c31f62039402a804f1f1a3aaa7d8c2c31f5a3ec27dbc4cb03013ed640b8fb390fa1eaa7d8c05500a2013c7d7cf8d1c7b0f3471e4fad85860394029805500a23e8c7198e31879a38c27d1cfa301ca01540288eab1f5709947214fa381423e8c7d3c15506ce0154028806f009e0f141e68fa71c793ea626383f09f4f063c12f853703ce0e540fe813d009a008c7d2c161013d3e8e0aa80a11f3a057406d813906ce0154028806f009e0f1471e8fa1831e097c7cd809f03fa01340114f9f84c6097c1894f9d87d2060240cc85d103138ce71982651cf13e6e0c78f7e9f330ab4289862b0ced3e5e37581e90a6214d43954f95831e07a27c9c62f09d93e46089811700453dee7bd84c09f1f1bac25b85e50e513e360c7853703d11dce43887729eeb14647ba4f8b9f161cc439b8cce9f1733147c4c72f19911e2642e878890a321c44284f878c4e19ba7c2c497065a3e0e374870a9f0321f43fd4f7f8a6e079a408c88d10213df63ca882a8f93220c3e44f7b910220aa3d7c801104e1eba7bcc7fb10fa205a7bbc7d910f21e5a392c6eb0e493dd6003800109ea0dbc2a38f738ff621f44224b8386760d145c14f3189ae3cc442648618c7a0c8c37c45f390c217ca7b8c7d910f222127b7c5270acd3db6282867109c6159a2b8c4d90d7115be2b784d90ae1222e792888690c714b435c486191162234430475f8ebe218a7abc3251ead3dae799887e9ed322047b0c3211ec13d9e1738f65860e09ca7b1c19103260c4a7a4c6e31e913d8637184930c7a1be27afc3351e953d763af878301d11ef63f6879591061e523c2cf4f06ad1d863b087848e9b1d343de82189eb71fb43ebc8830fad3d66081863508413d5e24985910df53d561478f5384360cac1894f51892605927a7c8810fd93d360d3828296e30cdc19a8b709e970a241674f4989261be27a3c51107053d163d487b190f61ec27a1cf2d05d11fd61ab87638ec61fd241ac74d106a135a449c8930fa321943e847cf911a1f3a7a0c0f700453cfe1fd84209e7b06b410648819106220279dc33906b63ce60b98f378fd61e7e446879e9e6b22543d3c8310f4d3cce446888a9e6321ec41a4f2f86b63cb6445888d0fd53cae19b8f2986360d6c0558f278fe6059c792c7610f353c8e055816701d20d7e3ca88830f010d7659b80ab145d0ba61af82e906b93c86246831b02c93c7e2c2830d0909) (ReplayFast.packedGroup 6 0x5f23bcc779019540fe2568e9987b23a2604c80b09c733a3c72e8e931f3a41aa717c6010acd223614a81008ef31de43a9454b9f8a055c748888d1c5e3e5c2a54e3584060184420454b9d223f14446815700c6403441d815905c639c402b8e351d463a24164854a9c6b3a3c72e8e991d0e0d8427a82c9085a40fa446c06300e22232717ce2f00c6403441d8e391c6a0b2421682e3182d152e2168c168a930e041bf85110841133e2a584cf0a9141e60309078a0eb210c2a14f4788363d1a7e2c063007e0e5426c83809f3b3a643648e929f2f018c0384f6782b210827abc50707013c8e25d817c9e3f04bc160800c9c630d247b340c9a1060322446c3a307323a72441c7eb06b121f643d84f5006a21147c0837090f713d42a248798a5e0e52438c6e10c4e1b7a432c50d070121861a482de90bb0f04011484184ce20fe29881e4907b1e24006483b8a6e0e5241cc48d1f3920c61928f22905f063c7cb48278dde3c7a412c1851c61208e3748fc48dfb1b8c37e41a5830a06920cfc185033d068e0c281a286d70d841b5436d86c20db21b9c36106e507560c381d483a3061c0e847118dca1c4238bc6e50e2d1c4e3728712903f1b8c7ab481d8dc6218237cc6e30df11bee37186fa8e2b1b9438a47f7873a41d23cec7f70f391f9e41887e68eab20c43aa47e9906220ba3b2c7e90ec91d6e3f4875a8edf1fa43b747c5904e1f123abc8270ead1e4641387908efb209c3be47bb90ca1eea3c1c8650f051f6643c87d88fcb220c3f247c391061f0a402c88d10090176446805c8fb722343ed47c190ba1f023eac8710fa91efe43887be901f21c4407476790fa1d9a3e9c87b0fa51d2e43d874a8a03210428044d7907e135a405c83d09ad202641d84d6900f20e426b4467904a119a402c81d08cd1f9e41184668fcb207c23343bd90160ef23eac80707791f4e40283bc8f8b20241de42f38fce0bca3e1c7e505e50a363ea828c8f831f4c14642198f8608623dfc7c104311d9e3df82188ecb1f1410c405d8eca01723aac76700b900363aa800c8ea71d4c006474b8e9600323abc75700191d6e3ad800ca00b06348024feb8dda3faa7c7c6eb1f1d3f0e0ae8fc2840314ac100410182be0402319c6ed0c65089e0c882268e471bac39147278dd61c9a394c6eb0e5107960c781e483c7063c0f141bf831a06fa0dec18d037906e60c681b8837706340dd41e1831e07822c2c6ef0b091c2637487088e0f1ba438347058dd21c1214dc193053505f60ae817c8e1b1ba43864f4986523d22818c4b72061415e29990569f830d347e040b78dd602da7c6c06d1f19421609c8022a1071dd43fc506b873a41aa840c7470cba1d127edc6270d81074e28e81871fb6074a83fc53720fb01840c7820304ca079283dc46d07b141e6101808aa0ef405c7bc845ca0df17ac2a147b588ce0bcc83788228f1f016c0c390390f1e1ed2808c39d202141d601a9010a0e715f42d5507185063d4c1424f5586923d523cdc79b05e641be41887e69fef037413e8ff70506026c836c60f04951ee629687b8a0d700d47e38f7320213f6e7ed8546a0d30934065501186c213d4808506782d20602832c7bd06a9418e0228384a0c33f24242905f81fa101a20cc0f90909105620c841490e7061c12981d086e30d841b8484b830e074a3dcc7190d6d07a6034818f05b607a234ac51d030e074c3dc87e9109621cc34a505d805201ea7bfc0d3004520860c782db1efd204e233881310f2208282dc57f090940c62f28e329fbb3f7403d443b887640c282cc3d50909415e035843d07294156105856ca0a701241c04e4989423922586c06d1619213e43e884ea0a3082c045504f8a0e00fc1c0477590f61dd23f1c88d0fc60bca812c52920494136078840d006a043a130c2610625412e207845aa0930cac15f5047895a1332822c6270d6d410e281857d0bf216ba820c18f1efd109635382e28847108c2358424a07f00d420680f106e204d43fc878b90f61e2a81ec0450701205e12685c68ff71fec206887d102e117281dc5730b2940e60788134961b0994586503780aa01ea81ac05300f540ce28383ad070140962839024a06310d4242502f89621212816c041016140ae34b84eca05312dc3954837875a15aa400c87d106e135a0f3c18f03cd1d663ac8800a04f14a41d685070ad901fe7ee807880fb15f42d7400180fa000403f5025875a159a80cd0190b55408e3ca87a0a043088c1894fdd9fba1fea80fc02d202d40761338b0c848b01240ad423b848a08ec189501b89ce179a80cc4e70cdd405e1b084fb08160dc280ac3fb087d404e313851109d940462068370a01f00b403d500b8592402a3b6c8270ed9403629982e580c60e52171c2e305fe0b92805c1870f691de643887788f6b147402d81d28f1f1ed4160c85d0f1d0af616082f70579402679a81709eff01b47bf486f828612d421f469389ae1a4c41b887d10dd3e3e25b85d30e452bfe1a88f8e8cf319e45e9832715fd19e618e831706322c1a339c6a11a8516d633c84dd0ce516c62da84db0b611f2e43287caa00f18f43208c6aa00b14540df4415882a1212801c6270ce1400631385110ce13ffe1a482dc9ffb136426d85e69ff33fe47634ffb9d8e3b2c2f58ec89ff31b2c7664ff7812e03727fac6eb0dd21d0a35fc6270ce91aee35d84e30d7d)) (q (ReplayFast.packedGroup 6 0x8de23d8475087d08ce11b82eb0465456e19280ab02cd17f61a9874680fb17f403e4e8b9b8a3a840f88e8aa2b3144c0df515786a2455634f84b30e4d454e258813d087d4546399869f1f1d453e34f9030a29b019c1ca514b83ae0b8a8a4c7370baa450a896c6b32259451e1a686bca28b12bc39a914386a21ca28a0c357227f3cb4389513d8f9e095289dc53503c544e6245881ca26f100c080513588d610fa899c06503c144c682b883b05bd44be2e0912aa25b0524170512b868e12a438a51298fb20a9a893c3c11f49449628781baa1bb040c86e501b89c6406a891c62d080d448617882a6a23f170438850bf894242fa88ec21104693dc63228f70a2371ccc2ea8672a2331cec88bc65f0e114456257872aa227161c386511183ba3ffa2d2c7571015167e2d2859f09d9439e25290e6a21f18d47a4510d86761c4a885c8892191442619186450df1441e0ca85870495441624b832f095e1cc41a68f830e4e1ca42d090eca177129c1a3868121764322874c32f21d1440e41f82e2a203170438a50ff851e0aea87ec65d21ed43ee33d811f05c5430625490c0a1f33d3c37d50f7865e1cec87ac4970e1143ce08c84209ee30c8c7b886f8a1e31f7c3d150e9892e43a2877c511070143163418713218a1b32876c52d0e1543ae1ff8100a1d31cf486950e78d021c4a872c53f0bed438e2c386faa1c3069c15c4ff183861c4c7f882cca1bf0e3c27650dd8c6a0aea86dc1c30599436634190d78a7e1b322f9c5c10be5435612e87d10fc1434e2d38f828be717cc38a50d1868e1c4c79a817299eb1a0c3478cf49ee33dc415450cf911e220440e50cd87f61072865c48f0c761be2864c63b1e91431e7b586f8a18b1d7444850c38d1e1c4a860c341217f1a0c38950bd85121f8a85dcf6b0e2542e621090b7883a42d60248864a167142c33884e70b5542c608f867b05c142be28481b8a15b1e0c3d24f97876a3e5a41bc507106d09c603282708003000403d50ab895e1c9a7eecfdd202d20fe032883ea0a7141c829509f8a2a427a315c62b053542a60238513056a06f2853c04506fd429628a804b0709428e27384db0ce94286132827e80030014000509f80960e0a3d6c7ad0345381e1298e069e8f01247a3505987a2416284ec5050daa159a84dc4ff06dd426608c82baa10714a42b5503f851e0b823d6c7ad021d40be1cb8e5e9f3b14dc0f24f958e961dc40574ea386de3dcc2a24e9f8a2606f274ec28f06920b8274ac469087d39de08c8f3e9ceb04f40804e738a1206ea730c3fb205d38be2928e2e9cbf13fc0d087af06e1079e0f381e5037a3d540dd4e5d8a2a06f272dc6170ad538e628a81ba8f5b1e243d64e09875e022a703c51d03e207426acc05503e24172520ca411486211e2208a3a84e309c42988f94907f09c441f454b86960b82046ce370a960ed4046480d811e420a3bdc28f056d12fe29a81e487cb0a5c7f54263844613b2097c47308f60f62046c08d097e01841018159108212fc030854b1d220ebc29b81e5049a3a4c3658e951d1e397471c85190bde426c3fb408d811a055c74880e1097e018410188410a6e41040f28349101e098c7048039025d098e25f80610a6e080c82081e50692203c2a5826309ea0184101815910820e5c74880870ef614642f78543108a3e046ac812fa07e0602046c12f00ae023425f8061040621042a583971d22055c73b8e731cea14d41f281e4825f055c25f82030a96203473983af20823a74161839702b2397c2068035025e4262406c157097e018429b8203208207941a4880f04c6152c42083971d2205641f2877b9cc234fc3fd43e5849a17bc40683e4811b12fc03082031082152c1cb8e91011a015c0ab8e731cea146c13185ef09ea150c4228f810fee056472d408d82ae12fc10190410cf6018429b81e506920b8414a824d0586063c2a5808702b2008c04680cb0ef60b044238e731cbe3a8c81c48478cf6146c0ac854b010e12fc03082031082063c1cb8e910a6e410413181e509ea09341a482e1052a008c04680cb0eee1dd47c088430fee150c2f78e6087cf13842d54263897e018429b854b075e0e5c74882031082079413183e701c2381c01c8157207e211a1f3c0610406210474f824d0bde2034131815707ce12f4423c181101f12e40be480d8a3220344078859108e171c26885429c731b0c7ce90451d2d1ee67b985428b93149428185f90ad112fe71b854b076a12fc2a58e8702b23a4c7ce80590d861b2c28e8e5d1d2e3a6c1d785330c4e1ee47478e390d6e3a543fb853f0e1e094c2e4509b8e1e17263fc88590b9112fe2a583b5097d426622e8f7906d9425e01a840d06d942561a683128193023c0649088a127125c382504d8f2a3c82701c4f10be2150a25fce87097e38da6acc7f71c0512fe25f8e92825f103401a80f1097a0db43fc878b20ce04ba25fce910a960e5c1d78e8f02ae01640c381591ce235641b08e5d01e200d43fb840d0ff21ffc3a5878910320254047904d08ba116c190848d02ce12fc2159091900a1e4a3fdc7fb0fed1e3e164842d0f1d380e8448e02a11f125420f47b98c4e1b3c3dc508d89e217c42a24e399d2614747478e5d1c721fdc83585330ff21b0c36587b11d2e212c31382c30d79422e7bc836aa107032c841836ca11300c47e54ea3885a3a8a843c4b90696) (ReplayFast.packedGroup 6 0x47de375835106563d8c8fb821b246548d67a782e8a4670efc2c252318522008a916c4bb245948be020835109763fbc916c15502f948ae2e99229816e06028fdc6b123f51d863b087f2a44f1e548c5522581b60602911c5330d7948861108272a43f01141dd42639ec6098c1894e7386720cd453b4043808639ca909c337242548763de82e8a4370ba490cc7ed242f1e548eb8b32a42b083c1255213866a2de2908c2930625483e0618172a41b137426c86bca417473415f520986263d8c10f84eca40f12dc391520580c20782901c7830f7603b40fd80a1032a092a900c09b044d47fe25d83530e5547f62f084eca3f71aac27651f98b6e17d28fbd02b206147d637086db0ab240aa8f9c6a12061474e18e91d305d147c619a8784a3df129c0b951ed867205ca8f5c34b062547a610f8584a3cf04ac8f2c4a702e1478e0818422a3c3046421151df866a0d6c3f691dd8f2a475a8edc67b0db947665aa91d78926456a8eac28f02820b8240fc81f0926222c8ad51d38fda22048e8c4930df5473e27691c503be0b7a8e6c3070495472e0818f50a393092c10d8282a38f065411951c58d361a9427645d18f9e1faa2e6c5cd0ba213b22a5c28f0a95470e25883d88be70d142f950c586824312064c0e1019139263728e48a34b12b48d247b987521ee26a0c51d1a811fee1ce87faa2030d148804d778a3235da6a5c4f31a9534be27e8d2ea25b0d3489651538806454a870c32b21c135661d48d589d1301047444e0780aa381a72fc0371cbd0a360c5828c8f83062c3e04219831208623b2c1890ec91d360c4874c8f7f06243df476783121d9a3eac3630fa90ef61b183bc8f8b0d8c3e247d386c61f4a8dec4a92379430e1a090c2a32f0cb48cb518b8652462a8c0c4b723013dee0318f7aa13700dc84d5109891e442241bc529106d407e1cf901e9dcb1b2477251af897246ba71cc04b1c7120ee036883aa00b012c80251c1868e1e7c79984a9237a05c433d811f087d4486890822ea37f132c1f851bd868e1c4a8ddc32909261e54440816521ba3d228dcc32d023219ac15d51b783ae3ffa861c4a5218546d6257834d0e4d46ce18c8354a36312448ad51af869e036c0be51ad8cca10828a7d14f23571d2457f51a98baa1ccc05b508782a2421a8d3c28f06563d547a682b6858b3ccc38882c50fc5440e25d83530e5605048818f22a15b05cc85680eaa34b0fb48d1c3d908da133241ec08f005e20f271ece3d0e25468625d83530e4d467e33290f2a33b05041a582dca32f197c38351918ba602da8c6c31d2195462e2498166a303177c34e8722a143059c3ce88890df5420e34f86daa0df0fb426650698bb213b2815c69d2055413e1a984bb016e1c9c2e7902a9e470d4c7915019866a0d52808c03d040e05b2169c50b23010b4616982ed05a11ee627a901f0d961ee27bdc3b3232d35de278906e9aaf0ed48274d518a1640626a5c51b0d8a151a697c2a3034506e66bd82430a1e0bec1848d29057606e2688c65d0e110dbe27f836e8f5f055c21f436f806e0dbc3d781a08f170eac43245c99ef61bea124c043049101fe6bd807f0b9234443c58d569a2317240f5816d008e344428182430c1634bc69dc4e10b5d34be28182430372182c2b4865f0b6117260f5848308f2464c6a88d2f0a56210413380690b92078a697c3b107b134a6023816c9a231e2c0f582fb0612355c15d8243215d01fe6bd878b00fe1da66bb8d1080ff1e2c7ce81eb02da090c0238043004a012c8088611214234443c58f9d03d634ec028807f1a5e36341cf808f01be01e43b4877520d2342a03fc0510752352c6948d710fee037c03f50119f3a07ac007884120213e767ce8d109aaf355c688501188f2120c8c883d89ac71acc1734d579ac607b46ab4d779aee07cc6ab4f9d9aee07c46b14d518c1614ac8c642498a1e09240dd478b82ae05643c583b503d63544031808a9aa307ac04390828f17462c01e878b1aee355c0f78d628f1707ac6bb8d511a96003c01f8d71004a40443fc878b1f3a41048ce82650586109c69d80572071462e6bb81eb02be05848c58d5703de358c0c780610045467671a848308f23e7441d826507660f628c5c03d02d9420e3058503210544960af816123151ed60af816109d2008a0b6c243224905ae0b5816d0f691eb627e82a30f59466e7a281a0a33301147f651978072022a8cac15f02c2063c0368022a32705840ae806504ca03728c8c2651a152aa64de80ab1551463e25481729a8313c40f885449a5b124c19486fa9a4b3cdc1ac4d0b80da3e72684cd0b1a12037c0708d189a1334240718d2c9a17342c69280e51a813f860ae81809f6f05747db483d907a043a2e4c57d06060c2428185c91fc21a6c170518d8a0615aa8c5c4df004546260a486a705c1461e3968708a30b193c31950d1895243428c1c14902b54566023915880fb143403e4001804e00028c0c57d1fc145fe2be8728a2fb3f441b7517b87420dba8bcc52b03c945de19c8358904712641968822a2eb04640ad5173889a113c510517193ba11344ec516f8a1a142c20e516d896a1a9c0a8843ea2d70cd4165916986b2459e3ef87eea2cb1bbc2c0c5810909458e25086e5091a1f928acc2b522b145862d1859d09d9457e32b866909d94576246915aa17f0d0485f4f7d891a456c175cf7d0981))) (q (q (ReplayFast.packedGroup 6 0xabe0c082af0c71215e09f90848c73484c2f4831d09b50abe00387ed0f2a0c748e580070fda220415780b9065608c413d8ccb221e0aec15e82ff032a3f0c61180070fe21eec3f687950fd63ccc8618ae12316070c06f81f4855f484c2f4831d055e136e1ad8493065608a43f692610f2a22048c58f490df6024427c8856855f0c7400387ed0f2a472c00387f10f761fb444087eb1e660cac11882af04f6443c92b82bb057a0bfc0ca8639168e308c8618ae10386136a5a3cfc30286056c38fc05f0115136e64b84db15c118e66218ca315d2070c26dc07703e90abe00387ed11021fac195921304621bc414e806504f60abc2af910f0dba19ec61188e3159d0abe0039213063a1bc43a18e4b02ea44cc73f8eb3055e094493042af8fda22043f58f330e2a3b8c388845f0c060b2437c8edb0d8a30fa118c63909b608c4147912d063a491c157835b0fda1e545a3871f247108c69098639063a0d6c3f6879509b648e438f91cb063a484c31c835b0fda220426d8795221e0af40ca92390f922ccc2c882110461136e93e9271051e0abc26d5271869a0a3c19586eb02ba46740a092711ec60c4c2988f23043a48fc06b81a7056e044408a8022a503040c7a6527d8c72484c18e927d020649fe8328f50a4fb484c18e835b0fda22048878f4ca4f7056415e46398ba618e293cc33704ba174400352778cc6155437052738366198c15e46398c7249cc147912d248e0abc18e835b0fda2d1c3ca926ca4eb12dc3944b478fd61fb43cf8795168d491e147919d0282070479180b9227a491c57a513da27a2cca939c63924e20602339c7330ce549c6195834d051e1bac0ae91ff02823d8c3588f23247e069c15b926f82223d7608a92408f4b3d743d2524b8ac209f231cc63924952d1e52d925323ae2d1a52dd1d714b549b68eb8af4a4d7475c5895269827243aa920c0d72481499e909835aa4cb04ac253926386aa494679b817091c71f6c3e781c324a118e60c091ff016e1ccc90985e9063a0d6c3f6888111c6124c31c86fa91c7484c18e835b0fda220433d84930df6308c18e835b24c6085410b82f103121fb444087950fd61f6c11485e9063a124c7a48165231613e4053827b0b2a213416790db059a016c07888e30e9518e63f688810f2a0cac1148bb11e92462c93086390146215e2bb876510ae1652931c31d06b60cac930c7ed0fd61b8c8dd82870fc5497e1788251059947ce8f991aa9eff0d0c0b940d981b23dfa92ec15f05223d4a92dc2b70c6a040c92cc49306521c740b2523d81aa48f292bc1b1022a0af28eec0c30686129c0b991dd0f4149560328c58a4a7030c1a191eea47f46740a0923f03c91c764458f4883b71f2c3cc40658e3a2f9c0ed8ccb00ca060490c9213063a09ec1ad87eb0fb61f3c2e991ff0cf62b3c5cb8c230386436c16882f1023e095405c8f22a433484c18e9218a4a3436c1788254a49f1e547a8524d81a2089a925d2471665492631a86f880cb0c7403282af248a486690c835aa48b0a3c26dc31d09b5469e1ad91bb0fd901968d3834d051e46740a081c11e460b8405c80650d620794044827b248a2ccc89e9175249144f619b8007042244f43f552499742475c445918ca48f124c7958b96a48b2ec45a8924389263caa914c66f0575469e2af87330d421b7a38ec1db0e360c7413b8b3323be308a38dc1810d5705048d744838fda0ba2169c2bd1c72108a0edc31d17ce332c24182d30e92076c05b82af096e0d6c39487ed05fe0bd48dd42af866e0ce453141db8e36076c14086eb0e4214b418e921306b61fb44408fe106563d8c14182af0626438410f86270e390abe14181a70a5a0c74909835b0fda1e5414986bd01120abc8e582bc855f0abc0ad81430301076e38d87210dd61aac140828f0a5a3f8418e832b1ec60c4c10f8283234e438438e88890ec6001c1ad833914c64674088811503b63fa238ec6350df2123c276866d19611c6e3a491a10301136e1ad87ed065646ea169c48317ce332c16992290502136c350871d0e361b4c14181a7011208344178180a4830344011482f83d220bc91fc0651e4548e68eb8b4e89b747fc0c042d389062f9c66584db0e320b4c2ac86630db90b4e6658be70906136c169828084e309c4417806902f91c7e40f8af485a71c7c38c86eb05a648e418e921306b61fb44408e73a21e1b72169c32b051e0b8416f853100d207940d390e1056e194c298818f05a613b410f8313049601043da4827851e46ea26dce7309be136c4134e73850239cc91cc565050539ce37086530dbe1c847f08e729e9b3d3415e4e738a5a0cac3758f6320d1120e66591ab2472332c5f3903109060602186c30705f20c34131448395fe1b3c2418e73235e0a140d78155057948f606780229ce7120c6628e732056088c1df85b10b0948ee1498632a4731794665523785720aec02381baa45f1d7c3f84e73903e23d24c9c99309d9120e2f2848315fe1d242c3831d1c6640c43508e7323ef124c8fac7850df538ce1a891ff0436036c8d78275104209ca241c5e504360cac18e84830366092c0508e330e92198c15c82bd051e040c9178e7306b61fb43ca81629c67136c26c84df09ba0d4437591430e4a11e42598f550d7a209e33191f4890717941958aff0e9247dc23f830908e211e424188271c661b3c15c818d2055) (ReplayFast.packedGroup 6 0x69c15d86690cae1ba494441f58b3613442cb416d83ea09d40fa882f0dd203bc3878fe105d21fbc3ae82770e8e06041a78f5302da0af431a8cc51846331c86c8ace82db0cb40d8816d055a1c1a0fac82f01de48e40fa52458f7a3f3291cc32d034e0adc1438c23172e0ba43f5833b06361f6c79986e5198e1f8c3418ae5a4be1c420fad27d105e03bc1418c2305d21fb43ca87eb1e6607d419d8bb10d060c6c91c41f585d21fb43ca87eb0fb63ccc196833b06362b940fa82b7057a0a1c33590db0d0649b466f41f5832a0ba43f58f330fe21eec3f6879506762b940e181f5248a038c1208e130c323842572cae50d0648e691c8166a4fb20bc07782830142169c9028c23172e0ba40ca87f10f76491406f8acf038607d2922c7eb06762b3c9228cc6a49b1994169523f8cca48ae08c82bca40b0cac8e682b6a37301bc0ad517fa40a3aca821d0430dc1413e170814103013e2618d8337092208c6832816481df332c417832d01de197c11892930e5a465c384846908e23e24827917f022204540c08353245a3d8c920517f857a0aec28782ff22fe16ba827c82f01de1cb49154f89905e03bc32f832d0e5a1c24238919704624a4c2d485a1030202dc8d083530a5a1a5c7b184ec954346445504af58cc606bc15e483f816e172c827482f846233222c1c223246509be1df85d90b0907ee72591331d6503be11892931f1203bc2c181fb19960a3c1968181069205740a0919d062609bc791458381de0a3c7c4823125262bd48dc883f251e20bc147832d0b0606028e3c7a124a5160e1a6815d028202dc1898f230b06493241fc23125263e240778af5199620bc0c0834d065a0a3c0ae8141233a02dc8d08f6306263c8c29a8583238e20fa4b4c4a71e7520be91f874703020d34147832d02ba05048ce83131e46070410780b9063620bc1ad8337172d20be18d87eb0fda1f3c3ca87c912d220bc19b8254a47f1d1c0c0834d065a0a3c0ae8141233a3d8c18982e10a6a087c91f91c7a2be438257ac0ef051e08c49498d0317660d34896831b066e33c47f0928d06b60cac3f583130f3e1f3c107928a83f746ac68140ef84623e2407781fb15ea4a1441191c718862d5467183351ebb0c6c7ae51c795ea2bfa7aec3550f7a46c2723c1ad05792bd617487ed0f2a1d24145c31b15ea1e544b487c9065a49f4599866b01560a2a57ac103023205940b1849101562cfa0fdc23125263e2407792830e8e0d4492e8749065609d47f08f531ec633140fd866b0232126492b82bd02da1c320fdc1fb198d1046050824a83f70c6c17487ed0f2a1fc43dd821b159e32c429f849102ce05940508103082207ec0c0441186564a620fdc19503620ab485281fb247a037c72384111c8103be7c480ef050125a624c927c905f0cb457a80ab2362058c5d081030cd60a2e38682bd0b0e471a138c82f04e247fa077cf8904624a4c0778cca833f1a1465d40ef83020a0c0d381eb252e0cac118815d016e468425d835304e219ec7b18cc910460c6c90983550fd61fb43ca8b97184632c44b4896d0922059c75981cb0fb63a6c6c38229053a028c053819f0f521d2c077828b0fc60b3c12780f11c963d7473445bb842e16ec12d5297a52e060294cc24b0dfe0af294bd21306360d6c3f687950e920cac0ae83531ec60a0c0d3929702ce058c2488103196219ac15e5297834e028494b86ff25314a5e0d3835324ae438415e8291252d4a66195824b06a60c1c15b8111022a4a5e920922ca52b0c0412552938dd61ba468152758ba649d2948c1d723394a3e5da8b5519c61244795528d9a062ecc5a9912d066e0844678835b0fd61e7c3e7928ba4a62a840a0919d1e46070405c8254a51306040ae8141233a0d2c18982e10a6a087c7f381e4a50f1cbc57f528595fe340a941caff19954a0608a82b6a4fb32c48d88b329f133e240c09191199549c657381c317653e261188f89199549b62488166a4c30afc923cfb90845491634188e2a473117c389521b8cf61b6a90ccca30301480e8208272a27b40248de50b1a37a42c40b8510fa33a0602871c119052249a2118c231243542163f6835a9e9b055c791818095d3064c9184ae1866a41923bec5d5016d08c6118871b046209d4574870f0de23d343a2823103020c7419d835b0fda0cac8dd831d15c20cec1ad87ed1102443c92b87f10f761e5410d832b045209340c98291092649848c586fb0aee02840518587049608640ca877d02d2093491e8e4b01be033402c81f495c30d3c19d835b0fd63ccc55d90c315c2036c7e14cfd86761e12651c143235d2ba61188f4d210a33f4378829d00ca328c1f0821b0656124c13a8ae90a8201dc18e82e90fda1fc4901888121c542160c082311c6717947194f4d84ee08c2157cfe11ea908c615782310501296e08186351e9908c611882af063a0cec1ad87ed09b72204887879525023d42118c23119950abe11882af09b60c74842833b06b61fb43ca926d06760c741ad87eb0f3e325c3f6879514b60c7419d835b0fd63ccc147834b233a05040e082e10cf61c4c24e817d017244f2842cbb5000e1fb43ca91d889b717a4118831d210a2ed419d84daa10b4214157520f8dde087c18951cb865606cc33182b8a10b0cdc9224c978952483a157c2af24310b1616282568ec31d840754b47863a349231cc55f0db9)) (q (ReplayFast.packedGroup 6 0x1d8c98388771631436619480ef179a477c58250d587f619ec21f50cf867e479a5a8d1d71ec22d4238ec63d0e393d6e26c86709ce733240c081e318460a0c302861507360c8c731c289172e0cf462c83590fd61fb43ed888121b619ec8ff8e730e850e6e0778be684db005c00780b084c3124c86790c083c72b3c66492f901de06040f1839b04c2398c7738e5d178509861a78261016e4684136862f1e4604e414d4e63830203bc7738c3d1cbb036c8d78e4b02ae05546ec8e6901be0a8c70982411d3530f65e68c03063a0cd41aa87eb1e662d4e65190c317f52c4e29386c083c7308c5cb81c301de078c7594aab8546398a0f1c1e303c214ac26c800f037a3a6c8bf81f31db52a860778bcd063a0d543f681fb22fe1e5406f918a8f2f012c72e42a58f2e1f641524a7f987a310c96f911e8efb04ac25382cf21e205c21cdc63507362aac1cd863501de1df45e18b13188249ac191819701561e643cb87cb0fb244823bec0ef073629fc31a81810efa30045a98c7b0512065c18f83350fc30d547ad82a68efb18d43be832305121f8458c92351e911df6077931b0efa2a823f0c1970fc2475a550c0ef18022ff458280ab0b2233ca53fc39b04f91f868948796873706041cd80ef069e086c0ae8d89062618ac07d91ae8fa31414338439b959e03bc89d82830302057431a931f25661bac05b91a11ec616dc2e585ff0c0e180c2e7867b0c4e404c1cd8c011766310486c8aa1067a0a2486a82cc87371c3c1cd8c2306460a2492a833d0386436c3f087df0fa21fbc12e835514fd49563718b8909da484c1aa85130fd61fb43f18795041e10448c5439b81de2f0c5b3925503862f647558ead07363aa2959d32101de4c6c191931d25be4aca98ecb8924264c7298dcc03179a0cec98d531fa63e4c8686c8eb2a63f0ccc077931b06464c74959d2b325ca303289dd13b03c614ac27184d90dbe19c298ed2e517114c6e5e69319863a4b9697283549eef3ddc15452bb8cc213b2679c49306524aec8c54cef803e00540584c378e5e1df2326c64d186e310a326c64d1a021a14679464d8d061a3c6774649a5da1faa269c64d09a61922721ce111ba6037c72151fd8bb647f298bc5610dc14c5602482b6a6270aec02382b8a5f302d497c8e12a50306b4940531189520d1c0b8530f865a19ac24c870ca31f0d1c8c7530da5fa00f415b530b8f7a46ca910c52d2442008a130c15d0dd6098405b53098a12141415e53078f26475a982c4e709c21af20dbc1b705794c0e7978714a603088489352ff877e398297ec2b720c206ea96ed2dd0e294bee14786630ca6473a810c6ef2041178e2ee85e309d9053e0a7814b0045484629586dc858f0d0425491bd058e05c2573c6ed24212aae555871d15cd461e196865f230d4be60558b32a5ef0d4c25d872b087a3c8a97ac1c105b94bce92482bca1bf0f641df90dea5070d2c94152f192d6008a977cf2d218542c625483470f3e3ccc8585061856e144c15d417982f241828f5c28f23d548de15c850f246d4bb679991bc83b7076c11a42c5868a1f3c1624e47822a391a2d2c33b06b507360e681cb0b492b9619e8f330fb62b943f152eb82824ba635082e0a5cf157c37052e59e9e3d2253fc0c3232229fa925d24b0c354b8e22f8714a5c312d40a8817ca5bf0cf41a28c42a5bb3c9444a52db851e44b23a8c75100f51c7638e91d6a5b3055415b52bb8f3a4aea900d20106254b5e28585050c354b5623e846f083d4b4e0728db4a533149494c52cb8bb24b2a1afc35f01d949b618d926ca5a3103c3665111828a4442876d1a121da02da967c11f235d14c629885e6a59b12dc39487270bb247ea965c5df22bd44f633d811f22794b2634090d0a58f0ca47a8523b88021a64329923aa58b167c961d23309d91efe3df8752a58317941395009868e12a4804912aa57f036c1394c37987e1a0461b52bd851e0b72850c3290926428295dc8890df94ae6920880ea56f19bc15c4fd79fae15a494cc5270e5549f608f92989b9f49f46e752b58a0614149054d499a92348c06f8d38a567070c759510b86523d443ce910a80bf017c045801101b94ac629e85f4a55f101c24252ada3160d7c07352ab881e20f2954c4b7230241a439452a7894e0d1c861812b20114a961a18f34a5470d1487352a185560c4a94fd24105220c4a94ec21f24654a6e31a86dca533040c0ad485d897249040be83d9027e2172077c0ef18b14a2629c9288a52f159410652938142481226dc32909b54a3e1f08ca0a2ff45fc6ec4f358b82325c79a912aa51b1a848d0528b881e1be2944c5870bed4a1625291009543030c55052838d4e0544170507589620d3435981b88d1b1a24346883520e949f66e381ef1be549c61a9925f8e6649d27f2cfe50c9509c625d835304e1444e3f68006a1b349c4620482f863a1be2145c6b30e5506e62e9872a82db1fac17440ef82da20bc077833b06360d6c3f68795051505b686c827521b220bc0b6865f065a1ba4077925f051e3d5415c8471222606e292fc31b06760d6c3f58f331846430c90c8cbaa1b320bc0b6865f01de497c0d390d90579497e417816d050648e62d38739232d05b6077816d21b30464081831b0b361244658459b867608c22cbc79502c913460aa91ae855f02840b1416d905e1ba40b682af105e0cb40b6828f056e) (q (ReplayFast.packedGroup 6 0x265463c8337000e49e43f587ed0f9e1e5412d918b1ea239fc10a80a7020a016c78f50ed8b4243b29a3c64119c142f619e90bca67312dc27691fb0bbe1caa991c1c10b6e096298fc6b320294c0e318840305354b8608f81fa826704cc56752df8d06192283dc46920f5486e19d9302880b10143194fdb8dbe3f6c37051dba316300267ed34b0e291ee628c87b89037007400980b0826704cc13a87dc8ba30c5c2d2413383022b3c2e8881b199603bc62c8be725be04cc5cb413785124ce2099c6e5062e0d6c3f58c23198e0a249914003826e000c099481b972e332c40d85d101de2f9c98f834b02ba0c8462c835b0fd61fb479987950e3a331c65892a319764b845fdc6e909320fec82c481b8ba203bc40d8b67176a2ec45c48bb3063633f47b0481b81de2f9c62c831b263e0d6c3f68881198e3d8466445d1972e332c2e892df18b2206c8ed873917f612d4077814317ce0c6c1ad87ed0f2a1fac372871d184632c4144921b2029476e8ed8744a43719ec57251db8ac203bc18d835b0fd61fb45f3831b11021b946648c231e920a2431a91db15c9206e62c85d125be1f7440d832f1a22486a3f0c2890fc1486e077935294ff1e5438e481b98b217443ee827b25be03bc18d835b0fd61fb47998881103630045fe8f490b8218d490d871090370c6c1ad87ed11021f5c3ca87eb0e3a3ccc18d86e50d8629fc14490c315ca1f8c33d8189042a116436f86db1036082c10286351bb23acc7a482a900aa267c9274a7f988229fc7a4867b19e1222e38e888b221117462e88cca99bb1ef438e45d1972e4d1c1a580ef263e4d5439c8c5917f612d497081510d4e109405c9015038233745fe831b0b820d6c2e8825899bb0c5c1ad87eb0fda1f3c3ca82590b821c7466e4bfba63e03bc9ab8bfd17f60c6c7979284a6af4c7c18b835b0fd63ccc662928519754d563ee931f268e0cbc0778d1118b24d4e5f3831726a30d6c3f68795269f1c74658534d8282203a9a5c3291e5d4a6e33d929aa67702e499d53498d4e1b7a9a3c7dd01de09ec3a293491a062ed46018c7d0646001c3f6879511023d447a48103054605049a353498fba09ec3a280ef02824d2c5d98b6717120c8419d934906b54d2e0a087dd04f60d2c077934b18022f345fe80070b821fac4078f330f9e02e4942825917f60704212534b82821f7413d874506964d2c2e08ee307ae203a9a5ccfb18ee0c8400393498fda1e544408f511e92040c15193479d36081c0ad4d118932344212bc2f1050e095a7bbc10d1eed4d1601c80b0a6870a54170534190fe1e4c1908f51267f0a847a4533b8382096299cc6e526471a0c57247dd8fba2cca90bc6851ebd1f760c09339242e03bc62c87dd17ce46bc818811f0cf60ba43f587db1ebe308a5a9c68322191f7662c8325267245ac1ad87eb1e66485c07787dd17862d4c60147dda672316490b916b069e46bc06d8ca3023e1f728b5c3350676310a3eec32506b61fb499182f122d61f74665516b864a07048b58c22a63b1e7c799918f225602e499d52e387c23132637d2ef06b51f763728325242e1f7419d931d041e09cc2db835b06761fac3f68f330f2a4b8c8ad47dd981a31bc14483410d1e129416787dd0fbe4c8c448820f26761c5a99ec65d0db54ce699c8180a67716dc13953398d56485a99bc1411e454cd62c386350e194cce31386b8a42f485c0c0531d81564c72998c65b0e090a2e1a6828aa63b4c74993532f8a5213b290bd2171665492e1ed85872495485e90b8b96a65b19743705217a42e0e6a994c65d0e09485e140921726524cae3979190a6534c7c62c821126464c9e3f691b2a64b1cb4946532381561e5498e846122b54c8601c804102b54c7e19b834518f94b7e96f8b7906822ed298ec3250f2a1f243e18163045f0a7c117531b83ae38c290bd21719914c1e399928ca5f319ec4375217a42e1fb41748c58a5670a548db526b87fe0ff414d5255866a46ca12bc2df0382095a927c10502121d6a881c6a12205479e28481bca3bf0a5c3288fea84bb040c08f91b884b309741778258a3b305246858424a1e3182c36f4f699ed21e82678c6350db530f60a481fb896240520f1cacf03c60c5407781fb03020cc461e8c4118f60cd41aa87eb1e6638cc68190c3194633c261ecc2303c607ec0c080ef066209dc61e90f101de0cc411f8181062a3a6c8ec8f5105463d244448763203231628ecc79d111239747a45169a2d23d7a8bfc507084530f60778e33187944ee330865123f944a6282867683f707ec6644e63897240520fdc1e303020c540fd82830c2a18141cd8e63184544865c48bb124260d5488fcf4f1ec121de2bb87be83f7078c0778331062a08fc43b81fb181a484c883c35521b31fb43ca88811ce73d4474d8b5185463d22550c6610dc107ee0f1831503020bd40778331050621dc11f82fd05f60bdc11d8e131d3607ec0e181ef15423b6c570c603016d07ee0fd80df22fd2a865da8b89263a0d041aa82a3249e1fb243bc0ef179a2f0c5b3921303862a820f1cacf03c6332238ec321092204340b241e39846060473981e3220e0a1419490d910ee1ccc38e90190fda1e544408b5090ef0ca4570834110ee430c6518cbaa20f09dc878ce330e891bde19186f7220e0a9a7b8c493021a3dc238ecb190e3a31e2570d1d915c231f243bc8971e66) (ReplayFast.packedGroup 6 0x3cac59053578222045406c5355886a41629a8c48b105d4d3e1e28e60a68f0f7c64652319ec648c4189533f8fd21302994c38722e745cc51d845314394c8e517844f144d4ade0c68193256d4bd631a8785863a1e1441752b789d6137c95b52eba31a0c743c252bb9f420eea628d2bb18d2113462852e387be2e3a95dc453089e312a911c3872445436e19e90daa5671d8c17452b18916122465b528f867205cc0b6c79f02d949e6224844118d148a615d8627245149ae0ba9241052243aa914d0612451499e18c831d139d49261ef8c8a8ec31d84174521587b20fac82b51db8e3a408c86750ed868643b2328c651257547461ec848507fa178a8b4c33b1e5e439a8b3c499096e3dd43828f831f7e0bd42ef8728a27b12649944aa386760ce4551512189323efc384511f8c8208f2876c79f0fb61f8c0b7824f059542b60328a2a9ed73dac37d41dd85120c7a0a2c14503ba0b8a7ecc5130ce13f561c0842297e32fc49a38c0097e318f45f84f77833e13b27a8c3e11de20e7c6f64f1f81be388a07dc2d701f5397619a91688033007400c80dc99f716a432d870681f703ec5d9c62f05351df619f877c8c57142c33b439b82764aca0f1c665213101961cd81811fc22ecc67d821b069e0194374832f06261aac07791af1cba04e43158ee680cb01940f186ab19f701941414c9783de378a63bc3450952310606190ac987f0d1464b4b4f8c6a08f2571cae3032e2d3a5f8c63b17e12ece032828496a30a2411e406583d60192154c31705512b9625891c0933f0c5c18c8b0493371b945724999a4921b6a4cac31706b5252618e86fa928b1a64351859e910b100c080830b090920962998fd88fc311f4080431f84220c7c3e147dd8c8a3b9a38cc34903ae0d1c25491b7227a0b7a138c289066a40648b382cc847f0cbc327870882673cdc80c40c1865e0c4a032c13315fe2b3c0328180817b2d447a8406581de2f9c03287dd01820cbc09980bd18b21ccc66484830926220440e8cc6817b04cc06080650fba0cbc3a4871904e20c54114823f18b2484c1ad87ed0fe21e54440875f0fc247fc2db8825176633ec05e8c40904b04cc8ff831523163d447a482a307ae3c8c71b815701be370a3f0c69f0da60834044900c8e330bd417b92ea80cb030417a813309761ca42db87dd065e0c5438780ef04f61c645b38bcd18022ff419b806506b62f643f687f107c222043af85f51e9214e429e86350dc22ffa38cc0c10fba08fc19783150e323164909835b0fda1e544408e7319911c663ee80c1065e2652179c50f0b5508f6190823c818303040c042cf832a485211ecf770e39067e00f801b01b903060778be7026612ec06087dd04f603bc1908c5905e6484c66287191846331c1aa82890fd61fb43f787db0f2a1f5c3ae934f033e1f841a984bb1e461264375815d1ec60b3c31a870d047a0c4c9358485013a035c7c88420859f0aa408182ce8fc319ec342901519750b3e366853d02b60224643419f823e050c0cf82ce8e33484c190872d1a224d42179cb9702823c8c05c832106a61bac0ae8f63066e49149a7849906aa1fac3f687cf0fae0bc437b82f30e321c343ecc5a10b5247ea38cc6350dfe199c15382a9032a040c38c42f39e4602e417947198e3247ec10f8585049602749a2815a8def0d4c375815d1ec643b47c142f185e20a1c97a825485e747fc99182e284af1a7c80a40c1818206020d5c6a10e5503060778be70356332205ec0bd0dba14e42b2928f0be902f6190833d06b61fc43af87830fda1f5c144899f133618d436a87e1055206540828109041a01bc0448ca107c217d40758825017a03047ea41ab8fba04cc12b832104f61b8c0d5874905e647fc2db86f723163d440508c5924260d6c3f587ed110247447a485870c6a0a843f1820f0496082436e46f78f321e543ce875f0fda22247a4863524ce31dc36e85390aca4b8c2fa42f3864219ec179918b1ea202840818c2318b2484c14486e306420d6c3f587ed0fb61f8c4408f5f041e474408f858702b6081c12542f386421e543f68f1f24ce2e220d5c6e3064204cc3ee8229234219ec0d5912105e6462c7a880a10146029c0828c3f05120cf43ec835b0fd61fb43ed87e30fae22041668189041e085c37b8f610c8618dc4cc81cc8fb30a241908945129231e431e8f6110fe22143ed87d90eba0b3416782a70d9a016c7ea8824987f30fc88f91da85e70c843ca879d0fda22247e68f6118f106ae371832101de06ac10792b10f2a3c943f691db05120bcc19a9278a5631b8c1908f5118b2484c1ad87eb0fda1f8c440933ea4f30cf45c451db96f2001c60641aba3421a5c13883530dd605747b18313053603ec79180b9255206ac2ad820d00de4ab437080a10a16092a12bc13306a61f7413d870f01de49e46008b67179a2ff43718329066e01941ad8bd90fd61fb43f883e10f9e1e54440875f23b64744050858725621d2435091ff0b6e095c3f1820f049607f49a9c14105c54ac605b928d0b6e4ac45ff527982661f7413d8321132a1d2435091ff0b6e49e45d98c7b066e0d6c3f587cf02823c8c99dd33b05c549e609987dd04f626543a486a123fe16dc0a08f2305c602e40e08b9724f231624cac2c3026605a405b928d02823c8c05c8cc90b6e26547b088890ec62e5c78fc00718b126561908bb11332))))) (q (q (q (ReplayFast.packedGroup 6 0x1ee47544ac59d5a3b1c7228ed504a6038c8b84ac395b22b0c2208ac495b311342238ad891b348ec1c7860c8c27198c30948ab82960dfa309c1b30a2d1836276821f25890d9e25c83eb0712157c1ec83bb077e4df4332860c844f08e425c822702ee12f407c87430b4e185430c827b04ee0f649b5846d270e11ec9a686131b9226f41b3838f266621ba1b3c6bb06ce2b4a309c18d03624d9a2fdc4a12265097e85f8c1e844f08e425c817701f212f41f5838907b211b41df83c106561d0c2d388ab11b202c47654177844e05dc2fd86130c02097a309c1770bf6089c11c8a350c26097e12f905722e9314e26c8394946b12e433283d90c1b04641c945fb847212e40bb822726de4c3c33584990c1a17ec1ec847b216e0e4a113c177097208e407c84bd07d6089c3328119072618141ec439388f611b4210422787d612e43a1930f0cd612642fd83d908f643ca0bbc60f047212e430286150c324e149c6873925620f6423d80f926b218d432986630d9e05dc1a782790d56480c437830705f2336c250822718a613042268447105646ec66c4227a562089c226844707be28d2113cc8d212a31220bbc4b907b20f041df848108f6057413e936b044e4ddc1068f3d09da0ad415682b3072605dc1895359a56212e41ec83bf09021b7433d90570a66203c8d782ff05ea0ccc9bd827d27120aec0d7810309da48ec66d84a10e26223c44a87950fd213049ac89c9064a059266dcc8f089a111c66d538d89720f641df838907764df6852937d0ca6198c276801507094e260ae93771ec60d3c13e5385847212e430286150c320f6423683bf097a03e43a193870cd24e149c48ca319f23144250848d06764c8c957938b86363eaa9c4c27d26d64ddc1068f3d26cd4e1e196870ca70b0eec1c488d9070905de011817702014cfe99f8894a70738f42605381863641361ad904d0fd94dfe250910c98a7323c25084c1105622046299133863644ca9a6c34b26994df615e937b02aa203a9bdc2ff05ea0ae29b5cf8d210e20ea9b3c32d08da0f043868857056a056a594cf2b1651489619291eb894244ce19d8faa8473181411c506da48e0af211cc2391a7d2c7e1948b1e84734dac11c4ecb831a06448364d9d87fe054a68dc29326cd2ba60ae91ea8fc3169c98743d5891a20c211cc4bd030205d40bd80d701b605749bd832b07aa12f430a861904f648c489982391b9226f49128ecb1b16346c6ce83a111b908e606b80d1031a06c411c926f10ba2ba43f0537b8c2a34fc06d827d26ee48929bcc31d0b4916ce28785b29ceb100c73a5375866e46ca9b8c3190b494d661ef92e326b23122899d133097e40fa9b7c0f9097a1d0a9afc14925794abe1ef8c83089e322a4dec9bd158148c67dc837d1d9e144415e522d8a0a142415c5223891612246354c738d061a3c63945639e6e46ca1eac3d504f2158c25e92231f1a08340c68181244b49bc83e522383020a3c83e919d031e49ba84ac33b0f09052e025814a99f333e4224844f19b533e667c844119d5236600a88ab865a457c38643d5a44609dc685832b07aa425439c848d0c2a019c1f584bd07760604068907d15d204449378faf0572372431a88d887ab425430a838707aa0f441f584bd24460cac13b926b02ba22ac1dd5223897a489413e50958c2a183c1c4806707d603e425e81810e863fd40ae817b01b603441968f6304fa49bc11c909524622ba410f915f057d42561968f6307760cb4022814b0496087c8af4ecb830205ec83e8f6324dd22ae39c80130092012c24d82b706160a4c95740f98c3212dc2e988ab01f21ccc25e83d908f611b40c0835323fe48b49118f229157425413c827b0c32185407c872f0ba617a49b79379040e080c03780b903d6102425e818102b2438c04282bd248218d4336838111563aac7658ec71d7a399c2909370915712349af937511554de607c84bd26d606029bbc18d031e08329b7d36f21294dd69b992ad12f14dce05588ee90fb148443e5371873a21f2026c1ad00994dbe07c84bd030205d40449174a6bb433c4a148d991b223949ae88da9ceb0a4473a536d863645da84ac4bd212a06029b3c6591fd549ae008800f01b9425630c85d323fe0d4c07c8733096e42541ec922d1e4611ec23692238a6610f40a084210cb21af284ac0f9244649ac84a871f023600e406d9367065609f29b3c2b7060e41b413e535f87be4d7a935d36b01f1488e91180f8a4130cac90452238ba6035c06d936723fe0d4c399817502324dac043926b257a13ac911536b823241f29b4c6590841314e7a48c529e4f3c9c1ad5367896e3e3425f834d0e55418e2869062a6cb0bfc17a82be81f3186407c5363a68a4a7e816815a81f31ccc2e984bd01f2185494f536180c600f4045529f83020d4c8ff922d1e463f0c29981570282415c35e83bb0c4e429415e40f9897a03e40c05095807a1c7a749c6eb051e42526e4ce93253e07bc0f98dc8a53f370c0f88e869d273a4c75681ed1ba941f60ba815a937b0f7c4de423982ba0cac7b1823903624a7a0a5c32b008a012490540f98ba647fc1a9872f0e661bac29980d702ba12f424d905926aa18b41ca9223080e03e40a592bd20fa056a9afca0f1462276c9aec3370f091ac62e984b720ea0d341ca86b10e554d6e18d8166a4f314848354c63a4f231cc2278c62a6b3) (ReplayFast.packedGroup 6 0x1886205836a8c3b018401e81ff0115166628890b689f728b42c88a3089ab14742a3445ba69e20ea1d8c339062e0a241aa90ed0fd50dc62e08e4886df0ce42518faa85570c9c2c885c884ff0cb424b9118848b1fb40e4c795110220e47a441a589fe3f420ccc03309fa06920b5c30906060b7203cc04900a700fc0ad40438f260592004c6d30012010c6ab8dd88087010c0378009048a40ca021c009075a415a004c6d31d8a1b4477381991bb2407c401876f005a05ac13f8ed1001239fc029807b00f207ac07180e51c96384c5868eb303da3a6c120804280131b4c13f8ed11d8a1b4477381991bb2407c401876f005a05ac06685270cf61b0c08f90570abe15944108eb300aa002477183d71c96038c03c400980aa3b14773901f0ffe21ac40c87890ff21ec401684fb249a361c6c285b70a42072474d818d06de0a7432584d50c3a188427680091cd234a402382b1055648cc0dd8301241d0026825810f08ba1234004849f0fa6204c219436f9da249348f390af008e090c2118ee10bda32ca13fc6d31d8a1b4477381991bb2407c401876f005a05ac06685270c2e0ec42b581eb040a40dc75941c983da397c0e88229049a09fa0ccc16b0da61b449268ec51dce1b0c0cc40f5877203d20ccc199084e3e5a0ccc45b09f6422a0b5c6d31d8a03342938397073e0e646ec8ed101eb082c72d40f38392141c3698370819b0dbc0e485070da63b141cf8dd903921b4c36885030a0e3b141cc83610dc606642ad85090ab213bc9268ed11d363b8477383cd20ae3e5c7bd8185006e16242c886f50de6392c73f83cb0d4e384c1b98057011e3b8c82087f90e963acc3ba87d301ea03cc12980cd0e9a05aa1b7c1c90a0e1b4c1b8859906de07240cc85070a121b4432381592612108c5fb8423147a0f847488ecd0eb30a8c7334647833207241b785990c8e05645f68a3107c2043473346478a121b4493d45998da6141c0e483710aaa156c14282830436156c28185091ef60f2c879824a86e33b141cf8dd886df156c2aa86d319f60a120e4c55b0ab22b0436186d30da213bc28485030a0e07241b78ee71d8a3b8474d924d006e065c1b887fd0ffe2144435864709aa1662269ce9708163a3a1b7c4ef0d863b9c7628e9b249a00dc269875906e107260cc85070a06142427786d3164a1b4c36885590a12140c283819918920c74277867b06de07247628ee71dc23a6c19d83610c6e16240c2835721361fac3fc8f33106a16f4388436f9d8a3b8474d859106dd07263ee81990da61b442ac85090a06141c2ad84ef1d8a3b9c7708e9b06c218dc2c4818521361fe441a90411d6607244ab84271591255e0f68f971bb11f762ac86a1191e19ec36986d109de156428485030a0e066429387dd18921a9c3508bd7063a0cec60b895712b20d5c7628ee71dc23a6c3f586370b123ccc84d87110ff216f441a4c178ab2312433d845497af2f8422a8bd697fb040c19d8ae28fbb1f746244b259d8a3b8474d8591006e45f23eec2bd020648fc3ee833515c70c7493f4ac995921a9c3508c9c9593305c34f8c1c8fbb1f743538c148fbb1f7460b86a1051e124c64e91cb06763abc59247dd8fba1a8460a47dd89ba19ec360828f239611545968c950b223c6a22ac33b094a44fc9bc41998da61b44283924d0aaa32cc284923f03310bae3ca92c6833315545f486d30da2156428485550a06141c2ad8ae324d22ff45648c4f03321f7464941999dce10247628ee10de6329c74d8199202e1ffc40c82eb0cf61b0c64c845520ef128499f910c85d7108c0819077093e0bac79050778d8641da5fecbfd0da61b442ac85070ab6108c762839f1bb2018c01d808a97fb1b4c36885590a12155428185070ab62b8c93487dd19652b8e8cb913d19f61c1424b8c8915a22ff49588ae3089a2fca5fece971d1e102c6594ae395c62ff2958c19715c611345a0529b85ea0bdc82b883b05b9375e6e8840b1bad337666e8354a4d31554667524d9d8a102c7734ca78732322264ccca70d3e3262905c473099943e651683df19113c6e87c8f1aa2eb0564211517189424e0a7e8cfd106e50f761f183dd143544ce03081e4a26320ec3539040a0ef102c83b50f988163bda879c2f905ea156c2ac83cd240609cc353883aa16f125479f50998656069c905505ba2de16ac377905aa0474b1c81181709eff128418e84c1105220ac7998881221a4a6c37c4ecb851e4262757c31d0b2243e48d9472586a21c92756c739227939d618b91689c8b0d1c8734dd586420592561c31b158533ee1978cfa9b6b044c9344d2f806634ba66dc0d32601101614c84048b0717742c1480d81c220322e4c48b0b913366035913096df0d045b74c1f86363c9a5c0c33b066e0cd45c04b1f864a059a56cc11924992b1617a82e095870c9458f4a3583620ada0b6c16d231d23760888e7491b3030c7bf47b988ee12041ec44b9905613021b3c06b07290ad629b84ec809f013c69f42278326089a11cd1c30729089e1838293258505de0f981ed1d6903261128584809f1814113823902ee0d9c30786150c3209ec51a92310c26013c56188d911ba1134470404f8bd208e40bb84b9044e0d9c30a861904ee4dac51a923107b20f040b48dc9031a09040d8885702b6044415a8023009e1ee46e98dd51ba236d40648daa8f732b140f88eaf1d62)) (q (ReplayFast.packedGroup 6 0x12347934d3b800e3cdc61f4d3787c63eaa69ac30705f20ada079c56f0a4e03cc2b54197832e08ca698cc5919962f9c65d8e75198d34ae25787229a530c6c2d24d27869a1ca268bc4a12201329e1f18c9d868a0dc264ccdcf03da07cc75d4c93800235742058d6098833dac89546c59dce3b6c3628ee8982f0cb488b4bd7891a39223d2c7a502e504ce18b8133219d0dbe246831b06dd0f761ee90f8964b18d44274ac981f249d24dfc32f1f0525661a9915492af07bc72c487b86863102431c79f11b1079e00081e690b30d2c8ea484f865e169c3834843865e434a412c65f065a0aea40cc28f069a4ba2409c74700c9203614486850ef91ee624c841e8eeb069c15e46078c0e02da3b9c1a701151bce33291e08cdf125c25787310999191e33b86e08c430a247b84545892e150e25584cc89eb1b3c05b4481896612120d2c03703490ee60c4818b0f850dae0618e4e864f00e490f41e98c4e07a416d86bd0d821b3c57f42f38772185c2b7424989b234ea120cf9b069245e211cc66b1d95074e193859109161bea0e8c41f21de1082036c533202500c607789be804f0ca48fb400180021bcc1c48fb90003000401383db0062342c036864680631dd46bc803103a6359c0f88775006201bc01383db0ee600040e841d3804e074c2f880310ee615147c088451a8235920e9c03100de1dd401383db07761dd4018802707b61dcc00084811582074c6d081f11ad6342c29b806d1082099411c41bb8bda40ea018c7750376090401881d31a4100c60e98031103234c2018c2490c42074c0c686ed0dde369429784ed0a26369c20582f30f7213d403180270ee60004375803121123e04422836b0bd2179c1eb824d1082351c6b5805910190dae3b985430a3a0dac6b546218dde1bb40c68d911b26143c2d9c52f09d9092612481d31b21092628c80270bde1dcc00084f505e6150c4228f8121121fdc2d98249215221ea2d9c7730a32009c2f784f505e6150c4228f810c410bce376818d0d8619bc36586c91b4e36a417985b30a66167a3dcc00108de11f496a90a9083909060dd81d31b4106ee0dd8d131af235cc013806307b600041208d0b0c8f2104278c2650f710dae0008d0b0bae32ca120cd7f004e17c427886ef0dda063429784ed0a2609046b6846f08fa107420588131965090628e818d0dda1bbc29784ed0a261dcc1208f81108a205c2a142418ee60dac2058b2483a30eec56041bb9a2635e428c84f1004e17b42b98773000206ec289824103a235dc4228843109e216481d82290b8e093413e42418ee6009c0dd85131af214641208845102e380a120c773004e090427885ed109e3e0481d9089045202d469a424192b2191a0ddcd79007a00040dd82411ae600f400081bb045211dc0c6846f0dde120418888250a3213c4013877310c621544278fb1108a422470186c91a6d009e01387751af1009e0138d75079635fa40bc6cb1b01009e6ba8957004e344c40b8f8115922c960008d731b021fdc8548d4c959335d401389571a26205c7c0901f1ae5205e28c85eb0ae61dcc000884510b635046b288171a1525667c086cb108a35da4abc00112ad090e80b8f730485009e0138d7c92af0ecc9b045b38dde1ba42d942498002369c1248d3490f7353c1248d268cdf144c33748678f6235fa40cc24101691ec637786eb04ce14c2337c0010dda1ba485492d50cdd1dce1cb80010ee64d8440c47738f621dd41cb83a91f72363a005c86710d220d43b9800b015d218e2b985eb0b2920663d883971f72345a3d8c39d0f611ffe92784d68f631dd41cb8001073e4d8468f4775831a142407b4545805a3f2a15ac6ef0dda0ad21d3c48b1efd00060fe800087431bb437585350d6d090e3658fc683a31b2c6ca40f78dde1bb499740278c220bca000c027040e07ac6898d6503a235cc37985290a5e35e46bf82430de614bc6bf85291af201ac025818d0742210c42487b10eda381c69e83a91ab2353407b8023012e000469543a18de614a46bc83a91a8235f40e9c2f30c1e36220e8c6ef0dda06340e88d790a124cba0e8cd65031a009c1038d1300aa074c6c1852303d60e840e8852f1afe1ffc43d82438bd217ac1798d7c83a313d429182071a2600b41b08055030e07ac37786ed0dd60634276850f0a2606bc6be8d810a8a187c422884310023e043d885731f9607446bf8d75049a181c2f341d383d61bbc24086ed062211dc23786eb20ae10f42998825072e1b0435b84ef0ab60b0c36181d31af1009e10381eb060a0c2c16e82091a2635946bc80550a3a009c6c183a7048635cc3ba84f50dda1bac43d85470bd21b0c1798863103235f23ffc0550eeb21243b687fe874f0e846b982438a661bca013c2071a26359402a8d53041235e40f5900b0f6e1ec43b68843004e0ea46a58d8122b241746a64027841235e46b281eb1aa6402c3d888430a3a081c6898243004e35f41d3908c8a8b1bb437484f50742151c6a586c31fb23602013c2091af235940f58d5320161ecc7c082071a26090c1208d7d1a56009c1d484f11aca354c80587b1108614742a28775103317ac6bf4027804e13c48bd48138c0a35ba179c6ef0dd20bca3bac52f0de61dd23ffc3a1201d1fe63478d828fbb0e741d18d8a8eeb0f2c6c5476f8d92360a37ac3af07011bce37786ed031a1454276464789f2) (ReplayFast.packedGroup 6 0x64c0c692bd05ea369275dc76326f1396e0ae8e5a9ac70d2c0c7819302a2358a751c339066a230a749d2c71cef040c85b42c58dca08442e082c49ce702ac0b14e5f89161e1272dc6eb06a63d8a72cc2e91c271fb43ca915c9c0f0fb433746498c9234a2701c7930e3936a6469863d1181362e6c589149b4f064c0c68da5856e046495b4d95832606346c9d25b0571363e38a85ed0981362e31e89749adb24d42c88930930f261c4d489210c8226224c3c987123218ec48f49878c7a19144c34d67895a35b2046cd6712f20234081893d243a4b1a046cd6712f224540bf8d7f127a0c8c19c808d1b160d6c3f5879f231e25fa6c5c73515fe067c725408d8172023439a833906460634883408d86720c8c1ad87eb0fda25fc4408795031a361c3cf9311023e3ccc89585b7095a0634265812f23820c8c05e808d02b5361e4408795064639ca6c1c335066e23f26c0c32321b24de246bc17f11ad35fe0bf88c69afb174c8d24d798fda34a26bbc4ad20dd35be19c833b11ad35b639f906e9ad712542664d6782fe231c48a84970e7624f419c84ad099a0fb46b3831719ba257a6b3c4e909be344489e832f0b5d359604492969ac3047c9884d5ba6ba2492212c1490849095e25982569ab31acc8184d5785ea0b726a9c59d1aa61ca423484751f060be42c24d5385ea0c047c1846d0b09350e8fd8d4290cf1abc4334d4d8baa1caa6a5c66b1ced13ee27d89c89a8f04ac342833f1e95344e3798fb9247d32ae08c90b6891f1b8c24787e499530ce469288d899370ce418d8f2e992714147c34c1b8d5e1aa42764bdda1ce2b067968d28950b12b421f83cb08d613320edc0ab03b645724aec31d23e9256e34f864f0f1e219a2cdc31b0b350bae08182ea90cf12cc3914845892e20f61f490468f17125c25584cd227a197485b90cd00921e2a41bc79511024b1c7ac86f8902f0fa433747f98e621f7619687088f6312bc24b87270a8e1ca23c7c5df20d100ae01581ed00aa466c425476f8a4e3e4a3b6c065116d1dae043808300451bd6384846908e21c9c7b1902a8b6748748ad45ad865e08fc67d8f830b4213b22a3c52d1f463e0a28cc6a1236913ce2be85b289e33f2420b867689ab0c748bb44bfa58e20f48c5447786161ba417e8001056e19da182c4b7077e17641ec42b58d7a3a4c35b400b8016192a121c03f0de901ee01f837e80d309e43a2401d80f61bbc26a818f048600743b7806d102d007615a81eb0486135403d8539003a01a489886dc80d3063c6a5401d8486000437682fd0dd20c2c00e85111e8e0adc338401d848616b4000830b05fa0ae45ee8d5d009213540c7801d060a01a47a043058b5a0c2c3758cab08ee0c1423e84bf087e0b8464d87f9183512fe2d6847700020c2c17e82b917ba357408186e919521bac65582b503d6135423e83a11a1646bc2788a84803b090c2d6800106160bf415c8bdd1aba012408186e919521bac65584d5031e11dc182847d003a055495c8a85097e0e84278d1c10f264b1a25fc3050b5a11dc3758cab061611f421f82e119364a9c60d41e1897e0b840f042b5848613540c782b50a2216b403d881700020c2c17e82b90a7213c436e8bdd1aba11f441d847702aa10fa278c07b048613540c782b50a22205c000830b05fa0ae42d68bd520ae063c15a851109e213cc424876d1aa614646ae81591a251466015903489e7063c15a84ef0a8e133c28c85e910cd090e27884d5031e0ad42d6807b1b1213cc2778d731a2600dc0f982430f1e18143b5478f806e090c27787b10ed735fc28c8ea2848717a43d88d7f0a3217ac1218d7d0a1636022d6cd8900f613542d684f38dd21bac6ab8d5889ab01ec26a84f30b5b0ea468944f380f614e400084d5041a2b0400085ad1ab5135603d8d8909aa055c27945498dda11bc374847d0ce216d4288841e8a3b1b3c2da9001083d13ce6b2830b09e216b400086ed05fa1ba428e8d5302b20adc6a684f30a2219c4367878f1b0513ce6a6800106160bf415b846f0dd211f46b9841f1a8e41aa26ac0011ab601ec6c485490b5a13cc40b8d811aca13544228fb31a5e05646a645498dd21bac6ab87dd007e05642a445ad83de359203dcd891af2185403d820b0ade1b542d681591ab916b66bc8d890c2a01ec105856f0daa11bc23e85ad0a0e00fc7b383828b5b35e46c4861500f6082c2b786d50b5a11f4237841d00020c2c17e82b917c516b66b9840b1b0101ee689807b09e300046ad407b9af23624278820503d620dc6498529005618546c08d6500aa16b43b5807a8b5b13f437786ed0dd23e047d99017034235cc11485070b5a13b46be895b0b222572649cd791b12185437486eb0daa1d0241bcd791b12185437486eb0e821854294909d09e21bbc376847708de11f4369855b01ee3f9c00a8071087e35841c18155084113c630a856f0daa359c1ed8837074a2b040f68d650f6213c241bc3a508de11f441b841d1926320a6b3c6e90dd6355c6ba4d619ae60e7c68947d18daa1f426aec0011ab636041518d4c8b5b140c2d64cad995a2f844458c948b5b18242d64d59840638d42784d578c32132c3a243579fa60d5a6aac00103e207cc6aa44f7a44e1fb2279c00109ee13cc6b044f189e2342a6a7c493183d1526237847d0a91352e28882b49a8f1b0c2da4d4189b21ada69ec3390636))) (q (q (ReplayFast.packedGroup 6 0x1ba406048c186a20c4a45acf43225d0aa614482a891330c6c19c84a306de0d6c0708f3885cf12342fd408d916a0b9c47f4021804225aa00dc08d0dd2006c19788991fc23d8a44cc33311ce006c1978191031a23341a7834b118223dc44c8cef0496161c4b8897f120612842f948f780360cbc0c8818d11ed230600d832f0322063446088f78b4e33bc12548c1811a24bc47389a101de24741448947062e24241aa87eb13361a0c4cb88c100c923be18b8d3691cf006c1978e5b1199237e19a8936919f1244086859a919b02340c0402191de24f4481848d1e55006e00d88ef1cb224f200dc08d002a006c010801f25e122e60c78193221d0b9e1a188c4811b023449e419f892e35da046c2e7011a33bc87488cd04f205fc0cf937311723802466c8df011a125c0c78015003606347598e9b03da376441e808a91870cec19b890e85cf05fc173808d1186237c13a819f1172392a461c2e7065e06440c68cef0496161c0bf86e9032607ac03f828306260ccc1a888c312fd0b9e140817f011a2bfc4bf808d15fe2332046c17f09861cc439e808d09ca13ac467894d12a223141a388b505ce46f444a87a72622047c47386b91ab640544a0838708a224e2473c18f03263ffa173c18f032619ec3418681124a0b9c4a148cf8e7a05fc3988d6f11ce233c4d3831b095232a4461890a91cf1cc4473897f1afe4a9448148e78e6225fc398817f119b35bc461c08d06360d6c3f58f3311ce19ec4ba8f33031e064487388f711864c741a489269187063c0c988cd11860b9e0a4834905cd23de34188e7a37a231a46ac92712fe231c9538964811b09fc04648c18e7625aa1b8c3e306e122d647f88a71296231479a895091330f8c4b847bf8b2e2672127c6430c6e135a0e3c193031a0cac15b4055863a1bc44408795017a0a740e388f70122060c0c68423116a39c40ab81751b8638dc02a80df049e22643df48b589be047c44ec24302b5071e26f84eb0cee0c6c47381c71312248438e87950fda11044c788d506b1071e0e3891906362274460887712220cd445a904c91e70d4c470c69f1f86232e1eb91fe916b2274460887712220cd4246840f0f09227618d8339048a0d6a0e3c021002a04740e34877831e064c8ce41c79116071c470831b031e064c47b887722ee4064465919d125521de445889d0dc60c6c0c7818303261fac3f6879511023c848c593511a5a042408286430c6e0a8443b919d116a24ac8ae80a3066a23cc3f1857704ea073448341c791ee071c90e8f20838f222c44e86e30636063c0c18193031a042408288f91d2e0a8417487eb0fda1e54440918b1a5a21dc8ce88b51256457405183350fc615dc0e348778f3e22740c188cb0672128c77081730fc6016c127808f045621da47cc2a3246a4d4247bc18f031a3a1c5558eb0838f070c0e387be91cf165c4ce891d1116261246ac33906760cd446a89ad1ac624d2472c6351ced22fe89a84cc8b2f1ffc45f8597032605fc4bc88e51ade44b475148e58926137c275867106360d6c3c287ed130e1e5474948bf92f2063c2cb87ff1b4e0bd49af817f1d460634175c49306360d6c17587848fff05fc0c78597011a10940c6923f1d46239447388bf06561ffa473c73511cd1ffe3ff898911f23d7445d48e78956064c0c6869f22aa1c8c17a92d9150923960c78597011a109439f8cef11ca45440c688bd123625e2472c18f0322064c0c6827b06560adc12581590c161b7c6e4869f11ce246c47248bf8326063415b8d95020626b44c484910b351ffe0c6891b0ffd16ce39a91548b2f247c4bc85970b661cdc27284eb1f1e451c93a48b99206231c06188ae8b67248c2d988b90672474c2c8817f117d22e62498eaf11dd16ce491849311ee16cc45c492389260c6c0c8818d12464b9460f80270142161c125832b1b15248e4ba849306360ce417487ed1102432449186f893530cac6ca498d894e49449b6493383260634824491f8b2e1cd44bc891f011a36541958aff0501247e2cb8f270036007c0bf80dd11af1cd46be42eb8c6a1fb417582bc8b2f165c4bf47ff8926269c75788d71b29165e3ff8597011a063448dc8fb0c6a2ff415e48fb892642522cbc18d011a48fc18d818f0326263c4d68989094a0cec248817f11aa165c47d891b05ea0cac16e88f9023e05c43d0879522b622ea48dc08d0636064c0c682b702060594976879291f726b44c792a71269235e19588fa8b2f12940c78193031a19ec347893505c60b7c08f82f502e20adc3d081030b2d22f64d6893711f622f4469c335113f4c2c8eb47ff9266235c48d898d094a26a4249889f06760c6c0c1817f11a645dc931802725ca166c60f87eb023e04a427c879f1e6636940b991bd2256247c047868b0d0e15cc3ff491b91ae0cec48d8bdd131d246e46b833b0636063424989ab25ca166c31a863d02060af448d49ab86762f72491c635031a05fc465922b1b51235e4d689ab092606440c68f2d11f6235c3ca8881231634b440e80a10b0e3c6c49148d786361fb48bb88d69e5b124c2d988bc92670c6c0c9818d126626b449b89ab066a0ba497287ed0c6a18f43ca8923258e040c15f832b11f6475c45e4933867634a43f58f331266439c4b24933931a430c4994f27895e452278dc32b0495343e0f78d0e9dc70c748f886f89dc3128c9314da5831e) (ReplayFast.packedGroup 6 0x33417941a385463f940d148c78a1615fc0c94015802a263a462c015120519ce00a8672918700546a1476b802a1daa279c01509e51e3e00a878e917b005460d4547802a151a2d6c0150b5922ee00a895a8f6300543d8406d802a01b207bc01501ed183600a860c9173005493748b7802a4d5a457c0152241229e00a91d0914b00548b34651802a19423ecc0150fb1053e00a814e90af005442b489b802a242a43bc0151289217600a891e907f005448c45e3802a178a3ffc01523f91efe00a913a8f5b0054965476d802a21723b3c0151221173600a85cc8e1700549544689802a4ae2338c015120d036600a80d88b3f00549204597802a48f2276c015107d13ae00a91fa89d3005438544e5802a40aa26fc0150b3d120e00a891c88f300548e24371802a3e421b4c01522c10bbe00a915e858f005488242ab802a3efa0c9c01509d9008e00a80228323103c01987ac831f0c5c8f5418d81f246420c1c61515c102ce74580b31d7207b46f740b383e607bc6e640a9860611e43944055a0f6305a010cedb1d6607bc74d401f9b6608b46fb401b9932373c74681f11d49005649e818d00420154457801b04ee0c742eb81931ade0d6c3f5818f002a064400f80b3118e25fc98e8349124e3ccc3cf85d7032635bc18e86e30bd2093426f818f002a060c8c79311237a44ac86082c7017e02ec16481210a3e1a243f1857b0b8e216c3b38975113623545fe874f1002257c1c280a906d2382a0c9c18f03220d3c95f418d80aa0084793818c8037006c4bc4055803601544bc418d8302036c0c7819106a24b0202ac2ef0326229c4a5805506e2064c1f182ab00420d3c0ae801b00aa0dc40c9848b097a1d144a884a1098220ac0c68d891ec5063614283710036015425e8745031a0cac6c389148557008413a88eb12a2128415543718326015425e80210036252c453837104ea23ac155849f229e250a1b8c2ef004238cc14242ef9a7e01520c9c31d00aa12f4010801b032606340c08371050a4a442418e5b06620bac1778335114a23a46b681da89071d140c68483122a0bac48d88de890706346c088bc86e3006c02a84bd031a0dc43a289a9122a361c2414371804201540e3c4bd011b38cc0c040558042006c27284df09d6064c04680550e8a3f8445b80ef0dd60d4413181811c660cc2046c76d00ab006c27440218042071c338801b00aa249449b893511fa24c400385970fd624bc7998d1680ab006c3388021011a1d143b6805511860dc445d890d135a26942e083e317ad0dc6461848b063a35343c2835b0c6a1fac799897f09424dfc85f91eb0e2a19ec2f686db13450156338802112a201544a588a711fe0d142458370811b006c33880210b2e05fc046402180360084274c5971279015600d894e8043071c33880210452006c27484e509be13ac0c08e5b062a0cac48a87bf132622dc484899d128e24bc90980070dc6124c144895d0f0a1fac3f687e3183e162431a8795014e4b1c081810500a91efe01081811cb6006c1958915062a071c114893d1b0625e48268109020a040c1ad87ed0fd612343718d4d0f0a0a8431a87e3183e15dc02a41c7917205fc3df80210036063c0c987ff069a0b7416f85970d660554453894f11fe25344628943038e494c7b489128fff19c400d859701191efe338801b0a3205fc3ff808c8ce31efc375802104f6006c27284df09d6064c47a88ff11b624cc0ae8353241221dc49281c324be244c4a784df031e13ac4a686710c7a3ac243bc8771267008413d88f511b623fc45387bf09d2139426f84eb031a3ddc46280c31266070c492834d030212b439b87291c76180c4ab4933831e38fc39b818091eb1efc010801b0b2e060472d832b12f2165c0c091910e660ba43f688811b163d223dfc97f127a006c4bc801b0b2e4de43f688810f2a1fac799831d0042230c37285e904524b1c7a48d2d020618d427c8933122a18dc15087e30aee1654426818312d6226c9bf89850a3e20d21f7c49507de1332010c93d0042006c2cb87bf116e242492188f4804312f401088ae9ab718f43c24cfd9e661e7c2548cfd02e10aae1f182aa9aa7431c7224d4d89162572686c79f1e664c4467ed0fb237933be25590d48037006c4574c3d869e03025fecaa124312f7671c804708452aae20a837b22492a8624a8d6683cf018401e851303cd1de602b808f0ef1269e37f8d5093430a5489b486990a221a23d6c0f10f59265e34d829705c1263e24c865d0e723ab42d1859d0e121b5c17b854d1fd613b24c4c0cd1541261e36d80090dc100b6016839f1fb9261619d84a119f92596259896492e31a9c61e46738e6619cc35085cb0b9e194436d4271862e09c2471c33d11c511de376847683d314d40f4496582924c7a2a1c4950a85250624a883c92731cbc6a9476f83261dba495c3511a99248e24a90cc84730cb411c42f384160bca0ccc2a303310c36180830c8a331cd428c4921800234320e6c0011abd061e0c381cc8d1b1a0c34642f18fe64062176c2ed05e1247e29a9220923b0d248e740bd864202f248cc34925f5244625890de91573eb4455460d8b9a1832487c3171cb9242e1a693388def0cbc37b4907869a4b32186c30f061920fe399883e920712cc60d872691f30a5c31948f78e5a3442473c3ff083d233614a813b1ffd1ec639887b08183)) (q (ReplayFast.packedGroup 6 0x1de64288806870725841c1436186c21de2127c361049d12fe1b084be8ea30d843a84bd786c2493a0c3c361030d2b9e1b092aa8d1b0d84346475386c21d4a006c36100191d6e1b0875a8e970d843a5480786c2201a405c361101520061b0880089af0d8426b480986c2202241ac36110691d5e1b087568e9f0d843a7469386c21a4a572c21d029d298619c833714c12b8632986630b992b061a689ad8e6e49d21ffc12f07fe03624d4c73515fd268e211842106ea0ff44c8c3890c19262e0039379175d06ee1b0848b172a330c4b18337000e128484a8d4d0fd613e479987150e2617142e181bb0c3e3cc24c1c33516ed26068f58cf692f74acc41949778512436a4b9d1d716610ad657382b492cf0f8c65e4869a07621a432548b18e6622c244cc8991a79118e1f688b0859f0cbc3d842a788c61f8c16782a68e171cb467d870a92c3004c20349558f2a462c050894da1320a0a385c7270d2e1c2a49fc32b034e0a3c6c9492986763cbc88048f7866e3eaa470c48d1f55237e8c085ac918b1fb426a48b19f1e174c34b918109be18342aa861a818b015c06287f58f2a1fd2408c3db0cdd1fd61b0832909264b1c0b380f1005e3e52394c7e3050e42c2239c28f0e3110ce46f937886cb0bd485843638e5e210a1b0c363129a0d84224896686c725341b08453070e25521b0c977134626041b088f3129a259c220896106c625ec219836111ee4c9418a8929203224fa1b1c4730dc60d844a6848d06ca0d8c4b3849f100a1fd4223882910fe040c4aa84c11e9218d4211837509da25cc1f188b088e7253c1b044338fd620441b0894d06ca11cc39488c50e5a02dc8d0867b11c2127c219811f07ae3c8a470c3610e5a25644b348c586c20d4c4a6898b088223844c8472988e61fb444087950fd60d841a9894d091a0d941b186e31e924b1c402849f11c2103c4c144738fda1e543f58361129a12341b28363129e11cc4bd86e3100a127c4b342fb89660bd417d872922ca23122c0c4b307f6126437487051f06199c17a82fb118a160439444738cba12644a6848d0e5a23dc89e82f5062a059408184230842143423987270e5215f4272436186c206024d2d12b231e4c448de85b70172047c33d891e934724fc4a6836506c6458c6bc499d89320aac3824993852e46124c7d23b232e197c1b486a38d461b6a391c6e9230e465c196865f08d611a42d1859d0dea139417f86330e46173c1b44015802a168c2ce897f8d461a640c9497987f62b924bac5cd0ed925b6560910c8feb0d941b187f492d70c6c932495f85f248ca4adc57f1f05255e144911e9273172c49c49518b521c324a7c14304ad25361b0896c92971b1c37c49478e9201924a2c4a524350e6e042839b0102008a49ec65d227a4a2436b49378d3e24d64658f22922746cc48987ea92570f74260491f846e470a48ec92b0e91245e1a98fc2922733f40eb8284920b1d1403242d183860b42472c73115fd0d861b0893e8feb4b1c249909086c31fd41b08954902f22043ca92c711ca3d221b0c361102d1276255901486c312b424e897307da0d844b08495099a1cdc39e898112f612a4249891286c311441b048c9892e1cf4266436186c223244bb87f512aa259c6b3849508862582464c361120a23244bb897b122b125c6b3490586c225dc8a88980919305fc249831d0dc60d941b188c909521f9448e436182fe25cc1b088c891e30e0449148a58e6e12bc2e98f8f07da468c299914c8d7f0dfc1be800f18a512760b4836086d70c0c17d87b086c324541b2836312f6247c24e836b06c2260437288a486c3127448f87f506c20d941b187310d7e3664452c7e70fe64db21b5c7f506c212a44c0866f0e621afc48288b1079a0daa24ec91f0636125c49a849d08c612a4253898112ce1cc41fd8fc110462294482916f125222c448b83b11e56047c47890150b4222f249ac33906ca0d8c1ad87eb100a24dc37289351302161c49e491f86360ce422f849112c20d6c3f5879f1e6605c408f8937126a161c49e8981123e250e21691bc927b1cc445249378fea25541f088b0926b1fd44aa833906b61fc43af85f70a7a25dc39d865d130d24ce1a887b0922b23242498933122a2602499c93306720c74371836506c6001c3c287eb0fda18d44028795094e05944b38103216e103c4b0493386720c74371836506c6241439a897726da1e143f587ed0c6a18ec402879512c2129c0b28e7712cd24c619c895c925f48d47b047f58fea205a493c28f2505205e0bf88c88feb1fd440b89810fea249c39d893f12ee0e1c4b38c9b1c89249e42287f4923f26044b38cef2219241657f89048feb25ec48f87f4924b18ec3c2491f894e0e1c4b3491d8fda45da48dc79f12331fac9b649158952244a3fac93f06720c74371836506c6124c3fa846692271b8c1b283631d76119a488c34d0f6100ae164802a837312dc0dc490d851e418423c903e921719640c945978b2e05f21abc33b0dca084418c835692134d1c664490780ce01c2481c4970e1923fe9bd92bc91fb2fc45ff8cdf0c8a33fa35fc4971f5a1afc998837c8d7f125c7d68f830e0a0bd419685110d7e42aa47ac04723cd23ae10d827291d30bfc7b248df8fe61fa43f58f33067612842458d8f1a99236e246831d23d5235639a8d2a8a4f0f6c8f542f387c63df207ac52701ea) (q (ReplayFast.packedGroup 6 0x2fdc226838717bd0c7e322863b14e1066e0338022826b03c409a810905810236093808d033607e639e819e8337066c65e41f7865e34420cdc127011a0c7c4728c5714520dbc65f831b19860cec1ad87f10f761fb43ca87eb1e661e7c4b1817f151a463c98891bd225602e405f80bb023e19ec60b867d0cfe16dc2dc8e9d263638c45f28acd038214fc0fc81f701be066c0b18bd709ad0dbe5148127011a315c18f84970e7609fc4d4883d0636330c5f28c85067605fc1f0835b151a1fac3f687f109523ccc3ca875f221a1c7433d893d195d0c7e65e8a2918ae049c046849712c62e5419b831b063e149c65f828106b60cbc3f587ed0fe23e0c3cf87950f061d7c2c3817f151a0dbc0618ca9122205bc22f8c2102424d6c05180a71022128a293ca29011a05fc1b78127011a28a418f849711be0a0218fc73102fe0dba046c08d197508ce67d84e48377113c59e408d98ae28a40dd833b011a12347948b30811b023462b81bb024e28a4246831f197e0cec2fd83df190a4e04081844f195e12644d186550cce26420ddcc57011a049c5148527091a2ffc11981ba8e4b30dc0c04233a50e2d3469e8f2912c22a7a0ddca29024e08cc0dd4527824e28a4119827703772a340dd8b94863f169c39c8cfb109e0c6c32785cd0c1a1534293861a84674cac661408d811a32ea117c7c9062e0cdc108822f063d0236514808d046631c44b3848d06362602119c08d1452315c1f1848d0bf6330a0cec58f033a08ca1b7ccc3151a4a945ca408d94520dbc0468c71091a1c947198b491e520cd406d934d18711c9644c8a9c811b28a462b808d11322a34246831b07c62ffc9ad87990f2a1e0c3f680e906b602e419a8f2302823082046c08d06df28a44b38cbd18ae0dbc514848d16623cac5ca436f98ae28a4093895506dd1b260d3920486df1b241b78a8c8d930cbc2468cbf12c62e5418d8337209a0d6c3f687f10fde1e543af875d26b6028c0538453089e1b24657872509322f9408289830ea21d8405c934d1e4625cc6104751800a1d424c5c0b92699260e29f90e5266a1b324b9c11f121d255609384b70e160d4c0c0472589320464987866b0b52168421083fd0f1e064c29991fe847f1cb467d85ad047e1ffc34e8724929b04d4160c2c10019252639688de902b1a5c3ff45af84e6088c2d748078c5a417a3c3c5a90b42064a364c67b0d9247e48ff45358a6a1b02349ccf719ea30e22c8c4f90ef114b619d8e132365128e07585f721ca001429e875088c70c840b341bb89460c6c6544127824e33020a5c4850c62101a093c1bb024e052c62b831d1452124c0bf880712ba1e141ad8cc3151a258c27c87eb0fda12a464d879f0f2a46f438a817302e2462c963861f0a3e15cc05f80bb014e314a0a5ca29135205fc62b84931e4e0d443758a8d0b220ce410d86930f0a179431a894924ba0cac765827502960364901414b892630842c883350d261e144ae8117129218d42c3814b0845049e0dd8a29024e315c29684630e6e12bc1f68d6b02fe2984349446382fe1cdc1f684631542359c2e988a520f6157c935827d0c36022495d469389261e1465f863b195d0c9e1938fee8a371cdc2314127824e146c0dd8a290a5b330c5ca8d3b02fe2a3228dc127037628a463a8c71170e4a940bf8a7c824f06ec62b8a290a3605fc2c8831d14c20d6c3f587ed197e2e544b18949151a1e7c3ca8881092624bc19580c302de4d6c0b2918d0df203c405180a7195e18d40878ecb0f0e3084093874a8a370c7428c851b06b61fb444087950fd61e7c514817f0d8612f42c88c21151a2e544b1918b258e3d2469680c302de028c053810301e218d42c3812712aa1d2c5f28815111611620ddccbb0302315c0dd8a29129a1a4c13b852d12c31aac4b04693929a315c514831d09161a4a4a6cc57037628a44a682770a5a0cd43558c20929b28a44a6859197fe32f42c890a0929b38cc0dd45f58282440c350914a837706ec65d451b866e260a0ddcc570a36060451481bb0a5a0ccc19d8337066a2ebc5bb8ac9260e25320ddc2290bea06ec93889488beb08a40c681bb89160c740dd85f48ef31de481d451b98ae28a428d852d066e2eac40f8af28a5b0c741ad89730fd9146e0c08fe118ae146c3a4852d129125365b2892f175925265f2892f197d14b6245852d13161fb43ca888123164b1c9a889490142040c31a8587129914b61958353234202dc29682b5060e306c19b833516ee19c49a688b920c1306e195831d1cbe4374826451b98ae28a4245831d19de146c1a986928a37315c514848b063a146c349c9670beb47ac661451b94521c3c361831d12ce2e5400383370fd61fb43f88e5f1a9a41344b18cbd17ca1f6c3ca875f0c6a13e42c481090542041431b918b0146146c1668c210282440c94686a1132e306c36e42cd830e0b3228dc6930b7e146c2fa4cef99322eac2198baf19de0cd440c8b7699df0c7472f8d4d209a0d6c31a8587020625543f64c99863a001c19b87ed1cbe353482686350b0e040c4aa480b8f8a202a629c0f118771d5c40549738f2a25ca486c32b02ba0a3c0a0834b269a483c45c890c98371b4c2ad878f23fd20660a08818982f330c65f868318412ffe0558b308b2316445984bf18ac21b624b0c33b066a30ea436c64b10d62022428c6ed10d9201e19d8339153d) (ReplayFast.packedGroup 6 0x16396895880070e1c25e8181036a1a34291800304ee0fec002870125f2123449e8b6f08a63172138c15d17f506d60da83db0d1a148c001827707f60014246886f0cf617ec5b78453031e33520dac15d003a148c1fd84b1071e0e442f58523000a0e441c783fb10de1a3400184bd0e861a543468523036a000c1fd886f04ee19ec13d8270836b148c00181b50b4e1264197870d0cce19541b741b58d1a148c1fd8005000612f43a1886f071e0e440da8695a10e1ab406883d70c1a137c1b8861b25ae45fa0dac3fb10de19ec13b827b03691a363468003122e034406b932b0a46001434a8701942a114c50646958d2a02e4246893d06e241f403780eb0f02220462e8453103a323234acbc708a62f42346c0030ba647fc33d891701a2035c05c85232656123483a8277000a09ec346837120fa1c7c01f84230c6a0ba43f587ed110220bc4e18a0911c62792346c5fb0172123425e827b06e241f4037868d08a62dc43b08d5b12111a362468cd301720dc483e806f0e3e00fc21186350f0a1d8419b92e28bf72fac2298bd48a4712f40c0800526520e1c0028c510006148c9958005091a4abc38085fb191d148e25e8181000a4ca41c3800518a2000c2919191000a1a321d3c97f169a0e9a346c48d255e1c042fd8cac8a4712f40c084bd093600147fa815d0e86245c00185d326aa47fa015c5a71d590016015838f00060fec0028d3f10de1a644c4860c805712f40c08005000600ac67d884f0c9e0dbe1c7860c80570dbc01584ef98aa0e1c2268c4886df0e1c53e402b800600142918387071e12842468277169a0e9c26088291e664dfc33d886f0dbe10042aa860c800b34fc0018005070e0fec8b68bfd0e724544437867b04f600ac13889eb1432275c4fe89bb0942260c1448ff084e309c4250896c84e327ec4f38a0b01d22712015c48d036a24f463084a1005506d624681b50942443444a88970fd21d8c1d384c0836b2fbc5cf8c2b15ae03a60e18270800b12f40028180805713044c18e3c800b000c1c38a7d0c32000c39c84bd09362d940a18387003a0e3c13b815d091a1b0c2f48229084e24dc250836f127a2e142608345105220b47248f330f0616dc2e185c50e2619ec437891f080202e44c0860d036a13bc748827b01d603a46858005030a1a340158eb507523122346ce811cf20ea434681f10d290dbe5a68277074e0dba5b2c38f0da6155443784010c190e9e25e8909000e4b8a1b7c48d074e063c1b74b4d8942123425e87f30fd2130448483df06520914641493780061ce4291c38722a22d946564003800624dc5a6838707f612c425e801d1fc20e3c1c885230bd712645a484848a4712f40c0802d07220e3c1fd886f0cf6328c1f883dd091a25542298ccd09ce148c06883d706e23c1c5c38f03073a0ea42f58ef11bda3c145cac03f10c92e1e8128f6d0845139e26e84e72036159c2d58f0717073c0c2f58f04969b12f43a387491fea253c0c04b4989320efc1e082ab06e21082512c3e50f0d253e197849907f612c40ae8917090a0efc1e991ff0d521abc3c382ab0e1924de0018937070e12f40c083fb097a25641ee83f110de328c33d894f091a25561ee8b6e929f0024781839d07523bc46f68989048524de25e80031a7e253c0a18745065e2552001c93700064c8a50fcfdf13b328ec4fb888b149924de1c384bd0302050c6518003091a24dc4a8c3dd12a2113451f8a39193a27724a8c9d9144a327450f484b810a4722380c3df18a2114c2268bf5031e33aa291c917210e1ae2001c387000506a6197865b12a1000e25e83dd07e2000c768402d816e0f5c48b4003897a000c3a4874707e20f7400e81811fc2328c0a18917126a0f4421d870118a202e417487610fe201bc3c180e9000a3b340ad82831d9e07ac0168ebc800712f40d481811946050c1c780030d4e45b49a491d914e2100436d855b0b5a19da001c3dd097a0fc40d4818112b2367c5a4849b097a0fc41ee818102863a0c65181691b3e00742138f8d1d6e000c7858b4d086a10ec73590591d1205644b0400380b6148c16480030f221edc4258b7783d60a0a0d4c4bd07e206046518143126e1d141978b77210e1a9c8b6834b231247641eb80d122a610041c7876d060e1e1c0d48085253e092a5bbc4bd03023f840a189370e8a2d260a1893719460f742468b770cf62d245b7cb6f191d2dde1978143126e0f74246823714e221bc8a9838f08020a6c3c3870d0c6a196c0c9821f0b0a483c2db83331c9232e42268c1d16a22f825a6c48d169a2d262268b4919712d365a68b6f89422e0c9c14b65889a32e25a6cbe1021a32525a4c4a1098220a47998713221a260a59ec31711ed2306375821b11812bce19c8994959b38846f580df1ca52b267c6820d05052a666f18de70bd6379218fc31f15312a7e1f18ccc953b2a745e88c810c8a31a254ed00717a618ec5e54a8d87c6316a53eca27089a286a538c46b1d2929862c2819293531b3c15d49a380024a824c8c33b13070d145b749818b3e100c82c497f87be323a4b9c5510ab2064a2cbc34f0b2d259e200843e92ab398c4aa8f9e92c71a643c349619bda3c7c72a49558b5216844bf493d87be312246fc4010c6520462278cd48f77052474e475187c62fa233ac5a90ce9184e14a80c08a4f122c66b44a389be18342aa861286df)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa2408286370c861f0c1658217030d29862498eae92930cbc2c085a1115d1c2e922871c8c6733ec19791810e16252417f86331eea2984383463388d616843c38703046618ca275c4eb07c9062e21686cc831306240c587e298a318f41918d52987b06c401147b1865a1ec261cc90707b129f625486e514fa4702610c4950841238e47187eb1f9920de1948836929b4a8c4a647c989d646d20cbc1970f924c9a178c7a705e10d5e1448356983b4b7c2e842c1a10e054499d4131858204c260dc4eb0e552536988918f237a03c406386831299305e2658ec697fb0f1421d4bf78d0619222d4c32f0b5214143864bf5871e064a5f8ceeb073e378a309c21b0692184a25fc0f1097d2f9631e9318950b1cd434f8a8511a92f8634f88d5023e2a125efc73522ad235634f88d4978f047c24e44fd94020f8c61241a389fa068a2e7c4d90b9d230e32a86671135173e2e788c2975f28bc65a91b1166d2eb6570861a975702ac5874b879672456c518454b865a197c8cb828f0b46167491b847917e10ac6195815d06960a3c87f93130572483c8e582b108f2152a37ac32b0dd61cb432f919719f6168437a47d98b521bfc2d087d907ca226a10ec2210f350306147834b02ba030410e832b241e2e1a572c30705f20aea2a5cae50a952e1e32f91cb262611e40a7903e96fb31cc3408c1092970c7419d937911061fb4799888112964dfa5bac33b066a30aa5b7c33b06722a5a5b2c335067229d2021c10300852d36516915b166925fe3ca897e953f12648b785809537179406d92f694fb0fcc4024a79871e1942532c1d704191e6e1a48fe289e31e6c8ad41dd868a1b940ee41b789e21b7208dc66d023606da530c64f0325219e02488668a470fec291488582be22124d1ca9f145d25ae19f896a89e7406c27942b18562268a119c72d04651c2e25b870a931f1ce44c741ff8e7e4b9a0f3c1ff03cd1e2e39d878a874f0ce41d34a1980060232391c72d0e45264e34d899294171b4464944f18a2213c237ac72d0de90bc618c82f093fb0ce49314245865209124f5c4ad2345076e19281da91771cb445d49d7817204bc8e049d5865e169c38649bb866e0ce452f49a5866e0cec19c8a6493430cdc19d89e693070cdc19d8b9e92ff223c3d089a49177196c45d42bf857e161c8e64015802a3ab2064c3c3019113ce7fe84f292db0c8433c49639586059a4add2330325256637792fe92ab155c0c94951817e02ec3ab491f83be247a4a7c641153524de37484991cc1120637584808f730fec3dc428b89660a2a2b8c4dd0ae1247e35a82e2915712c41eb828a913b08747d2486790ca3d1c386403b807e00ec20f482d82b60e441b8481d880220720a6c14d1341207635688f88a3b147421047618e0e258c36d44d389a61d840f68dd68ec33ac42058ea88b2f11fc2cb46b9807e35120f8cedb1bb207c475946479d223b1c0f78eaa87cf13641f345fd90e2191a2f5cfc92251165e2009303241e064a273c3e3173103e61d4839d1bb500b62ef8866800712f40c080f9000600b427391910d72000c2f5802c89cf12f40c0802d1946139a277c44f18cd072619481c8805b00b427744a38ed641f21b7c4b50286165a07cc0f9097a48620e4c1c9111d03e62fe8003097a03e425187e102321d0c939923b06dd128e2fe8003094600b41c38c508e3f12646a545fd8e3e12f400187470302245c2fe874911721d8238fc4bd0e3e1d1425e80030cbe495c0c088dd02861a2417f90e10505097e19a833713a900b625e818104be000c2f5802d0d71139e00184bd030217ac273802d897a0604001818d030217ac375802d129e1d223d6c37d0a2222aa3b0c14311ba1a240d892571a6a19a43d686ff246622f48ff425f870e1d8412f91728ec3000c2518760902318242a68a60894748ec1c7860d0946198c1c388aa8ec312f40c08ca304be12f438f848d070e254238fc8f30301097e25e81810006097c408871f031a1ae63b083fb06560e1c08c886f0a661ae4999829324c1204625e9219097a060412f80030e3e12f440884e78e8e208c3b0882d091a12f43a383fb10de0e1c33d853307e2255435c845309ce3332408c25f0dd6253c25e871f0e9200b238fc4bd0302097c00185eb82321bcc0a192731139097e25e825f03010e9e19d833514f1097e38f82770bd6000c12f83a70ec3421c45c8760874f0c6c5c0835a84bf17ac1d380030fd61fb479987951e42040c3b0825f1022000c081876104be0f7c22783871915204618d848d23d6204212fccb504be32e23b0c32b051e0d2c0a89137146a1a222f5c71f031a000a1d3c71f0006249c2f58b8100060c6c7d392390636123440e9085247212343ca88811e420e9c26084a1081e1d8240eccb9094213041d3c387074d1c7e651871f103a0e1c18d848d07ba47ac66a8453191d207600192db0e3e0c6c40e835b066a0cdc5ba844f16f920763f687951e42040c3f88783122e02e40ba881d105b0e1c1ee481da37203aa38fc003124e23cc5c0831b06b6000c3f687951e42040c38f865f11ba050c92b882505fe1a2238fc8f30e3d1d869a88cd68e3f000c38f838716991c7e5cf8c9919ad13a64ad84e88d2b1acc171468d8b6e4b7233ac3fb22d9181e30c86068bf747642b093488bd71ccc4ac4523865e11ac20087090cea3e0a0dac21b1879) (ReplayFast.packedGroup 6 0xc6c1ad87f30fd2128424684c107be0e1c7958b2a800b074c4ed800b000a074c0608a19093e0c6c12289f5125218cc4fd4245801600140e980c1143200ac22089f0818348e406085f30636286424f8245125228ca122ca19140e292c86188970ec63f320e9c0051432002c0e98b63093e48e406085f309ce12345c0851f17022dec1488bba83a7286424f83370a3e28640e98be9005611045f141d3943248e406085f319a20c6c24691eb1f9a4bbc27e40058016091400289db13de197c196833706364e041ad81030fd60af415d8f330526345c519872d016e46848cb869d0afa143c0c94005848a002c0028b6307c60ac4246831b23d6074a158c65f0561074e2468afd1e520f544c58b80800b0cdc0e98319091a147c794849f1612001404642b18e5a02dc821919683a7197c19683370a3e4e0424f8103011a0af415d88dd02860bfc0e942458016091415889e113a61ce44c78823011a11044ee42b1848a002c4f78a2d0636152c3918739131e208c046833710d90a463479170848b002c122829116d22bb429682b085230a44046843315ee45743ca882b093e123427384c08867197c2a587230e724b9c9718b81093e0bae18d88e0852312344c78005124e2bdc5c08f28848b002c122825f891a3cac5804245866e12349c08f2b020609140468447166a197c39c92e716410916412829105fe197c15e814303a7056c01e86888017002c12f81d3143227bc24f83e3048a2dac245831d08663ef42e484c116da0ccc19a858710562d843ca86a10282440c17082e305ee0c1c9ad80a103fa092a0e9c00b04be0bac4e389f913a6074c7a7937485d7002c12f82eb16d6207c57642eb87c619e419b8fcd0fd63ccc68b82eb09163ef4757808d11e62c22175c6791f9a1fb43ca915d160d097e2f484ed121a164c31c825f05d518e62458a19093e17a41f184c110561e544408f2114b64d422c9c4ed143228c4486849f048a2dfc2c5c3350a3d091624f82448a3f123418d8d3689db17a4140424587c60c6c24688f683932d7c8ae8a4e8017002c0e48b6b16d209141588aed14321b0c1fcc33b091611041fc4245801607245b5848b16d2274c12282b1a4e22db2122c33b1e510726122890d039227844f2848d04be13b415889e6839309144868003143207242768b9883930cac25e851f17722eec3a28b7b0b26430c0e48ba28a3f2e045ce851f173d091612289e117722bdc2458f2906760cd45dd881916f509164ed9271048a2e7c19d851f8942122c3c28d4d26f2236c31a84f90fd60f7c799871526fe15cc33d851f0c3e171c31c885b12022002122cafb0a5a2752005c00b143209142c5464b8d36477a2c5cbe90d8649c4114833717da122c22083f917dd09160058337048a162c52482eb8506069c17545938cca078c76586e10db60a4c589458b848a002c276858b1466123419b82b194321e1422a84470c6a19ec34782b10c7227fa1fcc31d093e0d6c3c28d4d07f21faa2c5ca19066e293c18d858b1e5e4dfa2c5c67b0d1e2164504424580160cac50c800304520914276858a848b0cac11482450b17043c66743f99e66162a122c32b04520914087c0070fda1e542458337093e0c7422087851a9a13e43f987eb0dc64e048dd935b050e029c05187e3042e165442688530fa61e243f383f9021d162e27c84550e2a1a1c43442458656335c12286651a26078c7658639052614cc360424588820c6c7e687eb1e664dfc861867b10b230ca005c6c30dea002c4fc89f5138e091493889fa848b4dd43f58f33066e35342c9858b09161e1445184a10e2a4dfc2e2861f101221ac122864a80171bd419b800b149213ec6a6486d86b61fac2208f33107328fc8618a028017002c276c4ed0e6649da005c48d24ce0cdc361835b0fd61fb479987951072273c45089d10f0a35349c0935b09421c549bf84f9005e103c2e285c30c3e002a41cc33724ce0d6c3f687950fd63ccc24686c314c21e146a684f90b1628cc45684a10e2a4dfc2e2861f107221b2530c33724ce0d6c3f68795091a2e1a37ac6f50cf23f343f6879522ba2c0237ac6f524e20c6c7e687ed0f2a45745ac848b16991bd637a8a609607110465c4a6186363f343f6879522ba2cea37ac6f5024e0c6c7e687eb0fda3ccc3ca90c326fe19ec42c8c2923ae2c3a37ac4a1066e12d40a1831b1f9a1fac3f68f330f2a4dfc33d9015091a3eac1ef8387190646c459045f386a61bd218cc3e30942329c2f989290912161c18a83191f3e2c0a4ead271177d1de62b98778933b04ec9a140c58672001c3f587ed0f3e05cc062817092730ce453044e581720bb20f9c013001e054a0f2c733060a13947c740f983ca03e45f841e587320e8c1d28ddc80c33a6c76d802103e607940308dd883c3078416e4655893219544ea48c385ee355a089c295022643aa2e7c451189913ae39789390b9e13aa0eec1dd111d1d8632e84228b1f163c61d422f8f2a2c7c0b18461045d158e2b181708ce31c247c1850b0ce11c9e3cf8d61236d152e39c854a89d724e4397899d0556168c2758368840308049bd46a386363372119c72d046518ce396863284df126438688c3043f087c13741ab869a06aa154c6a30ec108fe086823e8223044408a8022847f1904154423386a208fc23491430e4e176c1194a9f87f62a7a0c3c3290dc6)) (q (ReplayFast.packedGroup 6 0x9ce4d184c0844321fc443879f1e4a08820ddc7eb0fda1e540dd422182e206ee3cf86e302e6062417541ad891a24aa0bcc179037606b210ec9730db907f6194879511024a2c0b241c18382315a0f8c3a706b506be35387ba835b2d2c0bcc44108922d0a08dc9510431045625e808d0892290206ac0ab14b1033e18d89fc816f14a42b44069851e4444027811080ab48b42b6404f82c20872026c4bd0302013c02680db00aa46a41a78f2302aa0af4572828515ea07f41048273102a1b7202ac653016d013e026804f097a036c7a6404f809a013c1968055022a01a47918155019e03548ff85e10bb60bbc15d82bd052606ba06acf2302aa0cb4906930501aa046c72384ed05dd046e09f8139069e057442b885d04420ad206ac32d09760d3c94c876f0575033e61b8284809f013402784bd04f246aa027c04d00d23c8c0aa8115097a013c02a9305069e2084067830705f24bf491485330235033e13985d5050901a606780d5022241f202ac28f02824444791907d019e0442027c4bb123a4682026c6ab00aa12f405a804f235e328c2688cdb02ae215c72381ad009a05e4329866500d215949184179809e46bc05a8cdb10ae391c2688157009a06b469a8ca301b60d3c2be854b06ee20ec1394115828604541b7404f80aa07c48d784d102ae013c0bc86e10db62b94156828482f301548d78157009e04fc2688ca3097a07c456c849b0cc6194c23b8179077e064c159855100e10ace29986de809f12f40278744855b0d3c83e815b1042180c13941f1816a46bc65184d119b6055c42b81f1057a2f742be41f19946134406d834f0afa143c0f88d35240507c6651857d0cb219b4046849f235e04fc02a84bd0e860d3c0ae800105660ab41318389208201c40f889bd09f514d627386dc80d3083403485348b2730cc8618cec8a97328c287857c86df23741b744fb891a13ec26041d9810e056a02ac1d90cbe015472391af10ae02d466d42d398c2430c604405583b2197c19680db050a14dc39c85d700a907660ec8279194615f408c866b05a513ee419876310561e544148f3309f645742a5457d811a12f467c8c630892110419d848d14823ca45a1454b85d22a9a29bc6190c221c1a0ecc32d0dd20d3c25e87471046328c14280b501b646bc66d88571c8e4a043348657060e178c13981d9044e231c381817889df3a0c2168f0a85730a3c3cd8001057102de33184ef0ffe02da29ac5350dbd13be33186530d9e13ba0d7c1af0ffd143e33686590bc5046e989811b121505e60ae817889f726e486189c485770d3c0ae902105de0aea277c7ff23fd13b60ec8f3c89cf137426c86c089c70bac0b844db891a329a25fc87f110e1e7c792817124fa4b1a25cc3890f0d031649c80c4886711040464115822a056a1eac44117250c663ca88c485d7015c25f81648537001469f42598292002e35a853705c500160058005170909162718f5a83c7073c12c418d8c620a6a005c00b000a2f22005c2eb000a002c0c68245011a112418c8c5d21c60464195835303c61994379927324ae0a4c3c78d1307561db218cc245011a112462e8245011a127c2f99223088228446338c6b07c6136c25c42eb850206360c6800a848b12f448b88f3031a091438f874907ae02da122c003031a23cc48b80b9091a0ac427782eb048a283a175c44f162d0ac650a8b1d018231fa122c3e3106103061f183d48017001400580c1142a09141c387008183318406082919432112462e40c1868a030404682910cf621645be429189421c4c44784490f2a457458e40c1868a23740a1827d01820d2c9a686891172021483e40c18182097e1c3893c818312842468f7d22e22c743418b0a801700140608c610016000c046890d141e0d142468ca7181e1a3c54691708017283c250848d194e2c6c108915d1efa002c3c983df181e3ccc62790c303930e1c04640c1800a318400280c10006072404641db888228420e4c1c106560464871866503c649cc92b8d1305fe0a4c1f589748383110462a40c1800a283c060804f162a0704044827c81832c541a284a122ba1a3406041c1894224f47be40c184223df492581da80170d14147934d10b2467405c867b03821c4c4498254800b002c5b1800b13b6002c00280c1143211245cd40c181822bbc2968b9e8017072400589ee839300140058beb021e097a005c1c9001600145178449089e023438f8a2683930724005800505220cdc50c84491432127c4d182ea852328643f08449088232d20e4c00b000a0724148848d1e56113c59742918522072618d8fcd0fda1e545d7848d06360cdc38f866b10460464046849f1a6e0724027844708460ebc64542918e3e0916224808c83933cac5ab400b800a002c0e481d39432112451741c99462123419b8d4d0392252c519818d09f5072618e835b0fda1e54246835d26b5043e2248a18801700140058a1903920cdc245849f063a34dc114832b021d07262248cd280170cdc18d80050016122c0e48127093e112469b8f2b07f22d740c68b5683930cdc0058e5f0c6a122c18d835b0fda1e540e481d3048a249406091d7168909160608ceb23622d720e9c119070e41b20e4c48b11b6252c1ef83871651002e19b831b06b61fb43ca800b024e11248ae8b5a80170cdc18d835b0fda1e5400581c901830634140400b866e) (ReplayFast.packedGroup 6 0x2a4a087c291021e027c001808d089208a40e984b71735074e0e9809e896f127c191848b0dc60cdc0038d370fd61fb43f9895d0f0a3ef43ca86430c6e4e040b381890212041415080a301ca03843e182170b2a21343e988350e9620140e7842b0ea90a46148809e821f027c0878cd284e7127c22482728947286404f4489867a061a23bc52b05c5114e272934c889f11e436f444d842213c2152c3e315210656190829d032a1e5c8f182a488671a7c36f4419862e4062152c2a51ba90f7e17b8ac486df319c2208c7086cb4a9c60441ab896e06aa17cc991171a0cf460942f39892111c62b42e786423e9a166c28f20c10aee19f833918210ad624c842110ce10720d5c6a1035617642ef865107ca0872137c32f093219c43ec832f04dd07f624981fc84b7155412d42b382be184a0dac15d03690ac614d8b66855308a404f418d81fe063214cc33d05990a2e0ae898084c711b4274425b8c0220420d1c32f055100ce01981a284ab1e7c1a3918f02361f8a0f2c387024d0766220844919c9072e2bc85c70f8a217a04fc09f1a7d044e09d81128373174c83d812f0e6607942aa916f0c350516279812e827f2f5c401413987220772098c06d084104763cf8f3312864c4207dc11d02be1062052c14506922674011409f826203ec9959271014a01344b683310272036c002809f027e25941c38175037244e4444876308a63f3c62441b9a49228ba0bac4bd121228c209fd27106a606e40ba80d701a20dc409f81d90b3e36d4089829907121af209fd27106a606e406d80d701a20dc499586eb02ba1ac490681cb2006004c7ea409f809a029409880fb027249c41a981b92656036c00280d701a20dc424680b50ba649d42f48409027e09540468965070e3e34354825b0c6a40043e8827d03d6098c229809f1c0a387470d8e0d10fa385204fca1b013e31247718c8c84c702d41ae8e051c3a386c70692791c29096e246804d016a108c8028e9104b60d742298c4916e2356c646425b9c0a0a8c70f4255891a127c260844910560d743ca8962827f0134052813101f60f3409cc5d306a606e4995927109764d3448b8f23241a05548018393242903ee25e804d014a04c41408a9b20622bfc26886ab235e02d407d813f0272336c0118255260a1d2482b837708460e24155425586a61bac0ae872d04aa1a5c34e833108460dec131425584aa1efc8ff42558f7e13d20e5d30517664802098c1cb026202940ae808d096a050c80a85330722328c1c381dd000a095412d83df127a14b4590425b891a19ec25084c120ee45c44158345132222045c586a72272317212ac0a5026202340ae84b502864054299839103ba123465183870cf6072c12a86a7145e283c4a584531445095625089910e26225c3b182e9141d072e59d815d014a04c404684b502864054299839103ba149c0e541dd87f62d2449b4131814a04c40ee8b3b13920f7c5908b15055a05e458741dd864a077412a915d0a5a1e4c3e78f330dca0b4c0a0834b0d564d345c280b9068a084417687e284ab07740528a0f055a28040a0834b02261a2408b815b088e021c50d41dd891a072e5198c611e563ca45cf86ab16e905e60a0934d0226034406b8371094504c60988b3b091a0134580832123d62c52098c49f1efa123450792251465045650b82ad141103061f182e6815b11242238a20814b077415882b3000a02940568a11022a245c58b8c6901724574060879d18ce22249958f6118d504560528c63015b0774056849f11e60232056c2b1014a2c5c0ee82b1014a2844179927118cd029615982b103ba04540528e59165d029648b80b9084e00140b4848d139622cc4ee833726ea084460f93810fd602b405281050f9e096c12a85b723fe0a2c33d8a03121e072c0984115856a0acc158808d022a05e4224848d1e562e9215ac1dd11e60acc002831705620774046849f056a272c578848d066e34dc9388b40856b127c513848d05e63cac9388ba285670acc15882b5089232d215ac2b505622c5c651808d093e077415882b5142246a41798c66856b328c158808d093e0ad408a8179091a3ca419a84490d5630c215ac2b103ba17d48d48a27056a2c442c58b40856b123479482f3066a30ba158c1dd0866245c05c82b505f2222c22788f319024cac15842b58866077448b80b906360ad400288f30e3a222c3ca87ed089e0aec7e68bbd15f203049958bb68577278c12fc3371329077612f848d03ba0aec1b783650942113458b8f7d07be0e1c625444d8a5a2cba1b2c36518d90dbe15d80050642077412f89dd139628fc508834526ea08441ab86e50fda1f0c501828706960e1c8c491728577328c0eec1dd04be31520eec48d04be0c6c046849f057607741b2833b0a5a0ab45788b111f9a05041a587eb27024e2c4078f3302060f7c068937f02b62c8c33d899d0ed50d965a28f2b1751077615d80050636097c4ee89a1139628fc9ba821103ba1b943f587e302820d2c9a687cf09c90aee12f82bb06ca14b415686ab16210d962468b451e520cd43558c348577097c51f82ad0d56280a12fc4890576318425083650e3a1e54415844109821134046825f070e28321b2c43305f3328c00242bb856a0014086898327010ad622082b399460232156cf432185077651f8a0303ba20e2026c29d009a0a6a149c365104d))) (q (q (ReplayFast.packedGroup 6 0x3ccc169405d867a017419a831b091a128c24f810f030e34dc668405d813e0134002821b000634fc1a7805d022b0cac4868ae9028221641d092bc815b1ba4159804e813f02b404f8277000902b60ba848b015a0aa42518115031e2f3c4a583f8831f04540e280ad01822f220bac0ad022a07140da84a3093e12340c780ad0ea213044148f3302ea430c0e041c5815a27ba0dacc0501822f4a0bac4a3013e00140ba86ab036905d6197800506923ccc10d80ad237a391444c931d0cf605d45e8418f822a02b40c789f1179603045f941c1978227a40608bc4836b02b4535418f8882128a08ac10f17de02b604f8005022a063c13b848d094600140da82ad1132030461286ab015906d624684a3093e00140878a8d098220a4799811d038a0b4a0c7c1150946001425e8a0f0e36070208ac11505ce061c19e84a3093e027c002810f04e609dc6684115831e04540da8005013e128c15682770382030461241c1855a28020dac291022a063c2468005013e128c00182770382126432e81cf036a06340e341cf86ca29ea0e0c4a30882302c0e9836f06821a3c1f19170831f12340028115013e0cbc0e782770382076c24c8f9f0cba06a42d0847907ca08741ee818e83b7001404f827709461104659833b09461104250851f144d070604f832f038212647cf865d0352168423c83e50dba14a43c341cf8946112404f8115000a0a4413b833b091a12844d1938a822b128c0e784410892076c2468005013e12dc13b8215036a063408a84990cba071e2688420822b127c08781c7022a31b4674833511dd076e0e780050d5608520e7c33d1132061a0e2c6ab015a29ea0bac1df0cba28947cf4115821e110461a40ad854a063a02ec10f1855001625180ad00ba001469f8b85055a2dcc2238179171d02b6251800507a901760878b9f000b02b402e809f1432045417980ad00ba04542458ca71a7e001404f8a190882043c62d8c55088e31240bc82d31812224434787df12ee09ec55e4115813e2864154805d068a12843728d3f000a045418b892904be39d43f587ed0fe61d8c79987950e2a1c4c22385c50b861a1c2468b3d085a10a49c0846322c6062408481050146038407287c50faa1d4c405885510921ff43aa81f5212e09440e287c3099e0a8414f8500822b027c50c805d09b6316c0e0844918be00ac62e40ad813e286402e8345094234fc0568115141e0ab49a58713140219ec0a082e304f6342a08acd3f000a0c8c02e84a1141e24a451640ad80ba027c50c848d0892128469f8005039e076c10b80ad005604549a6814102260ef406b80d109820dc40ba876b02b502b604f8a1900ba34fc002844903b629342d38655065e126438686670c1a0e2405643bd862e0d147d34217942e00ac50a41db891a027c50c884703a6076c2208a3c83b71ce42d38cfb109e193c2e6860d0a9a186c1ed818e83a7027c0ed8a18839f017404f8a190892128469f8005141e28c4517831712520ab4503934d01ae03442208a390cba044c1b8907d0b3e00fc211405d9a7e00141de832309161bc4371810f03a6049c154849f067a0cdc0c38fcd167a34dc3f587ed0ec6257472f87950c6e190c4be93812316042408282a10146039407087e3042e1654426874b106a1f4c0e784670856017225bc10f19a90ef669f8005021e123404f8a19093e0cf419b8449077a061c4778cd719aa00ac66843bd821e2c0a19ec10f18c10bce1a286e3000e11543f686870d1610a44c291630b8608ce44087950652462c7a48d2d077208ca173c10f19ad0a6e62e8d3b19a508ce05184f9101508560878a9683b310bc1de880481bb058406e41c7821e110451f41879466043e087809f04ee061a087c10f030e071c02641ad843606ae13a9202809f0cac0278069051e1dec8888c3c821f027c0c3810f035627d40d688991c6629ba0d5c09f0356286424f8187035a076408784bd1c6647cc4d8858b14cd076650c849f021e06ac24681ad030e12f419c81d9063a2d1c69b90cf23e627a20ecc89913f106ae0d68187021e027c11981ab1c6629aa0d5c10f03a6023444c81aa835b043c0d68a69030e38cc04f41ad82d234fa0d5c44913ed061e14d810f9a7e043c9388d3f05e60c5c04f8a19093e043c719848d03b21b8c10a833d145a2e6400383370fd61fb41738e5f27021f6c3ca81ad0c8618dc1508109020a118c0d587c30146309410b8186867b085404f8a19088232ca10ac1d90dc6123404f8e33062e286424f810f04e60cf44ed8337000e23dc72f8d4d27021fac3f683dd0c8618dc1508589021204143ed81ab0f8613f410a8187853210b40c3433d813e286424f82730882289a0ecc09f021e18cc667809f1432127c18b810f0c6638cc24681d9066e2e72179cd3f013e286425b8441021e0c842468e33093e316c50783e318aa2e1449d84c10b9220a4415858d0b121f6c3ca88811baa118c37c8109020a0a84051863705e6302419e8299030e1a440968c3a85e7027c00181ab05e512de04f810f0c66317a139c48b07c625ec26041d99a6e28c20e0c1d30381043e0ec809f096e31740e9808d091a043c24c836312f609ca0eccd3f03a6023408784e526560762272c1d3011a12dc24685e904e620ac3ca871d196912de22484a283a7000c04f410f821e027c001808d08920a440e988991c66) (ReplayFast.packedGroup 6 0x6ec667429d945a031c62d8091199a0a74668869d05262fa418d8bf709523094654814917323a7433d869a853b3334063829317d2316c96d8c250d4a0cd4659849125d6333c2f98497065a19bc346817f12663e0c1ed865715222e6406188310d2e2cd2149c29d18b62fa4149809119990a4e1498cbd018e05fc5488339145a0c5c73a8be5000a334466788e517310a7e352844519650a4e063869d01220c5c19c83550fd61fb43ca871d19661a944b2897919a1095e0eb83492622151c8c7422b85260d6a048c0c7053e2fa40488ccf092e05fc39d8a9118b60ce4115878b19661c741d88795184a1fb40a491b305e508ae12b822b1849095e0638cbd02fe2a4414f8be904ae476c659422b98b60a7c5f48317018e0244667817f152232f4516800517320ce439d84970a3233441158cb30e3a1e4c3ca879f0fda4c448d9811f05e716b459a422b818e146466883390e7634440fb913d05ee2cd42c391b30156065c3f5872715a1024614f8be9018e316c0488519184a095c1d88cb28123316c668829f17d20cec19183590fda22048848cb30fd61e7c371896f018e124c179859b2632009c40b802f020a0a8465e87c302fe12945168091045615dc54888d904a90a7e063827f199e316c14f8cd11a5200243328cb304ae30940bf829315210a7e62d80c704fe333c24983290a32309419a825719660d543f6879511024b1c8c58103081e028451686fd0156161c59a920524e6069c14f400989260cec69493190fda18d444080088ccb031c39a81fd1af233421d8c0c70c421c745a88ccf0f2a18d43f690f724aa2cd212bcc5b07622fa43548a9104ae04cc65e43b1818e0cd418d8665195632f4441879f018e433c34e4257818e12541fd919f17d21e2c66786e3069e33445ef82571732047c1d846a982fe031a352cc5b184a33343528be9066a031c5f286a90be6334460e869c8d530cd45f28ccf018e05fc5488bf7101a334417d8cbc8d4b309462d8335018e1a940bf88231522333c98c896b0c6a32ac04646a5999a031c34e8c5b063640643f680c717ee25ac668808d102e17ca34ec17f1521002600486e08d370cec8a045ad8b5a06a427086a508ee113a34bc02d0f0d1a3624b87f88cf3125c3ee4671a476235434f86df0db614143c744e3894e138a0a7c14f2686008a149c28f0fd60a4c3f645478172047c8a582dd05ee151c474466d8e7a21120edc0690ef503760ae80dc831f076c0c742b78616000415b466980ba173a118c3370461164614791a68b03124c62844df86564ad222cc87712ce137a10ec447043a0e8218cc319258d066620781991f6a116222bc39d0fee3de422b45738ae61642297c23310090bee1fd84970dd212ac1b58581153e12142bf82fb117a22bc2978d2a8007000c4824655800623f2018c0030061194e0018d308c9b000c4094639800642b2032c00300c918c60018aa28c27000c8b546118006484a2fac0030ff517ce0018f8a8bc3000c49645df800628122edc00313bd17660018a628bab000c66445d38006284a2e7c0031455115e001845688b3000c22c445d800611722e4c00316f1171e0018bc28b8b000c61145c3800630622dfc0031819169e0018c908b2f000c51b458b800632c22bec0031859152e0018c648a5b000c5d0452b8006337a293c00319c1147e0018ce28a1f000c53b4501800631ea27ec003189913ee0018c7889eb000c58244f3800627ca278c003179913b60018c0089d3000c60144e58006273226dc003166513460018b18899f000c59f44c180062aca25ec003157512de0018abe8947000c56d44a180062b1a24fc003148512360018a448917000c5c4444980062ec2223c003194111060018c7c8857000c66544298006340a1fcc0031a010f960018a4687c7000c5da43dd80062d521eac003190d0ef60018c9e8743000c5ec436f80062e421b2c3251ce5077e0ef8f3e869f0d1c2548817111e1e848de81710cf62f1a1a0c6dd0e810cf62da88de863f025c9a242f38676353a173c7371f81005e00b83c115550b4e28190728567125c39d84cc85531bb43778192854b15942ac855f053f0a441414009801233c441742918e6a0a4414f409f892e027a14fc35121550a4640a914484e711e49a9425f8006340c6218c030c42338a0f1c003172d031e0018cc4815f124c18e86e326da307c98c80270fd61fb431b86430b121f3c0c48795258e041408482a10fc6024405787710e961d3441a80c70b7e078a128c003151d0876001888b1921085e32e90b9227908560018cc683eb000c5f341bba5d60ce4249831b26da06ec4fe41df92b229e20edc1db14da18ec53941db8c7a253a0e9c1d31dca3b5a0e9c6350d8e3b9476c41cf800631e42e78c64838f000c63c8bcd0c8231920e2c003133d07060e08adf0c7a2ac20e0c63b0c822ada0dac4b1071e165c21f418f863e2a920c3c00318b105d60018946822b1a6c47c410f80062b3a077c33b21cd030619d8912813f1cec2d6405d800603ba026c0030c9900162538ca88007001404f804d04ee0174087833b09460c6c637805d021e05d4060809f009a001410d80031a7e0d3c08a8c2482eb043c18d805d0676128c637809f009a001410d80031a7e0d3c08a8a00821f283c246809f009a001410d80031a7e0d3c08a84a3093e043c54684c11052)) (q (ReplayFast.packedGroup 6 0xa2460f87eb08c21f8a145c015011909c60558a3284b702ac50d423d855601220e7c73f2349071e02488f0836b148443941a381562c52024c923009242da0c1c4951cc1031e0638b830bda17bc78841758a9e25520a7c14309160d14220414386760cdc1f141378dca1b8c21440e785621c74296401582fe0052020c491190500c62068456802b04dc0ba8159006200540a785d30c9a19a409b817501a201040a184b501ce04e40a6876b039d053e0a78137830e19a40188ca3026e0ac427481c7034504de0c38fc3066619a401880151946057409b83f903062f942148391071e077209bc1871f860ccc9a680151946071c09b84490b92255c296413786360d6409b87ed14fe15f209bc31b06b21fac3f681370f2a06d20e3c187269a00c400a8041028612d41fd9015071e4ccc211841d0206121c2cd4175828605d40ad414f82ea19a40188041002a328c0a184b5029e176c1f182b10c9a174407387ed14fe14b20dac71d0a55053e19b831b0cd200c400a8041028612d40ae83590fda1e5444081b5093e13cc7b0871d029d06d619b831b06b21fb43ca864d01ce011a0d1c337063605ee1ac87ed0f2a011a073d0150f72108c80183cd07ae1d0c96b4047808e039a0bac17b01ae034400a866906e2068c0ba81388347005433480d101ae0dc405c8ca3028605d424584f1038e152c11e871d0f261f3c176418386360f8c274870b0a3d05d6018810301a2035c1b88ca302ea0f8c7c4851e82eb040c2cd80478922162a018cca302860d4c79188ab126a061c05c867b008e017446e88b90bb6177c344815b063602144718030808f06d41c3815d0286005479188ab030e328c30881a301a224d43578271010a20b483e8047058a060c0ba85670502096c2d44271836a0e1c0ae8143002a3c8c455818719461bac020828b090e0f34138830704160b02183c611077a0e842e18d5b12ae111c5fd85a684e3050c79186eb0516061c068882d04b7121c10ec2e90fda1e5407341b5870e050c79188ab1946061c49a867b0172005402081b50506181c160831b064506d60c1856e8347127c2ef84f317ca255c0a7c48d17f6165a09cc4f10b7e152c4ab84fa821b117c79440e7863605940fa810d0b1501061c38015028601e425a8041269a245c1bf90150ae20e02020c14301a2010441680528083050c03c859f080602e40bf806f02b2223489b82f7060e090c0c3850d0a2a0dfc1388fef0496173c17487f10f06039c5d585d511a6136a00acca3002a0a0c0a1817f04b60e1c0ae838f11e60054001813900a600540bf838707e20f5402082c104b623cc0bf801500061ba40328ca302861b543698a7110de454c1458689028a0bd43864041994623cc0bf825b002a050c02e814f070e0f540018065071e02140ad80f90082011c2ad86d310de0a04200832f0f0e0a4c0da414f82fe050c651834b210e1a9c8ec838701a2035c1e6814f00f202141ea8425161a03e200ac17f04b601740a18ca3002a0d2c84386a70bf647644b8838701a2035c1e687390ac2053c10e8079010a03e200ac17f04b6050c1c788f3194612d40d190150d3200544c4860d00ba061c0fa85c509b6078c1ab842a802b05fc0c3838702fe0f540bf8ca30c22050c0d18387003a12d480a86d30d9e0e4400a825b00ba0da403c838106de01bc0ac808b072609ec302861912da470c1ad80b90fe21e0c07383b18156136a1b7c82d002e056a1b4c42302b2186407c430189e2152c445850085ff0e4404542c59f1a08346e483b083470e1c0a181a300a73b3c029837e834705fc0d18739070e096c02e821d02860b1411b86d3078a0b02162c17f03461ce424d82c5070e007417f86150db90bfe0ae843a858b068c39c817f04b623cc16242c185823af41d18ebe85830e741cc8ec6834705fc12d838f11e6328c17f85610aaa068c16086350db61a6418041a399460bfc2b08369034609f21b4cca30ac215541c7864f0603183413e42ff84b605fc0a1838f11e621c437082ff06d2196c0c985cd2466186c18083cd101d0bfe37082c58c6a0b0617f805d09220b1427882c109d90bfe2a5851f11f6149a162c71d0f2a1fb417481868583425412f425b85820e1c12d42c1994623cc0bf82c10bf625c449387390b2e13cc445848c84b705fc65188f30ba60c6c2ed83e5028612d42ef825b0b2e4054689867b09e60ba4144836e84b7328c479817f0582176c1f285d304b6263c39c84f306ae2d4459284e484b705fc2488ca311e60b042e9831b0bb62684246888b09e64bd44c3825b020605943ca911284b748ec46e814302b60af4572825b007a1a2417f82f51351096e11b86dd04b61b6a160c5d30636176c1f289a1028612d451685c11252117c1ad87eb0fda3ccc3e787950e22059c0b2867b0142040c80a82c102b6165c2ef810d058a13cc2728283040e1dd415f865f091908c618d8230876312dc25e84c109461c743de841886df266c3f5432389fa0dbc2e188e309410bce25682b2857f0cac3c2895d0c6a0afa05bc509016d0a7e7fd829f1dba17c476a429f9ff60a7c2f78ed2853f17b47fd41779d2205dc64b8dca853b0d3460d429385ea4a52079c6db01e61b820ddd09f262a0dfa063cf191e2617c47834091853a32f40488c5b199a26ac668829f018e0a4c5f4817f069a2a443d88339094e) (q (ReplayFast.packedGroup 6 0x8ba030c1eb00c10bb6249883682db22d41b0816c857f0e6401742a185420c8c2d983030dd623541e7818305da22ec15f8bc918be222c62a42bf85da22ec8a882bf01210bb6191873521050afe31a83230b660c0c375869f11aa0f3c0c18735150a0ccc28c82a10966055c219836f054a141424384c7005e0df43c28f5113f228f45a88a08854319a439a867084e31a644b3425581562bba11fce81085a3c020fcc271167504d6721813525a637f20fbc4170f5503e607c83bb005d06be017856f01f1066e24b866882fb06bc8ec415182a233ac3228c0682a318ec31e8bf8826b038c0708daa813b0574242809d02f9047604e819a805f00bc6244041864a02ac8ad911d08be218c3e3402f8082323c1ea817f026a322c0178337023a0c6c1ad87ed1502054404681f703f24bac64141f9823a32320fbc25507a9054608e831b005e05442538005115203145114135823a00bc17683d4823b0f54017833706360d6c3f5879f143604d408e402f805e2e3a0a8ca1b02a2305402083d5191e2b04048415186360544645833506aa1fb43ca81f7191a4bac497849311a6462c963931919062f5459080a1020618d492382be83ef010464783d51c0e02420a8c23f01220f548a888a4809f0d6c3f586e30312124c49787ed0f2a1e7c2718968805f00bc1ea823f11ca3232017c49307aa08fc793804f067200bc7578090809f010402783d502fe2a22027c02f07aa3c9c0fb8a831366013c40f8a86809f23941ea402f82a201041ea802f165a3c9c02788e51655013e0fc8b26805f054454083d5047e0d441678f2702a20ce4150808d009e4db43f5879f219e305428c8c8b077a00bc64643bd994a2f945ed404f86720c6c00e925d1a4a0074867804f18290a861ea936d0fda0ef440b82a0877b0f545ef8c8b0fda2204150918d19050a861a882cf1919095640b8c8c847f010464741f98542295a0fbd1af20ae40c2020ca1b03ee010419d84931e522c820fbc1f9191901060fc8c8d063a08fc02081f7012212a46548277171d08fe11f81f914460104516833b07aa222c5f28a1d1542322a11fc3d5047e05fc4d9423f847e30541ea81f9144601045168bf71916002639f8008847f27b419581f914460c7419d859083f3010464481f907a9010619d86e507aa054450d831b06b6254c11f8a810fd61fb425492a50f3e3ccc02088810e2a1c4c79d81711e5204749ad81650b7a16e405f80bb191a029c07882551a5a1d6c311858d09ad0e8685b838f05550dbe36d85eb0dbd0a3625483470f3e3ccc98887131c8a047c33d849d0119096e92e804e847f1e546bc41f7950205460bf83d480830f54799879f08be124c2488c8d190604d46478041221a322c33d86810d06023460a84ab07f612748e08151150104d62498c8d08be0f5409a817f150104d61ea88d911ca2e3a08ec7ed0f2a125c378935b04b60cbc08e8c8f0e6224cc37b8a810c6608fa08ec7ed0f2a4d6c12d90e90122028c053915b063605944a987eb1e66010464590e7011a015c00a8a8080af1b94799879f0636463c98891bd22564a945fb805701e219f42dc81350eae0a3412a404182fe0cec18d827f0e7601040fb906517aa1c74641404186760c6c39d8497008244f432e90b907f602341ad87eb023a2a02020c33b0636096c1ad87bd00810da6235920a86c712ac45f433d85de289a06ac0d51369088e37885e90446245401542ef81562cba111c2230b46167423c873921e1088e1778739044633ec19e884308da47a40c9854d089d088e39c822306c60da432d844e86d30bbc39c82230c3614dc973934925361b621b1c2ef0e72088c30d8363092e06041e6934c86c70bbc39c895f1f0501060208166861b0bd417b820302ae0b72111c739067a0bbc2aa86170a9a15840c9827d04460c3424b858508ea133219ec64f132611ac382422384fa0d24111858508da1c147c186d105ee413a177c6030e721b84438865b0b99096e12d8b20847f322c6468b8f07aa125c19c831b06b632a400287ed08be12a404687d71e56323c5908731005a0cbc16389491f061c2460a8c830b420bbc11f8bd485db05fc646873506360cdc00387eb14362a043cf80c3000a05bc5f08126854324e4590412992720032017c22915020234006c493094e0ce418e86e312d20d6c571895d0f0a1fac3f685890f3e06243ca8171231604a4091808f005e00343fa87570ea6001410c87d50f861f9431282a10f810b2e1c0859906fd0a5e1a89114843b138430641c581b64cda0e1c73d0a89065e5f58a9d06721a8c65a410f97d20bb4682864519c903a60a486ad052e405419e402b8b9e0174015804d830e0c5c0fa402b843a02442e785d500ba065c08782770b8a061c0fa81e305120cd480c80e903861a8c3f5867b0b161f6c24c802b05960d8c970804c832f043c13e872500ba07d40e283b109b617140c3842b0c260d540cb86a30fd61fb42c3858b1e661e547568463042a117c5a941c5838a0c84278435787c60d141ee421d8302173c04885d5030e01741ab858b092208721abd32b002a0da402e835686d3017439c865286af194c2b0932c868b0c5c055822e8273017409c4323802a0602180c05d06010b166838cf5188907060e082c515d50c1e26e8d4085db18f43208ce6858b1bc40e08add0c8a2ad2160c33505d2) (ReplayFast.packedGroup 6 0x6dc4da81250b9e07143378a30838b06dc4da85cf0e6e049479389db0686283c0e28a2f0542023428d89c9039602e446b41cb86860bc48f741c58b9e4bac513896b0a8628a20dbc353135a173a0d4c3390ac5053e2e7814f0e6228ca0a7c5cf140206a40a78a3305f6289c4ab89ef06c20d4414041a985d21fb419a85cf1462067e9758817144d053e0cf85ce828305fc2e74137937226dc4e289c104c2270a092c3ed20cd039e12880030b89035e2ec80030b9103460db80f8800707140018669002a194a023d1d70249000e06880030446011c0c340d18cd201342e78003044604dc35583b10baa053c0a0834b0926462c3c987950f9e1fb4068937909161344229844c81a3462c3ca87ed029e0d5422040038d560244068864b0b9e000c31c90810932035c0c386690cea0134046814f06b61fb407384a51252078a073c35709d1035e0d4832f0e1a16843c3827308f24842068c34b027202442e781410cd20714355934d01a2035c05c8015011a039c0e5815b0206061c0f18f890b15072e03780eb07c202243b5829503c1039e0a7804d0efe1e043c18f330f2a1fc4073835b250a11020bdc4a50d3504e62f4817b005619a40c08139039613a427885c726f21fac7998015218602320e5c5cf02f617a401586f1060217a40bd802b0de219a40c0813904be222c2be82ad051505ee0c081cb02f60b04145417b827219a4026871b029e05ea0e5c71b0cd2173c11184b70922072c27882b11e56011c27a44b78a4e152c29684931e56011c26741cb82721c6c0a78669009a1c743ca87ed06b6173c11183008273060433485e9038a00ac93884930de2173c32a81391dc6072a25ac7490542000a0cdc19b066638ba259cf05057e3bda251c3e101210cce2ae83330a0e3b1410584a1805e376224fcfa906cd0fc61f18cb486670ccc28385570aba12841f8849e89430ccc283855d0996127e105849a893b08b4246449b9d7a00bc6e94373806e0dca199c3330aae0242246c40b16290cce199855d0a1214142ad83e1141e12345138a2f245624bc4f7448d87f228ba199c55d07c2173c2ae83e10ab6283c28385030a0a28bc51884970b520ccc8498731139227bc51993710fda1e5438e8e75144e248c04644758cd60dba238c49118a911a63988fc088c7132c07c44618e7644f2228d18b26b612445d3407d8a1a01f42d7442182c2008a107c20f0d25102e02b8b36868b0d147dd82f4868b125419142f585ea3bc41d28de085eb0afc0178dec84130bd43bd419b8c0215ba0a1c46b029211a4334843f0d4e1254029825903360a3c23684c7028603e45058209035e46dc870828084130524147860302f24d7c47f82f5041201520bccb0d2385050e33484c9033612540a4846b08d210fc353828f02b248a417a935f08e211bc83c808520e241fc71a91a481b71a9c5384047868a19a42ea81c5269a036c0a18015011a0c6c0a0835b0fda10ac3ca8455008e19ec0bc82e2868b0d140e281e30b9e09dc001434584a217540e285cf1a7610aa0e2c1870816173c33481c505d21fb40f18125068a07d20e2c1c50301102e350818111964cda0bcc01502f220ea092c187024a08521e9c4ab0f3e275c8c743c79b5a0ea470d439f9be60e746f0436d9c2a0e7470d42c5a16e367461042c189f611142a542ab8f92172c693429f895a21e474c426f8c5e1ada08ec49507f60474242420f858a11443408c468397171c445857c831b10341cf8f7906d90576205901f1ef20e7a092c09d125e19a40fa409d80ae1b0c2ea86690b9e072c32682e90fda1e54023826f0b9e0244361864d00ca06041a9815d0cd207d42e28289066a173c17487ed0f2a011c3f7875d0fd61f6c3e7804d065e1ba400a808d0d0a485c08f81251e4602e404e818d11820c4c0f1820f0b7642f416086e7014e028c14c853b0c7e062a04ecf2309760d4c0ae84990dd21b0c242809d07a61cac98280d7078e0dc421084bb06a61bfc1559299053d072e2ea85e90056072c215866903ea173c36186530ba21fac3cf801504a230fc13b81e283971cbc2758fc1011a11142c5405788c229644e484db00ae2cec18d81cb1672125c39888e515de001459882fb107a0fe459741cb8672272426d831b03961fb444087951ec2432c98c918b009e2c04597863519562ffa230c17f09b5072e26d817f063645dc52c40579a521fac02b8f3301de2cc426d8015051a296202bcd29165e272426d8491063623b43f587ed1e661e54077935b02ca2cc405380a30956015c0bf8a5880af3ccc07784a9195246f4895805714fa19fc0e5445d851a1faa22bcc5d04fe2f22228c6850589112e78b8f0b0bde3c72224d26b13d5111e1f0844684b70d2412d444787ba17da221c305113510e618d8004886705840af876a88530cbc3c391c8883b00fc16541d1892a07421cbc2bf1de50db61cb836c873f0e5c22e402f873e00ba20cc541005d0e761ce802e80ef01dc017407580ea00ba1fcc451005d0f861f0802e874b0e9401743e5889600ba1f1c443005d0ea61d4802e87470e8c01743dd8a7a00ba1eac33920450bee39882fa836b142426f405980b206d2169c5f905a50be65c082f8877b10e440342b785fa0ada1ccc6790cd10dbe346866886c31ec4334433383364e1a13fc27f0cd10886249822085d70ca4175422f862e))))) (q (q (q (ReplayFast.packedGroup 6 0x1fb40b481f5042a027407380ab045e485c96781e2809b19a402681810006184c1ad87eb1e6605a400a808d0856430c07340538dde0c3c18882fd107e0ae201dc35f231500861ae918a801b0e1c005c149064600ec00683ed237e131c010801d0282002c1418053029e080c042816d05c500f619790f51f061e1c313896680170524191800d07da007426391bf001600f402a82852296075c0b588c3015d015601e8323001a0fb4010801d098e46fc0a4800b0962096c19785231f0610fc3568786807b0524191800d07da00840a091bf007600f405a8cdb050a0e6c029814e807b0c8c006802107da00748df803b04b609d42da803d021e0ea41ce8df91df2056420e403d801a0c8c1f691bf004205240a08eda80430c8c00683ed237e052400584250d4e4d2436d8505040a15aa006c14900aa4c8400683230962052401086a7087e11fc23e83df046e015403c80db1ace0bcc1388425001e002c01d803d012e40740bc40978dba03e40f38096801b052401086a707be015400780110222003204bc6dd01a218ac425403d82920c8c02a802100f2036c6b38425007a03e41028284807b0524191802101b6359c02a80850509008602a81490646002c01d8097010a056401f803d0072008404d80fb01d2003419588c320fe05141b6835d07f20cf20a2c3a3057e385c726814381c2002207dc73d050a0cbc8e48429134e2072074c09700aa02140a1809b004200f401f800f00760054258814901d203ec3a0414382921acc34a90311a1503ee2da80fb0c0a183c28b929d17e903ee2da83310c0a183c13e891f0a2e064c3b385831fed026e04d802180aa025c01f8323007200f4042803b002a12c40a48fc1099a0d8c24b81430cf61ad401081410ada140c07d805f0c0627aa07dc5d704ee469405c85b5096603ec715849d1d4d03ee0c7813321a20fe40a88cec80430084899819f0bae41fc8d240218b6a066c01081c0812f015419184b10292025c266807902e9025e02a81490136025a064c0c9074a0ea477f40c99be20e8c6f4409b829206da04bc07901f101561c88323029a0da401d8149012e0a3c02a809b084a1a9c8c483df001a06ec0ac84630daa080204dd2db06460da40a481410e82026c19681590019015604b805506460534201802306d210042358d670192026c0ac830d0019026e147832306d200ec0a48463086a0f7c0dd4055812e0964147814d00760524045817d02b63b3c07c8055086a0f7a04bc323029a0da401d81970e761cf404b808b06fe06ba04bc149064605341b481970e7a11ac01d847d08f612c407d8403004610040ad8145012e026c0e5832f20f2081c171824b0d6a1e1a0e5c0d90501051619183690e7a1cc439d847b007612c40a483d9086a452c17183df028a14c48518902832f0534235803b08fa11ec25880fb0292065c212907902b5065e0a6832306d205240cb81b78c2a05020cbc03b0b6a0534235847d08f612c407d837f01f2022c0cb843503a627620cbc32301f200ec2da8149032e0b9c35986950946074c30e8e91038a1d645f54197807600540a484350b6a452c0e98a9317360a6c66a414d8722065c0a6815f82c2057c0114197864612c40a4843f0d4e0e4401d8015099a0dfc0a181750116065c0db41c59dfe0e7477741b78962133424b85b50336063c54e8a1f0672067c243827b1e52102a0cfc5b50336287c2518ed083373c541d18f08832f0c8c25884cd00760dfc0ba839120a105d61a280f8829b0c8c2588149087e1a9c1c8803b0992007421d837f0782008c0a6815908c61854085403b8646044c1c8801d0076008c0b083c1030500ee191849502920fec08b803b02b505b61e2843b232a05aa087c1c10832043a0a0c56f066605020a7c39f075200bc77a4141821611dc2b34133832e063a064c19b0c1203240ba410b8ade0ccc7b74107a1de03e2062c0c51b360ea468c40c5874a0e8c68e40af84c610ea006d1830ef600f410382fe8013283c0068141136a02bc4f78009146209fc5178bf7140212a418d8339115a173c34d916922ee4a3c33d8a290fd61e7c799828d144e12442cd8c1f0216023c3dd894d13b500260a089b5001a12a418d8339115a173c24980c5145e04cc50092a7145200241a78a2d144e166c60f89fd0216041c0b64009801a00242e74133801a0c6c0a089b5067202bc11589ee818b04cc006c5cf146603140068ac1145900362e78a33018a146451780af13de0d341b08a31058605044da8939033e003451440c5946602bc4f78141136a173c50080c5145e25ac514819f14621cc41b78f850cae1a5c0a7419f863605044da91770fda0ce40cf85ce818b06dc51680af13de05044da88ad0b9e09fc1508a31145224e4253812b139203141ea89db020649cc1484133828226d419c85cf25d6135422e8a26815f05044da8a0f067202bc2e78be5146204cc51388cf088a255c5198a2908d22802099c5cf015e05044da8a0f06722f945188af30fd60a34519873105f628a44a083e4815f283c5178141136a173c0578a330a320a845008133145102be0a080af1462283c51785cf0e7626d44678649144e19ec99e40af945e173c0e28a33141e02bc0048a2c815f283c0a089b5015e24e44e440af941e05044da8347045202ba0e2c141136a173c28c82a1140228a40998a0e836f) (ReplayFast.packedGroup 6 0x35205ec2a102f2093c09c80bd19ae2a5462f819b26da16dc14d87ea817b0224042815904e60bcc2f4806500120a840c7800b010204e403781bd017a29ec952881f170a09d458a40bd83d601bc5b2831b06b61fac3f687f10f2a22043c180eb01da023c05382071a5a163474881790926207c7a48d2d017a068431a85890f520af43e98a7d14d506f60048139185632e454b8c610c4224e45f78b3b007623740d3832b1fd210420cdccd7152a317c64d912a827b05e40b683fb036e05643d78001235a147209bc18f028215845d69316822f0e747634107820e00041be81170a52013409ac61505e9045e2949055020f14a4026800b020e15c498481550c2a09c2083c5050a1214a4026937b04050006000806d0c2a06da000c00105e6056407c4001802e144412180170a22106c1fd806d02da05e40ad8147027a052408b80011f5e012c0b081d1090a0e341e181930cb2041c0de4117802e106c288806d031e045c32c8d35071e17344ad411787f6005c20d815b029201b417490411b9206dc0a881c302da04e42a48137022e0ddc02280c520b204d208bc41b07f60e1c0e8410785d209ec0df4017830e066c0bc8391070e0dc400e8017038d01b60bc806d02b2045c1c3801d058a041c07c81c70722071600b837080db0e1c1fd82a5030e06dc0b6800b058a0ab47dc80c512b20a54036874120622b220c7c02705e20b3c1868387058a01947fc8c5c804f00241678027070e128a013c0270a72063c167858701224db491785f6804f009c0cb830d031e0bc47fc8cd506024db2013c30d031e0ce417882cf0b0e07141c384a31ff2009c66941c587ce0e1c026418f870e0b1c1c8830d061e0bc41678fad031e055c07c838f0099063e7d6813905f60bc4167815b058a07140c78197152d063e2d8818f24ae1dcc15e42c7861a0c3c17882cf02b20e1c7d682c6861f05b41fd838721710c3617882cf02f2142c186816d07f606dc1c886ff0b6242cc2d5905b065604643da830914690c364d38d51019a03ea17ec13914f50bee09c8a7b00120b3c04882f102720c6c2d287f10ebe161c5498387088d0bc609c8179049e0bc454a82a102f2093c1788cd705e205e412782ff0fd64db462f42f185f60bc42c38329092634b462082fd10fd0c063f582ff9e6644ac17ec5b705350bee17882a10b0e318419c802685e30a8409c8a97027229ec2c3833b004d0b3e00482cf0c1e182c17886e10386055c0bc863501f609c429984590542121c2ff81390b0e0bec54a8cd7170e0a6c3c942fb854233cc0fc909503450bc60bc860f01f6121c167815704e240440ac82f105e6070c09c858705f60af417e8bed14d624c45e442fd83860b3c0ac901105e20bcc0ab860f04e20bec15e860b02720e1c0e281330c8218f465b42fb8a163e1a179c3fb054907160e283a3072d0b3e16782f1870e3eb430781b6826f04dc4d742e9841a09e47c642e789360afc1d28dd0859f03e4304838705e90b2e72883a91b6d0b1e07c82c58a520132001c8c9000500f601e800285833e1400142b9a126000a159c46100050ac62248002855b107400142ab8556000a0e8c1d100050a968478002853f0a7c001429b87a6000a08ec11d00050a661628002852f19b400142958742000a146c28d00050a46610800285170da4001423d847a000a024c049000509ce16580028387070c00141c7838e000a0c1c183000509c61b18002839f073c00142639ad6000a130d0fd0005097e3c5800284b30bec0014251854a000a127c2b3000508de1a78002813f027c001422b982e000a10ccd77000508561678002840b23940014203935a000a0ffc1ff000508061b5800283eb244400141e79266000a0f1c8170005078648180028397229400141c187de000a0ddcaa1000506e67938002836f150c00141af9282000a0cfc5190005066e4918002832f19bc0014187a16e000a0c0d1a5000505fe163800282fb3fcc00141798956000a0bac4ad000505b624a800282d71cf400141518e6e000a0a6c4af00050516398800282831cfc001413982fe000a096c3ed0005049639d8002821f1cd400140fb899a000a074c4cb0005039e264800281b7131c00140d7898a000a068c4c30005033624b8002815f31741fc8c54812f025c001409d852e000a04dc3e90005025e265814e80cb128c0044037806e40ba02ec83d000501564908d0f1a3d01362b783330acd011e2b580cd0a0a1b6a015c071001e3d5a001c5cf030e015402685e90302000c01582e90fda1e540234055830e419c02e842b00ca01342f4802b063a01541aa87ed11021e541118097024e0ab422a89450d161a1c2f091d71a5a15cc7a44097802a0942032c0030301017602681390ce60134938804d04460a8409385e900560c7402a83550fd61e7c09c805d219e094202ec04d04460a84093850f024a129c8f680b90371015602a8339066e0cd406b91a92236143a02ac6310006184a026c18700ba07d40c0816901ce019402684b5063640643f6879511021fac3ed8091066a0a2404685d50dc63d24696881f258e462c0c487c30b12042408280a300aa08643b28757049e04b43488f5e80ab1e548c580a3258e041408488811e92190c31b84930dc61f6c1448299091210c4348842f0a5d01360c086690de20194026872d002a023417487eb0fb6)) (q (ReplayFast.packedGroup 6 0xe4024900d0dbd012601c807b1f2d00e6001807b0072241c30181ce8073000c0a0807b01f208640b686be800701ec001803910763ee40158fc5041900e6001807b00720234024827b00e20f941ae407186da0e8c15f8e1680933e5c09a400380f6000c0e580491f2e0b9a024c83b011a03e480683e518ba335418d817b0d1e055c1718c268007011c813807b10763ee435f8dc902ea072c09c800300e22b4c0e98f470826056c0e8836703e60914104804880e3415c1838079070100e603d826d072a01c426c903d01f20c7c01c829e80f703dc1c380f50f5601ec7dd808502a204e41bf81b924d61b141018721030102161c380f701ea0df43d58fbb00f60354005857103a501ee042838701ee03d403d8fbb025a005406a87ab02d603249188132810b021407b83871f72035403d8fbb0f563b3c8538fad0572041c08b835d026e080c1a99365026504de6d783a91c4d045e7d690a71f720a4c1014107870e002c07b837d01aa15c47d68fbb025a005430d82710b6e047c549900919a903ee01d80f881ef00ec096838705ea039c09682190076185407c40f581aa04b400040d580760e1c09681bb0282035407c80d78f561b8206ac387007606ec7dd812d05cd03465578ab916a22b2a065cacd01c203946dc40bd8bda1c5201fc03f00f62e541c082b309b204f417240b3877e064a02cc059075200bc6c640599a3a0e7468a4051850a23ac1414049851e20ec66c92bc8067012401980e91bed00ce0178032809300cc15f802f1bc900ce01980491b42364428380f6809302f40198d7b00920f141e680cb011e01641c7818300a2429c7678fbb0062127c7128e6d1cae3c3c76f80d701be103c36386d7147501666bd808f1f720f341e5883b0d7e00ac05980a300b101466bd808f1f720f341e28183214e3b3c7dd8e251cda3a8472b8f0f1d0a03c40c2805105462b9a065c04901d23bda024c0bd00920e947764049817a00cc6bd804901a2060c7dd80ca809302f4019804901a300ac06540599d42395c7868eb91e1e39b402c8f451a5d01261df83cf07a211b405e8033071e35ec02480cb874a3bf2024c17501f6141c7ab8fbb20a61d9c11e804903be189c68d86151ed902f60198d7b1bbe37bc690850706fa0e04829816d001e01c40bc8e6103be0f14812861501f500ce6bd83a91bbe34841d18de5006637d4047c7ab02ea0f1420b40338746379469085391af600cc76f83c920ae37047dc8dc5078a00c441d86bf016610540c88dbc8067187c36583a31bca348429c8d7b1f723714047840902da116c05980331b7a028e0ba83c50829023e7dc8dc50d960e8c6f28ecf1b7a103c019812d08320242045c1831f7502160b6821881031494026405f82ea03ea02dc0850102017c37f805b01a2039c07480c501f23eb4209860f20b50216074818e8103017c37f8063072a183c1f3405f80b603a402f84d90a1a03e403180250729017e307805b01a203a402f80f91f723eb485a8865038e0e4c007883b072a21e41f3824907b201940928177027249ac13a8ff915a5017e032805f0076403202fcb9500b61b740748ff9004a0564046842307e1016e06880e90a52140c304804d024a16ac169857f031e30e201dc03b004a011e01f80631c1100c606d8bfc804b00ec0ab81590272109c031838700164d840459041004a00e40188e0f1cca39ec7478ea901e2061402d804705923b0c02f8e41011e1d3c3bb87b301023b041e581431d790206047805904a607bc0658ebf01c203d475e405f80760e1c01881571cf6002c8208ea9084e04e40ac8e65008e0b247618d731ae24d540738ec4808f016c9b08e8f030a03c4031808b0072383c01290390f1a1e443a787b7011e390402f83d7049a3b0429081d480630e1c15f80630076022c01c800b20824d840ac8157006214a4023818f1d223aac7088e671cfa3b240c284ff00b60024206822d06e60694051813e808f03a409680470add00c61c3839d057e0564213822b1db639a40188ec48077022405e803b01d2082c36f801d026d00ee05e812d017a00ec06d80e9010a02040ab8179020e0e3c06a8022807700ec05e8159011202141398116826f036c0408085020e0f14210843a822f0564179800b022e066a083c0db02ae05640bc83c5110900ee040808511ba008c05e80e902b20224139800b02ae04e401d8107022f04b4162809107ba03a476d41078b0e0bcc5498cb5057612440968c5d01b603a40bc895d19a60e3c06ac03d016a336c140403b80120f6c13982f300de0b0408380d51526317465a82bb19a6124409680911d5e123401d81a72525041e09682c481ab0b0405783f916ca32dc98c86cb1db502f60ac8089010a09cc0058139017a04dc06a8107022e3af206ac2f3015e2d9475e8e67022e10341628cb50386035209bc1590112021413982f3001202f400581390946070c05782bf07462d9409b80d50337309c65a8cd30c422faa06ac3f901a904de179810704f602d470b835d07f20bba06accb717ca2f8a05ec009017a0a840bc824f031e0564044808504e60bcc005813900de02440a08561262e186c13d8279026e1b7c31a85b705f219ec06a81a1033630ac65c8cd70c422fba0d0ca6b15162d4453a419b89521c5c44788950f2a1e9c8c78c3f01c211445c240d5816a0db40fc825518ee) (q (ReplayFast.packedGroup 6 0x24440f8b151aa21b2400180531aa2002462f84930652317462a90c9110e3c940b380a10122207c58a888b17920cac0218c610dd62af48e481b31f323e1c14183511ea6027421982671f39014e17e8c5f09260ca40218c61033e3024150808d219e1e8444086f90c6a043c4c340438012317c19484930dc6000c048893b027229ec40f92a5162a2e140308043046e02349538c0904ea0d240298bc901261e4c43f934102ca1be4081863500c6065404a4093868e12a43cf8f330e52463c98887132256024c2bd876503b10256089864b04360ca4249879310fe059c37d80a10b0e092c66d858305ee4444241837b0045018e0b6834709520ca424986e30846107c31a83f324b23d24082810910fe1e7c79988050e52463c89580950af2046a021c061001204e453d800301224a945c28c5f103e2c54194849318aa222c5e4806301d2014c60492a7011a0e1c02187ad0145014e029825a808700ec17f804302b5028e195834709520ca4249811f02ae0554804931101f212fc93985b70f421bec29491bb0b0e089a031c00918be04e462a888b179201840018091103e2c5453d83470952018c004800301224a945c2838700ba023423792a704b63022031c329092600440ab84bf20ae2662030cc5f027229ec62e80a7011a0e1c11b80ae8083161c5c28b15001208440d18325046a1f34792804105f9001e030800712c203946dd4061800e3802028cfbb01ad00d61e6812d10760d241e58050806703a4008403181360002012c1af0021007e01d801f00220ebc1da8159004a3bd473780350319009673485f51d89007e73f808d085a0044361801f004a1b2c0718ee91dce14cc57f9044804b0ed476d401f811a111400883b305160ebc0ac8089054a2b2a008c0311db600c4019801f00220f2c01280d5201a0b8c36f920700c20e7477d4033803e004473f803100c6000c012815905160a94046900d10f21b7c1f183e5085a112c6724031803e00440128f96803f004401d8fc48023004400dc2f50036007c78183a51be5007e1d483a31bd9006e01581b71f7500460088e7f003e022c0a7801d006200cc0478fb91076028c00d81410752371c6fc81911b7d050678a8ea5032239ba045cd230752368a019c0310d7d007e008814f1cfe022c216808d02f240548528fad214e00cc3d5808b085a053c3628ecf003d022e6fd83a91e2d007e04583a91bf2371c6df801f0331022e78a8ea51c5239bc11681988023050400783c500e60f34250808b00f2393c004801101be4d8c70c408b803a348c0458de082833d5c2508ec4827f05b49a7413d8a52127a09bcfc90a22121420b8382826b18d40c340559f3a07ac6e480551eaa1e5a071c00316ed032e56680cb1bfe038c6d8413382021daa02ac0551aaa07340f68d68824705b40ef411782ea098a083cabd0632294a07bc003012103d601d8f96816f000c05b80f881c301ac09c815280e3051403840d5813620ea064c4151d9d02165b7835a8103192456b4061811a000c10783dd00c101ee0ba837f038a0e02038c10b0102481a030cc270d1e3352024c1750909001e4b080e101c636ca001c085000e050400181bb00e201242af83eb00f607fc36f88710c6a14cc0308e2d0d724294288815b0b9a18340f4861b1b92161c5548cf2810b01c4003800307d606e4458827c80c3000c00383eb0abe0eec0ab815900de050436f853303fe0174236807100920a2c09c800900f63f6c446876b010a198c28992d70bae0f5c13e889d014201845578321255a032452880c3155903264d284f706a90216003814100060fac2af86df0a6621c402e80710b9a183483d80d304f901c600380030abe02241f580f904f2050498b851110e204e40dd85cd05620e12024c0490012001c111808518be01c4055831b1672032492982771739032603883390006001c2af822302821e7c3f5899520322fb46149277089e21c410e4085800e088c62f80710672000c003822302820124004805d090e4d6c3c987950f3e1fb492991ef132a02e40c081ff0bae2b845b540718272001c1118a94800f04e400183eb00e2065c0038a95000e000c1f58071032e334c042800700e2053400183eb02a207040cb81b90092002421c8445174d02160248007000601c40a6815103820fac0cb8c81088a31aa003c071000e3174001814d02a20704024844518a9001e0248007063a013c18e8049000e129c0018071029a05440e081b9001232d45cd91dd11b22cdc3d0879f0f2a1fac963871d02062fac1959019184e0b341554007800601c40a68151038206e409c8a8b05fa2a4c8c688890ec6001c52f4071827201c453d808500e2000c02480c9052e317a064cc61014f124c19486e3094e1a041a3858121763914868888f112a1e541dc87a705d605c2042cc5d00e3000c14b831b0092002404280a702f60ce42f48070814f0c6c66a8049010a335c027c33925d6013a042c139009200242f48a970636129419d916911a22a94042849326f21154114895d0f0a1fac345868709f23ccc3bc8714810b2a9444f8a5c80e30c6c1ad87eb1e661e7c253896923ca048c217807119a6391466b407186360d6c3f688810f2a1d8c3f586e309261e148eb918b1a5a062423384f9014e25442ba88550b29012603d808c807305b408c9368800704b403d80030282) (ReplayFast.packedGroup 6 0x22055c0ab0011030e061800881b705d41ec40d781da002204bc0030bcd022e00185aa80e7000c2d8405181be0022017c0030e81003e074809b0022055c0aa802f001e014404b806b00e5003e074809b0022007406d800f011604f404b408b81d2026c0078011003a415c04786da801f11fc0e8808b001e01ca017c0e9013600440ab815501b600bc0288d85024500be04d8011003a3ea4691802f1b2d03560048cd5254a2e6a019c79f2622047c1c38032816f2a549888cd6815f4d6c8c5845f02e22a52053c11f002101660018667207a0bcc1c78159058a01640ee40a38112024204fc293034e01f204ec1750616052a029c16d00a5023e1d5808e812b0574017403987fa00e2015c3ad00550246001828480ff05b47d0407d80060a0a03bc465046501d6001834080e3068c004406d9a72004400e815701b636cc1d4813d1c5101a6008811f0012018c57f8b3b02722a5c5b7810d0351018e001828080c3026c00480b519b647948f790cf023e02e4020820520621794182907b025e0e2c02991d7196d014e1b88131054901060048c2b00a60d92019c03305fd00d608f867b085a07ec04640158012000c04880430dd200540cb813918c229ec01a8c5d254a2e140208c5500c63024036807117920cb4034806080e3111438e897f011901b60318c09008231540048043002a065c6308003012204e453d92a5170a11cc0eb8bc91a1a380a031c041002a010c09c8a7b032e318401a92a7011a0e1c0574061865a1ba4056828f03b64c3485280b6808300240218015027229ec0cb8c610006024401a8c5d254a2e141a3828d00da1e4c04690e7254e225460487a723ca047c0208b15016a0d9466d805382060a141cd815a8083010c0048015032e31840018091006a317409c8a7b00da02349538c09254a2e141a48681051a21d4197827504362af486b863507ca07842c3803d80fe214425c40358086005400bc175049d005600b8c09002a023409c8a7b094e002401e8abd07b6026c03b887b006a2e1200bc01718c200540468139254e29ea00bc015011a04e453d84a7007a2af41ed8009002e0d445c2809b00ee21ea00bc04300060854142401580860054630814504b20a847e08c5518ba30244ab8bc9065a0e64160865703ce1a5c0204015813600f455e80430006002c6048015024a09fc12f8bc9007631540798289169d005600a8a7b0952002c60480030122106462e90c50c6a005c057403d8086014c00a8a7b005a31842548060805b05d406686e9000605141008205005a0a047d4803c80c3000c04d8053002a29ec0058c09067e05d41ed800900860334374809112761b94030827f04be2f2462a847106420a2438e87930f321e7c3f187830f9605cc0b880bf0176047c090838f013e2c5405a81a3033a084c07680750ea61d6c3ea880507e60fdc21f84d7078a0f2c2de8d330875018604d8053002a29ec0058c09067e317434191bd112a1e9c0b8811f0065014e046813914f6129c046800301360f6c02180cd00a631840308c5d024a09fc5e480631812476c62a821704c244f499e83fd04921b02031c043024a033403189bf19f6027c2d08553089d018e004804304fe2f241908125068e0f6c066800303461e9405c80c3170a0d240eb82570f421e5438e816318aa040c3b0807d227901861a3800900860334001809121ce4a949538895170a30243d380e904ad014e0048043000608145c280c306861e940d1817f0c6630240388043027229ec0298c5523b6111422b4053808604e453d90cf0f461f7c0a284751792351c9968c5c8087018c04d800918be124c194809d00c2010c21186351e92221c7928167014205b420f847b11ce028c03180030122207c58a80f901121dac04380e51139010e06a808d013a018420480030122002462f881f162a014c62e8329092604e453d84a700863024406833f014e2f2411080d71579010e06a808d00c205b4071813914f6129c031837706ea010c630814d18be0024089809501ca0c14221829d07fa179417691c71709039600180d90505038e04d806281ab018c03080530061028e04e806300c2014c0518001076e0bca051c0a3181202740308409000602440048c5f103e2c540298c5d0652124c04680d5027229ec406833f094e2f2411080d7834e4bca06ac0a318122af417e80a780a63174342806102da000c048800918be207c58a804318c2203409590cf0efa2f243d087a3050e0cac17687df08fe0b444608b84814702740308053008631840a6800302720d344b28a7b25320234253809505aa45fc2b4409d80c2014c62e8c5f0206046492c863d1791025609c8a7b00c6000c048800918be207c58a805318ba24fc044827517922e147b08343097d018e03080030122014c62e804318c20b14031409387ca0232031c3dd02da0f94046800107f603a41e28da30901018602980af0012317c249832900a6317462a90c9110e3c940b380a111162f2488581030006024440f8b15008631840a68061036a018c604834d127e3f5a031c13914f6317c0298c5d18aa432443f879f00c5018609c8a7b000602440048c5f103e2c5462a888b17920cac0298c5d219221fc3cf910b0206018487f8c0900c7433c0e440618012317c249832900a6317462a90c9110e3c940b380a111162f2488581030006)))) (q (q (ReplayFast.packedGroup 6 0xad42c3863500b21b34153803513f900860038919051a1c7c11c808d12d630aa00fc6e906360ce41ac87eb0fda1e5400f802119721c745f78387011a00144b58b9f04b630aa010c007070e45a4046401f800e0f941fc808d006632e200dc6c3000d004e1e2818302c2466481682f2801f047c0aa91e505e60232003c139000e003c613801500264db43f587ed0f3e433c046803319aa005c66981e303fa32d200bc02d032d003e0038a93002a003c161800701ee005c669831d22ee1fac094808d25b600cc66a4017801e001c07b8015065a07d466a80d5015a0304246400f8586001c00a80f7001e004c5f5831722ee1fac3f6879f1e661e5438e8cb5002e334c0bf8cd5262200d48de40178252078c0464013800e2a4a007c0071526001c00a8339091a2fac8d987ed0f2a0d74010822f19a62e6c10280c119a9001e00a800f000e004c00d801702aa1b4c36a856501ce0eb42118023029204ec013847b08fe027403e801f10c1009e2ac85510552159408a8973077e0124184830305be007c03e4023802a003c00380130036005c03586d30daa15642a882a901ce0e1c0f9815302be03f42028049077e25ca00bc10f0da61b541da815b0206159407380170636021401187ed0f2a0abc1c583ad02b6159400b8027208200ac66d807c8057040c1b8811111ea134c9638cb6804f0e2c1c3815b0aca0b8c1208d0b132e0b844ce8cdb12e60c241b883bf0139006e00980f5001e001c00d80128047041c56a401b8daa0b9c7dd9053030e00aa009c00701ce003c07b8013003a046c02d8023018a03e400d86dd20ae056c03c807b0192019c1368026803703e4062811b0a22006c096903d20b2009e1e783c70596014454c4023823600ec0ab803f011a403475e839d047d006e23d8f47025610dc0ad4013800e003c00a801b01ce055c0aa8013070e01ac1dd810f002e008c40d80b5064e3fb4058809902a6009c024804708261b7416c82d70475009e37782b70712036c15480970a2209d400f8d5d00aa2aba011c0e702ae05540098387011a0eec08f810f0046038407e8027070a351429a402381ce055c0aa8013070e023403583bb021e005c09d802302c200dc23d847d008e04341ba86dd0cf60b6416b8479044a0c4c8938315017225a40bd8a96806f01ac09d8023011a0eec08f8027214a351436e82db19b6359403e4027802e00dc1484013870e01ac1dd811f021e005c00981f306ee01140258379008e0e2404680270081011e1de84070c5201d2020c2a9008202cc024402786120c0c0718769004e03748c9827505be19ec040831b02f62952020c017022a00de31a831b010a2dbc3f6898d11023d2454a402781222994031401b800e003c00b801500360eec0ad810f070e02340818e2d06361b7433d817b152e0c6466b401f84ca099c06d401b8112011c00a803b000e028c073800f006e009c044807d04360234219808702b2043c00b838900820a9400f801b079e09ac024830b05520adc16e83a709ce01d418d863506b606843f5879f263a433c61540418712009c044807d043602342198087021e005c23e8041025e0ffc05c80d301b209a403080a501fe497403a83130c6a0c544b481a0808311f423d808900fa0234219810f0bba09ac020806100ea0b8c31a80df074e101c92e831b03420d6c4b487eb0fda050c7998795231649b42c940418ca245d2013ce3520fe04bc0134037801e022403e8007014608a4219808702b2043c0738017008210243799175054a198496a8e9f08f600dc83f8108806f3a4475e8647006d010600a803b0866021c0518083011201bc073804108fa01f410d838900e604bc05c80d904ca09a407580ff119a1e0c18987f1062a07c2039c47d08f601f4420826b00c201d4171863501be101c2f1925d0a26191c06840618c5a448c46686c08083022403e80e70866021c0ac801f004e006c1e78d750091009e0448159208238d444680db07821daa00fc0d920b20c2c080401b82b2036c47483c10265001e00780070022006c013801f0775009e00a80f7001e001c00d801100be045c00b8251004e3bc40e4801f09de37b436880951e11009e2438b6f06360e1c1ad808d0fda1e54013896902864d6a013cb6f06360d6c3f68a97152a2a2c252817b0d0e1a2c4ae858907ea01dc247401b8022017c00d855900f205f200dc11700f235143704007801e005407b815702aa006c0308007004e0eb421e86de804f045c852811f002e023401386e110e2031c2888d450cee178c022920500c5009e02f801b002e09440208ed0800f017c08b90a5003611bc00b80270a1a01fc039906303e6001c123926b03b60eb42fe4061801e00540ab801b02aa047c02f801701ee0eec1288387011a01046f68e6b1de200a40c64041890e2dbc18d835b0fd61e7c79991e5016e2a5c4ae84a50179000e00180608013000c0204007800e0022064c175019104b60ba81f6825705d409b412580060b12026c0030099019600180648247111c004411d82ea0472090c3650011046e1f080088217000c0854005800a0022060c003018101de03b80088197032c004411999520022089cf29001103ae0758008821b05d420b410982ea229a082cd49001103ce929800881db207c00440e5800646fa071cd090011037e0ba8fc8817702ec00440bf817e) (ReplayFast.packedGroup 5 0x1c00480050136003c3418681011a002c53a4005800a02341c38000801f000c54b4005800e000c0028009800629ec001800900062a5c69480070fd63ccc077808d0e26117c3f7875d0fda1e5407b831b02ca0e1c003800302060f7496886cd026a2a2a004c33b152d00163408a968003001c002800101250016003800302720fe45454003801e000c00d806502d200140048339063624643cf8011028a0d6c3f687f1091a1e543c180ab02c602bc12e80d680231c3c034400980e2019405a8011028a010a002c065016a0014004807100210026002800900d100460368e22800b001400a80098036001c1a386e500ca0c6c48c936d0f3e3ccc0c487ed0fe203dc246918f262244ac8de87950f061d7c0558121017602fc07885b90b7a19f406b81230052163a002c00700ca02d40fc80f707ba03a40088e1a80070e1c00d800f000602d404d8197011a129c0518013002a0c6c4b5800526da2e7c06787ed091a336c08f87950011004e003801b011a1a0496480b90196024403186bb0a6609bc38c40038006026c00080430672006c07b848d01da004a001c01b1586049c2538019081206bc01780430e1e0ce408c89190f3e03dc246936d01da1fb45ce8795000500660938ac30086001c19c804f00ae004e65b84910225004600d8124801f00540078011019a051402e8011001e051448d8013002e0232009c339014e4792008c007002600441f281268023004c00786eb00222bfc10d90311ab217941a880f7003202e40d540198036001c085806507ba008c07480e71b364d52008c0070036004c48d800f0dd6006400e8021023e007c06180f707ba0044011838f0099008e03280e51ca1007e19c801e80430ce40b780c3003f2e7400392eb1725007600086eb079604fc7db80a88003006c000401982d249ac00c801d023a0e440af401d803649ac1bf8125079a03ea009c1e5000e003c48d809b06360ce48f780b9060a004c81885e501b604bc1c583c1009e11140298cb68027001c48d80f30636013c5ce400f8036001c00f802f12321e7c799800f2622391408f8127070e0042007c007001e007c65c8013070e11140934013800e0fe465c400f8036007c48c879f005e0ce40b4816d035e009400e811f02de479405c812700be002c01d8147001e055414c8013020a023a00fc007003e0cbc18d833912320d643cf828d01ee1fbc3ae802117de008c6158027011a00148f28b9f023e086c1a4802504ea2b5c29f818b0c6a07842c3803d00b5009e00d80310015008e00d800706360ce41ac87ef0eba1fc43af87ed0fae03dc48c832f12d60a2404683fb00020e4404d83dd0246)) (q (ReplayFast.packedGroup 2 0x24bc53580ed00ae124c18d89bb14be0d6c4ae878525d608c43f685870c6a2a2c0818795043e00e4211918b06ea02843c78193013e14cc814400f800e023404d83e4801b001c066814500ba0f92005c003152900260028017001a001c001831b00120cd480c87ed152a4bac0f18a8a8013000c53a40058006) (q (ReplayFast.packedGroup 1 0x124c076892f00ae29ac00085e520620d4412d920d260a06b492e8b65011622dc06c81b12526307a000c0070006002407b800f00020014046800d0016) (ReplayFast.packedGroup 0 0x272000c53d80030036001c00286eb0012023407b800d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32021 : (runProg 6 (evenMask 217) (s32021,get4 s32021 0) p32021).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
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
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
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
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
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
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h28 h38 h44 h64 h72 h76 h80 h88 h92 h96 h99 h102 h103 h108
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s32021 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3639,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1019,(R (R (R Z4840 u38 38) u72 72) u102 102),Z1019,Z1019⟩,⟨(R u109 Z2121 109),Z5645,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2871,(R Z6900 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R u76 Z175 76),Z3874,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u96 96),(R (R Z5268 u38 38) u102 102),(R (R u88 (R Z1251 u72 72) 88) u96 96),(R (R u88 (R Z1251 u72 72) 88) u96 96)⟩,⟨(R u109 Z2325 109),(R Z5750 u96 96),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3005,Z7371,Z3005,Z3005⟩⟩,⟨⟨Z455,Z4381,Z455,Z455⟩,⟨(R u93 Z1490 93),(R (R Z5434 u38 38) u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2548,Z5867,Z2548,Z2548⟩,⟨Z3196,Z7806,Z3196,Z3196⟩⟩,⟨⟨(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),(R (R Z4619 u38 38) u102 102),(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96)⟩,⟨(R (R Z1761 u97 97) u102 102),Z5531,(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨(R u113 Z2719 113),(R (R Z6524 u28 28) u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3737,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1082 93),(R Z4865 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z2185 u108 108),(R (R Z5674 u38 38) u102 102),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u49 Z2901 49),Z7014,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z247,(R Z3989 u72 72),Z247,Z247⟩,⟨Z1317,Z5305,Z1317,Z1317⟩,⟨(R u45 Z2385 45),Z5781,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3032,Z7552,Z3032,Z3032⟩⟩,⟨⟨Z524,Z4462,Z524,Z524⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5464 u38 38) u102 102),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2588 49),Z6012,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3255⟩,⟨⟨Z906,Z4706,Z906,Z906⟩,⟨Z1834,Z5567,Z1834,Z1834⟩,⟨Z2769,Z6656,Z2769,Z2769⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3783,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1133 88),(R Z4891 u72 72),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u44 Z2243 44),Z5700,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2962,(R (R Z7118 u28 28) u92 92),Z2962,Z2962⟩⟩,⟨⟨Z306,Z4202,Z306,Z306⟩,⟨(R Z1359 u92 92),(R (R Z5373 u38 38) u102 102),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5805 u38 38) u102 102),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3051,(R (R Z7693 u28 28) u92 92),Z3051,Z3051⟩⟩,⟨⟨(R u76 Z544 76),(R Z4526 u96 96),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1566 29),Z5490,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2647,Z6138,Z2647,Z2647⟩,(R Z3312 u96 96)⟩,⟨⟨Z936,(R Z4796 u72 72),Z936,Z936⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5587 u96 96),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2796,Z6774,Z2796,Z2796⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3826,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1178 88),Z5229,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u45 Z2300 45),(R (R (R Z5724 u38 38) u96 96) u102 102),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2986,Z7211,Z2986,Z2986⟩⟩,⟨⟨Z357,Z4286,Z357,Z357⟩,⟨(R Z1409 u92 92),Z5403,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u113 Z2511 113),Z5845,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R (R Z3104 u92 92) u108 108),(R (R (R Z7726 u28 28) u64 64) u92 92),(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4595 u38 38) u102 102),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5509,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2672,Z6392,Z2672,Z2672⟩,Z3337⟩,⟨⟨Z983,(R Z4822 u72 72),Z983,Z983⟩,⟨Z2049,Z5616,Z2049,Z2049⟩,⟨Z2831,(R Z6847 u64 64),Z2831,Z2831⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3668,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 Z1028 88),(R Z4847 u72 72),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z2136,(R (R (R Z5654 u38 38) u96 96) u102 102),Z2136,Z2136⟩,⟨Z2877,Z6953,Z2877,Z2877⟩⟩,⟨⟨(R u76 Z187 76),Z3879,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u29 Z1255 29),Z5276,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2330 45),(R (R Z5757 u38 38) u102 102),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3012,Z7495,Z3012,Z3012⟩⟩,⟨⟨(R u14 Z476 14),Z4402,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u93 Z1494 93),Z5442,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2552 113),Z5954,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3207,(R Z7816 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4666,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u103 (R u99 Z1797 99) 103),(R Z5537 u96 96),(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨Z2736,(R (R (R Z6532 u28 28) u64 64) u92 92),Z2736,Z2736⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3758,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1095,(R (R (R Z4870 u38 38) u72 72) u102 102),Z1095,Z1095⟩,⟨(R u44 Z2192 44),(R (R Z5678 u38 38) u102 102),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u113 Z2927 113),(R Z7026 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z259,(R Z4009 u72 72),Z259,Z259⟩,⟨(R Z1330 u28 28),(R (R Z5318 u38 38) u102 102),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u45 Z2398 45),Z5786,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3037,(R (R Z7578 u28 28) u92 92),Z3037,Z3037⟩⟩,⟨⟨Z530,(R (R Z4479 u38 38) u102 102),Z530,Z530⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5470,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 (R u99 Z2604 99) 113),(R (R Z6058 u28 28) u92 92),(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,Z3261⟩,⟨⟨Z921,Z4722,Z921,Z921⟩,⟨(R u44 Z1838 44),Z5571,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2778,Z6704,Z2778,Z2778⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3799,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1140,(R Z4899 u72 72),Z1140,Z1140⟩,⟨(R u44 Z2248 44),(R (R (R Z5708 u38 38) u96 96) u102 102),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z2969,(R (R Z7126 u28 28) u92 92),Z2969,Z2969⟩⟩,⟨⟨(R Z322 u39 39),(R (R Z4219 u38 38) u102 102),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1380,Z5378,Z1380,Z1380⟩,⟨(R u80 Z2477 80),(R (R Z5809 u38 38) u102 102),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R u44 Z3060 44),(R (R Z7707 u28 28) u92 92),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u76 Z548 76),(R Z4535 u96 96),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1590 93),Z5495,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2653,(R Z6166 u64 64),Z2653,Z2653⟩,(R Z3316 u96 96)⟩,⟨⟨Z945,(R (R (R Z4804 u38 38) u72 72) u102 102),Z945,Z945⟩,⟨(R u103 (R u99 Z2008 99) 103),(R (R (R Z5599 u38 38) u96 96) u102 102),(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,⟨(R Z2812 u39 39),(R (R Z6807 u28 28) u92 92),(R Z2812 u39 39),(R Z2812 u39 39)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3845,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1182 88),(R Z5236 u96 96),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u109 Z2313 109),(R Z5735 u96 96),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2990,(R (R (R Z7247 u28 28) u64 64) u92 92),Z2990,Z2990⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4322,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1468 29),Z5411,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2517 113),Z5849,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7732 u28 28) u64 64) u92 92),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z724,(R (R Z4601 u38 38) u102 102),Z724,Z724⟩,⟨Z1732,Z5517,Z1732,Z1732⟩,⟨Z2676,Z6428,Z2676,Z2676⟩,Z3351⟩,⟨⟨Z988,(R Z4826 u72 72),Z988,Z988⟩,⟨(R u103 Z2061 103),(R (R Z5621 u38 38) u102 102),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2840,Z6860,Z2840,Z2840⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u29 Z1044 29),(R (R Z4852 u72 72) u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2156,(R Z5660 u96 96),Z2156,Z2156⟩,⟨(R u88 Z2882 88),(R (R Z6984 u28 28) u92 92),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u1 Z200 1),Z3883,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1286 93),(R (R Z5281 u38 38) u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5769,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3019,(R (R Z7514 u28 28) u92 92),Z3019,Z3019⟩⟩,⟨⟨(R u76 Z488 76),Z4422,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1498 93),Z5447,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2556 113),(R (R Z5986 u28 28) u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R Z3233 u64 64),(R Z7836 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4687,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u103 (R u99 Z1809 99) 103),Z5546,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨Z2749,Z6552,Z2749,Z2749⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1117 u24 24),(R (R (R Z4874 u38 38) u72 72) u102 102),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2208,Z5690,Z2208,Z2208⟩,⟨(R u113 Z2939 113),(R (R Z7057 u28 28) u92 92),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z4015 u38 38) u72 72) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1350,Z5345,Z1350,Z1350⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z5797 u38 38) u102 102),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3043,(R (R Z7585 u28 28) u92 92),Z3043,Z3043⟩⟩,⟨⟨(R Z534 u12 12),Z4498,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5475 u38 38) u102 102),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u113 Z2614 113),Z6084,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3293⟩,⟨⟨Z926,(R Z4771 u72 72),Z926,Z926⟩,⟨(R u99 Z1850 99),Z5578,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R Z2784 u102 102),Z6729,(R Z2784 u102 102),(R Z2784 u102 102)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3813,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1161,(R Z5197 u96 96),Z1161,Z1161⟩,⟨(R u44 Z2256 44),(R Z5714 u96 96),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z2975,Z7146,Z2975,Z2975⟩⟩,⟨⟨(R u103 Z341 103),Z4241,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1384 u28 28),(R (R Z5386 u38 38) u102 102),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u49 Z2491 49),(R (R Z5813 u38 38) u102 102),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3080,(R (R (R Z7711 u28 28) u64 64) u92 92),Z3080,Z3080⟩⟩,⟨⟨Z557,(R Z4550 u96 96),Z557,Z557⟩,⟨(R u93 Z1594 93),Z5500,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2662,(R (R Z6250 u28 28) u92 92),Z2662,Z2662⟩,Z3320⟩,⟨⟨Z959,(R Z4812 u72 72),Z959,Z959⟩,⟨(R u103 (R u99 Z2016 99) 103),(R Z5605 u96 96),(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨(R u103 Z2819 103),(R (R Z6829 u28 28) u92 92),(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3540⟩⟩,⟨⟨⟨Z147,Z3854,Z147,Z147⟩,⟨Z1193,Z5244,Z1193,Z1193⟩,⟨(R u109 Z2317 109),(R Z5739 u96 96),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2994,(R (R Z7309 u28 28) u92 92),Z2994,Z2994⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4335 u38 38) u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1477 29),Z5424,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2523 49),Z5855,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3158,(R Z7747 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4606 u38 38) u102 102),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1736,Z5522,Z1736,Z1736⟩,⟨Z2680,(R (R Z6494 u28 28) u92 92),Z2680,Z2680⟩,Z3372⟩,⟨⟨Z999,(R Z4831 u72 72),Z999,Z999⟩,⟨(R (R Z2082 u72 72) u102 102),Z5633,(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨Z2852,Z6871,Z2852,Z2852⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3729,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1065,(R (R Z4858 u72 72) u96 96),Z1065,Z1065⟩,⟨Z2180,Z5667,Z2180,Z2180⟩,⟨(R u88 Z2886 88),(R Z7000 u64 64),(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R u65 Z227 65),(R Z3895 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1299 93),Z5295,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2361 109),Z5775,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3028,(R (R Z7520 u28 28) u92 92),Z3028,Z3028⟩⟩,⟨⟨(R u76 Z501 76),Z4442,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1502 29),(R Z5459 u96 96),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2576 49),Z5998,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3242,(R Z7845 u64 64),Z3242,Z3242⟩⟩,⟨⟨Z897,Z4699,Z897,Z897⟩,⟨(R u44 Z1829 44),(R (R Z5555 u38 38) u102 102),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2759 u38 38),(R Z6567 u64 64),(R Z2759 u38 38),(R Z2759 u38 38)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3769,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1122 88),(R Z4885 u72 72),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2231,Z5694,Z2231,Z2231⟩,⟨Z2957,Z7093,Z2957,Z2957⟩⟩,⟨⟨Z300,(R Z4034 u72 72),Z300,Z300⟩,⟨(R Z1355 u92 92),(R (R Z5354 u38 38) u102 102),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z5801 u38 38) u102 102),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3047,Z7618,Z3047,Z3047⟩⟩,⟨⟨(R u76 Z539 76),(R Z4514 u96 96),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1556 29),(R (R Z5479 u38 38) u102 102),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2628,(R Z6098 u64 64),Z2628,Z2628⟩,Z3301⟩,⟨⟨Z931,(R Z4787 u72 72),Z931,Z931⟩,⟨Z1863,Z5582,Z1863,Z1863⟩,⟨Z2789,Z6746,Z2789,Z2789⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3818,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1171 u24 24),(R (R Z5213 u38 38) u102 102),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u44 (R Z2265 u12 12) 44),(R (R (R Z5720 u38 38) u96 96) u102 102),(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨Z2982,(R Z7162 u64 64),Z2982,Z2982⟩⟩,⟨⟨(R u103 Z345 103),Z4258,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1405,Z5397,Z1405,Z1405⟩,⟨(R u113 Z2506 113),Z5841,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3100 u92 92),(R (R Z7721 u28 28) u92 92),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4567,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5504,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2668,(R (R Z6359 u28 28) u92 92),Z2668,Z2668⟩,Z3326⟩,⟨⟨Z969,(R Z4816 u72 72),Z969,Z969⟩,⟨(R u103 Z2027 103),Z5612,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u103 Z2827 103),(R (R (R Z6838 u28 28) u64 64) u92 92),(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3566⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3861,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u88 Z1234 88),Z5257,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u109 Z2321 109),(R Z5744 u96 96),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2998,Z7324,Z2998,Z2998⟩⟩,⟨⟨(R u65 Z441 65),Z4362,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1486 93),Z5428,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2527 49),Z5861,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3181 u64 64),(R Z7767 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4614 u38 38) u102 102),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1754,Z5527,Z1754,Z1754⟩,⟨(R u49 Z2693 49),(R (R Z6512 u28 28) u92 92),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3385⟩,⟨⟨(R (R Z1014 u24 24) u28 28),(R Z4836 u72 72),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨(R u45 Z2096 45),Z5637,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2867,(R Z6882 u64 64),Z2867,Z2867⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3641,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 Z1021 88),(R Z4842 u72 72),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u109 Z2122 109),Z5646,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u88 Z2873 88),Z6903,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u76 Z176 76),Z3875,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R (R u88 (R Z1252 u72 72) 88) u96 96),Z5273,(R (R u88 (R Z1252 u72 72) 88) u96 96),(R (R u88 (R Z1252 u72 72) 88) u96 96)⟩,⟨(R u109 Z2326 109),(R (R Z5754 u38 38) u102 102),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3006,(R Z7376 u64 64),Z3006,Z3006⟩⟩,⟨⟨Z459,(R (R Z4386 u38 38) u102 102),Z459,Z459⟩,⟨(R u93 Z1491 93),Z5436,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2549 113),Z5868,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3201,(R Z7807 u64 64),Z3201,Z3201⟩⟩,⟨⟨Z830,Z4651,Z830,Z830⟩,⟨(R Z1762 u97 97),(R Z5532 u96 96),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2720 113),(R (R Z6528 u28 28) u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3395⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3739,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u93 Z1083 93),(R Z4866 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z2186 u108 108),(R (R Z5675 u38 38) u102 102),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u49 Z2908 49),(R Z7015 u64 64),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u14 Z249 14),(R Z3997 u72 72),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1327,Z5306,Z1327,Z1327⟩,⟨(R u45 Z2386 45),Z5782,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3033,Z7555,Z3033,Z3033⟩⟩,⟨⟨Z525,Z4466,Z525,Z525⟩,⟨(R u29 Z1507 29),Z5466,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2590 49),(R Z6026 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3258⟩,⟨⟨Z907,Z4710,Z907,Z907⟩,⟨(R u44 Z1835 44),Z5568,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2771,(R Z6670 u64 64),Z2771,Z2771⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3793,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1134 88),(R Z4895 u72 72),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u44 Z2244 44),Z5701,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z2964,(R (R Z7120 u28 28) u92 92),Z2964,Z2964⟩⟩,⟨⟨Z308,Z4206,Z308,Z308⟩,⟨Z1360,Z5375,Z1360,Z1360⟩,⟨(R u80 Z2471 80),(R (R Z5806 u38 38) u102 102),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3052,(R (R Z7695 u28 28) u92 92),Z3052,Z3052⟩⟩,⟨⟨(R u76 Z545 76),(R Z4530 u96 96),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1567 29),Z5491,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2649,Z6146,Z2649,Z2649⟩,(R Z3313 u96 96)⟩,⟨⟨Z941,(R Z4797 u72 72),Z941,Z941⟩,⟨(R u109 Z1917 109),Z5593,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2802,(R (R Z6795 u28 28) u92 92),Z2802,Z2802⟩,Z3524⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3829,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u88 Z1179 88),Z5230,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u45 Z2304 45),(R Z5732 u96 96),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2987,(R (R Z7216 u28 28) u92 92),Z2987,Z2987⟩⟩,⟨⟨Z360,Z4295,Z360,Z360⟩,⟨(R Z1410 u92 92),Z5408,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u113 Z2512 113),Z5846,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R (R Z7729 u28 28) u64 64) u92 92),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R Z4597 u38 38) u102 102),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5512 u38 38) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2673,(R (R Z6406 u28 28) u92 92),Z2673,Z2673⟩,Z3339⟩,⟨⟨Z984,(R Z4823 u72 72),Z984,Z984⟩,⟨Z2050,(R (R Z5618 u38 38) u102 102),Z2050,Z2050⟩,⟨(R u103 Z2832 103),Z6857,(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3670,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u88 Z1034 88),(R Z4848 u72 72),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u44 Z2150 44),(R Z5656 u96 96),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u88 Z2879 88),Z6961,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R Z190 u72 72),Z3880,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u29 Z1266 29),(R (R Z5278 u38 38) u102 102),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u45 Z2332 45),(R (R Z5758 u38 38) u102 102),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3016,Z7496,Z3016,Z3016⟩⟩,⟨⟨(R u14 Z477 14),Z4406,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u93 Z1495 93),(R Z5443 u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2553 113),Z5958,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3208,(R Z7817 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4667,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u103 (R u99 Z1798 99) 103),(R Z5540 u96 96),(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨Z2743,Z6540,Z2743,Z2743⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3759,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1105,(R (R (R Z4871 u38 38) u72 72) u102 102),Z1105,Z1105⟩,⟨(R u44 Z2193 44),(R (R Z5679 u38 38) u102 102),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u113 Z2928 113),(R Z7035 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u14 Z261 14),(R Z4010 u72 72),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1341,Z5322,Z1341,Z1341⟩,⟨(R u109 Z2409 109),Z5787,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3038,(R (R Z7580 u28 28) u92 92),Z3038,Z3038⟩⟩,⟨⟨Z531,Z4486,Z531,Z531⟩,⟨(R u93 Z1531 93),Z5471,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2605 113),(R (R Z6060 u28 28) u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3263⟩,⟨⟨Z922,Z4726,Z922,Z922⟩,⟨(R u99 Z1845 99),Z5573,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R Z2781 u102 102),(R (R Z6720 u28 28) u92 92),(R Z2781 u102 102),(R Z2781 u102 102)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3800,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1146,(R Z4900 u72 72),Z1146,Z1146⟩,⟨(R u44 Z2250 44),(R Z5710 u96 96),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z2970,(R (R (R Z7127 u28 28) u64 64) u92 92),Z2970,Z2970⟩⟩,⟨⟨(R Z323 u39 39),Z4226,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1381 u28 28),(R (R Z5383 u38 38) u102 102),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u80 Z2481 80),(R (R Z5810 u38 38) u102 102),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R u44 Z3066 44),(R (R Z7708 u28 28) u92 92),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z550,(R Z4538 u96 96),Z550,Z550⟩,⟨(R u93 Z1591 93),Z5496,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2654,(R (R Z6190 u28 28) u92 92),Z2654,Z2654⟩,Z3317⟩,⟨⟨Z953,(R Z4806 u72 72),Z953,Z953⟩,⟨(R u103 (R u99 Z2009 99) 103),(R Z5601 u96 96),(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨Z2815,Z6810,Z2815,Z2815⟩,Z3531⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3847,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u88 Z1183 88),(R (R Z5238 u38 38) u102 102),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u109 Z2314 109),(R Z5736 u96 96),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2991,(R Z7271 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4326 u96 96),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1470 29),Z5415,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2519 113),Z5851,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7742,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z741,(R (R Z4602 u38 38) u102 102),Z741,Z741⟩,⟨(R Z1733 u38 38),Z5519,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2677,Z6432,Z2677,Z2677⟩,Z3352⟩,⟨⟨Z989,(R (R Z4827 u72 72) u96 96),Z989,Z989⟩,⟨(R u103 Z2062 103),(R (R Z5622 u38 38) u102 102),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2841,Z6861,Z2841,Z2841⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u29 Z1051 29),(R (R Z4854 u72 72) u96 96),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z2170,(R Z5662 u96 96),Z2170,Z2170⟩,⟨Z2883,(R (R (R Z6991 u28 28) u64 64) u92 92),Z2883,Z2883⟩⟩,⟨⟨(R u1 Z206 1),Z3884,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 Z1287 93),(R (R Z5282 u38 38) u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5770,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3020,(R (R Z7516 u28 28) u92 92),Z3020,Z3020⟩⟩,⟨⟨(R u76 Z489 76),(R Z4426 u96 96),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1499 93),Z5449,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2557 113),(R (R Z5988 u28 28) u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R Z3234 u64 64),(R Z7839 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4694,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 (R u99 Z1810 99) 103),(R (R Z5552 u38 38) u102 102),(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨Z2752,Z6556,Z2752,Z2752⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3764,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1118 u24 24),(R (R (R Z4875 u38 38) u72 72) u102 102),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z2215 u35 35),Z5691,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z2942,Z7060,Z2942,Z2942⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4021 u72 72),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1351,Z5347,Z1351,Z1351⟩,⟨(R u109 Z2420 109),(R (R Z5798 u38 38) u102 102),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3044,(R (R (R Z7587 u28 28) u64 64) u92 92),Z3044,Z3044⟩⟩,⟨⟨(R Z535 u12 12),Z4502,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1553,(R (R Z5476 u38 38) u102 102),Z1553,Z1553⟩,⟨(R u113 (R u99 Z2615 99) 113),Z6086,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,Z3295⟩,⟨⟨Z927,(R Z4774 u72 72),Z927,Z927⟩,⟨(R u99 Z1851 99),Z5579,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R Z2785 u102 102),(R Z6730 u64 64),(R Z2785 u102 102),(R Z2785 u102 102)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3814,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1167,(R (R Z5199 u38 38) u102 102),Z1167,Z1167⟩,⟨(R u44 Z2259 44),(R Z5715 u96 96),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z2976,Z7150,Z2976,Z2976⟩⟩,⟨⟨(R u103 Z342 103),Z4242,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1385 u28 28),(R (R Z5387 u38 38) u102 102),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u49 Z2492 49),(R (R Z5814 u38 38) u102 102),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3083,(R (R Z7718 u28 28) u92 92),Z3083,Z3083⟩⟩,⟨⟨Z564,(R (R Z4553 u38 38) u102 102),Z564,Z564⟩,⟨(R u93 Z1595 93),Z5501,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2663,(R (R Z6252 u28 28) u92 92),Z2663,Z2663⟩,Z3321⟩,⟨⟨Z960,(R Z4813 u72 72),Z960,Z960⟩,⟨(R u103 Z2019 103),(R Z5606 u96 96),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2821 103),(R (R Z6831 u28 28) u92 92),(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z3559⟩⟩,⟨⟨⟨Z148,Z3857,Z148,Z148⟩,⟨Z1200,Z5245,Z1200,Z1200⟩,⟨(R u109 Z2318 109),(R Z5740 u96 96),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2995,Z7314,Z2995,Z2995⟩⟩,⟨⟨(R u1 Z420 1),Z4342,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5425,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u49 Z2524 49),Z5856,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3175,Z7756,Z3175,Z3175⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z4607 u38 38) u102 102),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R Z1737 u38 38),(R (R Z5523 u38 38) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2682 49),(R (R Z6496 u28 28) u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3375⟩,⟨⟨Z1005,(R Z4833 u72 72),Z1005,Z1005⟩,⟨Z2083,Z5634,Z2083,Z2083⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6873 u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3732,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1070 93),(R (R (R Z4859 u38 38) u72 72) u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2182,Z5669,Z2182,Z2182⟩,⟨Z2887,Z7010,Z2887,Z2887⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z3939 u38 38) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1304,Z5296,Z1304,Z1304⟩,⟨(R (R Z2381 u78 78) u102 102),Z5776,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨Z3029,(R (R (R Z7521 u28 28) u64 64) u92 92),Z3029,Z3029⟩⟩,⟨⟨Z505,Z4446,Z505,Z505⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5460 u96 96),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2577 49),Z6000,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3243,(R Z7847 u64 64),Z3243,Z3243⟩⟩,⟨⟨Z898,Z4701,Z898,Z898⟩,⟨Z1830,(R (R Z5556 u38 38) u102 102),Z1830,Z1830⟩,⟨(R Z2760 u38 38),Z6606,(R Z2760 u38 38),(R Z2760 u38 38)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3771,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1124 88),(R Z4886 u72 72),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u99 Z2232 99),Z5697,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z2958,(R Z7094 u64 64),Z2958,Z2958⟩⟩,⟨⟨Z302,(R Z4042 u72 72),Z302,Z302⟩,⟨(R Z1356 u92 92),Z5358,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2424 109),(R (R Z5802 u38 38) u102 102),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3048,(R Z7622 u64 64),Z3048,Z3048⟩⟩,⟨⟨(R u76 Z541 76),(R (R (R Z4517 u38 38) u96 96) u102 102),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1557 29),(R (R Z5480 u38 38) u102 102),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2639,(R (R Z6126 u28 28) u92 92),Z2639,Z2639⟩,Z3302⟩,⟨⟨Z932,(R (R Z4788 u72 72) u96 96),Z932,Z932⟩,⟨(R Z1870 u108 108),Z5583,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2791,(R Z6747 u64 64),Z2791,Z2791⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3820,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1172 u24 24),Z5217,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u44 (R Z2266 u12 12) 44),(R (R (R Z5721 u38 38) u96 96) u102 102),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z2983,Z7174,Z2983,Z2983⟩⟩,⟨⟨(R u103 Z346 103),(R Z4270 u96 96),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1406,Z5398,Z1406,Z1406⟩,⟨(R u113 Z2507 113),Z5842,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3101 u92 92) u108 108),(R (R (R Z7722 u28 28) u64 64) u92 92),(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4574,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5506,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2669,(R (R Z6360 u28 28) u92 92),Z2669,Z2669⟩,Z3327⟩,⟨⟨Z970,(R (R (R Z4817 u38 38) u72 72) u102 102),Z970,Z970⟩,⟨Z2030,Z5613,Z2030,Z2030⟩,⟨Z2828,Z6840,Z2828,Z2828⟩,Z3572⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3866,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u88 Z1240 88),(R (R (R Z5259 u38 38) u96 96) u102 102),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u109 Z2322 109),(R Z5745 u96 96),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2999,(R (R Z7343 u28 28) u92 92),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z446 65),Z4366,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1487 93),Z5429,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2530 49),Z5864,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3182 u64 64),(R Z7768 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4615 u38 38) u102 102),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1758,Z5528,Z1758,Z1758⟩,⟨(R u49 Z2694 49),(R (R Z6514 u28 28) u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3386⟩,⟨⟨(R (R Z1015 u24 24) u28 28),(R Z4837 u72 72),(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨(R u109 Z2110 109),Z5638,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2868,(R Z6883 u64 64),Z2868,Z2868⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3661,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u88 Z1022 88),(R Z4844 u72 72),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u109 Z2128 109),Z5648,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u88 Z2875 88),Z6909,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u76 Z181 76),Z3876,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R (R u88 (R Z1253 u72 72) 88) u96 96),Z5274,(R (R u88 (R Z1253 u72 72) 88) u96 96),(R (R u88 (R Z1253 u72 72) 88) u96 96)⟩,⟨(R u109 Z2328 109),(R (R Z5755 u38 38) u102 102),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3009,Z7383,Z3009,Z3009⟩⟩,⟨⟨(R u14 Z465 14),(R (R Z4387 u38 38) u102 102),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1492 93),Z5438,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2550 113),Z5869,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3205,(R Z7811 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4654,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1763 u97 97) u102 102),(R (R (R Z5533 u38 38) u96 96) u102 102),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨Z2731,(R (R (R Z6530 u28 28) u64 64) u92 92),Z2731,Z2731⟩,Z3397⟩⟩,⟨⟨⟨Z35,Z3741,Z35,Z35⟩,⟨(R u93 Z1088 93),(R Z4867 u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z2188 u108 108),(R (R Z5676 u38 38) u102 102),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u49 Z2913 49),Z7022,(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨(R u14 Z255 14),(R Z4002 u72 72),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R Z1328 u28 28),Z5310,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u45 Z2394 45),Z5784,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3034,(R Z7556 u64 64),Z3034,Z3034⟩⟩,⟨⟨Z528,(R Z4470 u96 96),Z528,Z528⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5467,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2602 113),Z6030,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3259⟩,⟨⟨Z908,Z4714,Z908,Z908⟩,⟨(R u44 Z1836 44),Z5569,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2773,Z6676,Z2773,Z2773⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3794,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1135 88),(R Z4896 u72 72),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u44 Z2245 44),Z5702,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z2965,(R (R Z7122 u28 28) u92 92),Z2965,Z2965⟩⟩,⟨⟨Z314,(R Z4210 u96 96),Z314,Z314⟩,⟨Z1375,Z5376,Z1375,Z1375⟩,⟨Z2475,(R (R Z5807 u38 38) u102 102),Z2475,Z2475⟩,⟨Z3054,(R (R (R Z7696 u28 28) u64 64) u92 92),Z3054,Z3054⟩⟩,⟨⟨(R u76 Z546 76),(R Z4533 u96 96),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1568 29),Z5493,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2651,Z6148,Z2651,Z2651⟩,(R Z3314 u96 96)⟩,⟨⟨Z942,(R Z4798 u72 72),Z942,Z942⟩,⟨(R u103 (R u99 Z2004 99) 103),Z5594,(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,⟨Z2805,Z6801,Z2805,Z2805⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3830,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1180 88),Z5234,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u45 Z2309 45),(R Z5733 u96 96),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2988,(R (R Z7238 u28 28) u92 92),Z2988,Z2988⟩⟩,⟨⟨Z366,Z4306,Z366,Z366⟩,⟨(R Z1411 u92 92),Z5409,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u113 Z2514 113),Z5847,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7730 u28 28) u92 92),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z4598 u38 38) u102 102),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5515,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2674,(R (R Z6408 u28 28) u92 92),Z2674,Z2674⟩,Z3340⟩,⟨⟨Z985,(R Z4824 u72 72),Z985,Z985⟩,⟨(R (R Z2053 u38 38) u39 39),(R (R Z5619 u38 38) u102 102),(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R u103 Z2833 103),Z6858,(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3689,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1039 u92 92),(R (R Z4849 u72 72) u96 96),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u44 Z2151 44),(R Z5658 u96 96),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2880,Z6963,Z2880,Z2880⟩⟩,⟨⟨Z194,Z3881,Z194,Z194⟩,⟨Z1278,(R (R Z5279 u38 38) u102 102),Z1278,Z1278⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z5759 u38 38) u102 102),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3017,(R Z7500 u64 64),Z3017,Z3017⟩⟩,⟨⟨(R u14 Z478 14),Z4414,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1496 93),Z5444,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2554 113),Z5976,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3209,Z7833,Z3209,Z3209⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4682,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u99 Z1799 99),(R Z5541 u96 96),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2745,Z6546,Z2745,Z2745⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3761,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1114,(R (R (R Z4872 u38 38) u72 72) u102 102),Z1114,Z1114⟩,⟨(R u44 Z2199 44),Z5688,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u113 Z2933 113),Z7049,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u14 Z264 14),(R (R (R Z4013 u38 38) u72 72) u102 102),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1342,(R Z5329 u96 96),Z1342,Z1342⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5788,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3041,(R (R Z7582 u28 28) u92 92),Z3041,Z3041⟩⟩,⟨⟨Z532,Z4493,Z532,Z532⟩,⟨(R u93 Z1533 93),Z5472,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2612 113),Z6070,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3291⟩,⟨⟨Z923,Z4730,Z923,Z923⟩,⟨(R u99 Z1847 99),Z5574,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2782,Z6723,Z2782,Z2782⟩,Z3493⟩⟩,⟨⟨⟨Z87,Z3810,Z87,Z87⟩,⟨Z1148,(R Z4901 u72 72),Z1148,Z1148⟩,⟨(R u44 Z2253 44),(R Z5712 u96 96),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z2972,Z7131,Z2972,Z2972⟩⟩,⟨⟨(R Z326 u39 39),Z4230,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R Z1382 u28 28),(R (R Z5384 u38 38) u102 102),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R Z2482 u108 108),(R (R Z5811 u38 38) u102 102),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R Z7709 u28 28) u92 92),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z554,(R Z4542 u96 96),Z554,Z554⟩,⟨(R u93 Z1592 93),Z5498,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2659,(R (R Z6192 u28 28) u92 92),Z2659,Z2659⟩,Z3318⟩,⟨⟨Z954,(R Z4808 u72 72),Z954,Z954⟩,⟨(R u103 (R u99 Z2010 99) 103),(R Z5603 u96 96),(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨(R u103 Z2816 103),Z6813,(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3533⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3848,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u88 Z1184 88),Z5240,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u109 Z2315 109),(R Z5737 u96 96),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2992,Z7278,Z2992,Z2992⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4333 u38 38) u102 102),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1473 29),Z5418,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z5852,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7743,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z742,(R (R Z4603 u38 38) u102 102),Z742,Z742⟩,⟨(R Z1734 u38 38),Z5520,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2678,Z6440,Z2678,Z2678⟩,Z3357⟩,⟨⟨Z992,(R Z4828 u72 72),Z992,Z992⟩,⟨(R u103 Z2064 103),(R (R Z5623 u38 38) u102 102),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2843,(R Z6862 u64 64),Z2843,Z2843⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3725,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u29 Z1056 29),(R (R Z4856 u72 72) u96 96),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z2171,(R (R Z5663 u38 38) u102 102),Z2171,Z2171⟩,⟨(R u88 Z2884 88),Z6993,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u1 Z207 1),Z3885,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1292 93),(R (R Z5283 u38 38) u102 102),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2356 109),Z5773,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3023,(R (R Z7518 u28 28) u92 92),Z3023,Z3023⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4434 u38 38) u102 102),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1500,(R (R (R Z5455 u38 38) u96 96) u102 102),Z1500,Z1500⟩,⟨(R u113 Z2558 113),Z5990,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R Z3235 u64 64),(R Z7841 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z883,Z4697,Z883,Z883⟩,⟨(R u99 (R Z1815 u97 97) 99),(R (R Z5553 u38 38) u102 102),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R Z2757 u38 38),Z6560,(R Z2757 u38 38),(R Z2757 u38 38)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3765,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1119 u24 24),(R Z4883 u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u99 Z2229 99),Z5692,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z2946,Z7082,Z2946,Z2946⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R Z4022 u72 72),(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1353,Z5349,Z1353,Z1353⟩,⟨(R u109 Z2421 109),(R (R Z5799 u38 38) u102 102),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3045,Z7606,Z3045,Z3045⟩⟩,⟨⟨(R Z536 u12 12),Z4506,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1554 29),(R (R Z5477 u38 38) u102 102),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2616 113),Z6092,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3296⟩,⟨⟨Z928,(R (R (R Z4775 u38 38) u72 72) u102 102),Z928,Z928⟩,⟨(R u99 Z1854 99),Z5580,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R Z2786 u102 102),(R (R Z6737 u28 28) u92 92),(R Z2786 u102 102),(R Z2786 u102 102)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3816,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1169 u24 24),Z5207,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u44 Z2263 44),(R (R (R Z5718 u38 38) u96 96) u102 102),(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z2978,(R Z7151 u64 64),Z2978,Z2978⟩⟩,⟨⟨Z343,Z4246,Z343,Z343⟩,⟨Z1400,(R (R Z5388 u38 38) u102 102),Z1400,Z1400⟩,⟨(R u49 Z2499 49),(R (R Z5815 u38 38) u102 102),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3089,(R (R Z7719 u28 28) u92 92),Z3089,Z3089⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z4555 u38 38) u102 102),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z5502,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨Z2665,Z6352,Z2665,Z2665⟩,Z3323⟩,⟨⟨Z962,(R Z4814 u72 72),Z962,Z962⟩,⟨(R u103 (R u99 Z2021 99) 103),(R (R Z5608 u38 38) u102 102),(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨Z2822,(R (R Z6833 u28 28) u92 92),Z2822,Z2822⟩,Z3560⟩⟩,⟨⟨⟨Z154,Z3858,Z154,Z154⟩,⟨(R u88 Z1228 88),(R (R Z5249 u38 38) u102 102),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u109 Z2319 109),(R Z5742 u96 96),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2996,Z7316,Z2996,Z2996⟩⟩,⟨⟨(R u1 Z421 1),Z4350,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u93 Z1484 93),Z5426,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2525 49),Z5857,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3176,(R Z7758 u64 64),Z3176,Z3176⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4610 u38 38) u102 102),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1752,Z5525,Z1752,Z1752⟩,⟨(R u49 Z2687 49),(R (R Z6504 u28 28) u92 92),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3382⟩,⟨⟨(R (R Z1010 u24 24) u28 28),(R Z4834 u72 72),(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨(R u45 Z2084 45),Z5635,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2865 u24 24) u64 64),Z6875,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3733,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1076 93),(R Z4861 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z2183 u108 108),Z5671,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2893,Z7012,Z2893,Z2893⟩⟩,⟨⟨(R u65 Z233 65),Z3947,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1307,Z5299,Z1307,Z1307⟩,⟨Z2382,Z5778,Z2382,Z2382⟩,⟨Z3030,Z7525,Z3030,Z3030⟩⟩,⟨⟨(R Z510 u78 78),Z4450,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1504 29),(R Z5461 u96 96),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2579 49),Z6006,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3244,(R Z7851 u64 64),Z3244,Z3244⟩⟩,⟨⟨Z901,Z4702,Z901,Z901⟩,⟨(R u44 Z1832 44),(R (R Z5557 u38 38) u102 102),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2762,Z6608,Z2762,Z2762⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3773,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1125 88),(R Z4887 u72 72),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u99 Z2235 99),Z5698,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z2959,(R (R Z7096 u28 28) u92 92),Z2959,Z2959⟩⟩,⟨⟨Z303,(R Z4046 u72 72),Z303,Z303⟩,⟨(R Z1357 u92 92),(R (R (R Z5364 u38 38) u96 96) u102 102),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2435,(R (R Z5803 u38 38) u102 102),Z2435,Z2435⟩,⟨Z3049,(R (R Z7689 u28 28) u92 92),Z3049,Z3049⟩⟩,⟨⟨(R u76 Z542 76),(R (R (R Z4518 u38 38) u96 96) u102 102),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1564 29),Z5488,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2645,(R (R Z6128 u28 28) u92 92),Z2645,Z2645⟩,Z3304⟩,⟨⟨Z933,(R (R (R Z4790 u38 38) u72 72) u102 102),Z933,Z933⟩,⟨(R (R Z1894 u38 38) u39 39),Z5584,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨Z2792,Z6759,Z2792,Z2792⟩,Z3517⟩⟩,⟨⟨⟨(R Z113 u35 35),Z3823,(R Z113 u35 35),(R Z113 u35 35)⟩,⟨(R Z1173 u24 24),Z5219,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u44 (R Z2268 u12 12) 44),(R (R (R Z5722 u38 38) u96 96) u102 102),(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z2984,(R (R Z7204 u28 28) u92 92),Z2984,Z2984⟩⟩,⟨⟨(R Z347 u72 72),Z4274,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1407 u92 92),Z5400,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u113 Z2508 113),Z5843,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R Z3102 u92 92) u108 108),(R (R Z7723 u28 28) u92 92),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4582,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z5507,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨Z2670,Z6364,Z2670,Z2670⟩,Z3333⟩,⟨⟨Z979,(R Z4819 u72 72),Z979,Z979⟩,⟨Z2047,Z5614,Z2047,Z2047⟩,⟨(R u103 Z2829 103),Z6842,(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3574⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3868,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R u88 (R Z1248 u72 72) 88) u96 96),(R Z5262 u96 96),(R (R u88 (R Z1248 u72 72) 88) u96 96),(R (R u88 (R Z1248 u72 72) 88) u96 96)⟩,⟨(R u109 Z2323 109),(R Z5746 u96 96),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3000,(R (R Z7345 u28 28) u92 92),Z3000,Z3000⟩⟩,⟨⟨(R u65 Z447 65),Z4374,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1488 93),Z5430,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2531 49),Z5865,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3183,Z7803,Z3183,Z3183⟩⟩,⟨⟨Z776,(R (R Z4617 u38 38) u102 102),Z776,Z776⟩,⟨(R (R Z1759 u97 97) u102 102),Z5529,(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨(R u113 Z2708 113),(R (R Z6516 u28 28) u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3388⟩,⟨⟨(R u88 Z1016 88),(R (R Z4838 u72 72) u96 96),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u109 Z2115 109),Z5643,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2869,(R (R Z6890 u28 28) u92 92),Z2869,Z2869⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3665,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u88 Z1027 88),(R Z4845 u72 72),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R Z2133 u97 97),Z5651,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u88 Z2876 88),Z6949,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u76 Z182 76),Z3878,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1254,Z5275,Z1254,Z1254⟩,⟨Z2329,(R (R Z5756 u38 38) u102 102),Z2329,Z2329⟩,⟨Z3011,(R (R Z7490 u28 28) u92 92),Z3011,Z3011⟩⟩,⟨⟨(R u14 Z466 14),Z4394,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1493 93),Z5441,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2551 113),Z5870,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3206,(R Z7814 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4662,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u103 (R u99 Z1796 99) 103),(R Z5536 u96 96),(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨Z2734,(R (R (R Z6531 u28 28) u64 64) u92 92),Z2734,Z2734⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1091,(R (R (R Z4869 u38 38) u72 72) u102 102),Z1091,Z1091⟩,⟨Z2189,(R (R Z5677 u38 38) u102 102),Z2189,Z2189⟩,⟨(R u113 Z2921 113),Z7024,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u14 Z258 14),(R (R Z4006 u72 72) u96 96),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R Z1329 u28 28),(R Z5316 u96 96),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u45 Z2395 45),Z5785,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3035,(R Z7565 u64 64),Z3035,Z3035⟩⟩,⟨⟨Z529,(R (R Z4478 u38 38) u102 102),Z529,Z529⟩,⟨(R u29 Z1509 29),Z5469,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2603 113),Z6036,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3260⟩,⟨⟨Z920,Z4718,Z920,Z920⟩,⟨Z1837,Z5570,Z1837,Z1837⟩,⟨Z2775,Z6680,Z2775,Z2775⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3795,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1136 88),(R Z4897 u72 72),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u44 Z2247 44),Z5704,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z2967,(R (R Z7125 u28 28) u92 92),Z2967,Z2967⟩⟩,⟨⟨Z317,(R (R Z4218 u38 38) u102 102),Z317,Z317⟩,⟨Z1376,Z5377,Z1376,Z1376⟩,⟨(R u80 Z2476 80),(R (R Z5808 u38 38) u102 102),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u44 Z3055 44),(R (R Z7706 u28 28) u92 92),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u76 Z547 76),(R Z4534 u96 96),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1569 29),Z5494,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2652,Z6152,Z2652,Z2652⟩,(R Z3315 u96 96)⟩,⟨⟨Z944,(R Z4800 u72 72),Z944,Z944⟩,⟨(R u103 Z2007 103),(R Z5598 u96 96),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R Z2810 u39 39),(R Z6805 u64 64),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3527⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3842,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u88 Z1181 88),Z5235,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z5734 u96 96),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z2989,(R (R Z7240 u28 28) u92 92),Z2989,Z2989⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4310,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1412,Z5410,Z1412,Z1412⟩,⟨(R u113 Z2515 113),Z5848,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R (R Z7731 u28 28) u64 64) u92 92),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z4599 u38 38) u102 102),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1712,Z5516,Z1712,Z1712⟩,⟨Z2675,Z6412,Z2675,Z2675⟩,Z3347⟩,⟨⟨Z986,(R Z4825 u72 72),Z986,Z986⟩,⟨(R Z2055 u39 39),(R (R Z5620 u38 38) u102 102),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2835,Z6859,Z2835,Z2835⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3691,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1042,(R (R (R (R Z4850 u38 38) u72 72) u96 96) u102 102),Z1042,Z1042⟩,⟨(R u44 Z2152 44),(R Z5659 u96 96),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u88 Z2881 88),(R (R Z6982 u28 28) u92 92),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u1 Z195 1),Z3882,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1281 93),(R (R Z5280 u38 38) u102 102),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2335 45),(R (R Z5760 u38 38) u102 102),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3018,(R (R Z7512 u28 28) u92 92),Z3018,Z3018⟩⟩,⟨⟨(R Z483 u12 12),Z4418,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1497 93),(R (R Z5445 u38 38) u102 102),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2555 113),Z5980,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3211,Z7834,Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4686,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u103 (R u99 Z1808 99) 103),(R (R Z5542 u38 38) u102 102),(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨Z2747,Z6548,Z2747,Z2747⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3762,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1116 u24 24),(R (R (R Z4873 u38 38) u72 72) u102 102),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2205,Z5689,Z2205,Z2205⟩,⟨(R u113 Z2934 113),Z7054,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z270 u38 38),(R (R (R Z4014 u38 38) u72 72) u102 102),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1343,(R (R Z5343 u38 38) u102 102),Z1343,Z1343⟩,⟨(R u109 Z2411 109),(R (R Z5796 u38 38) u102 102),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3042,(R (R Z7584 u28 28) u92 92),Z3042,Z3042⟩⟩,⟨⟨(R Z533 u12 12),Z4494,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1535 93),(R (R Z5474 u38 38) u102 102),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z6078,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,Z3292⟩,⟨⟨Z924,(R Z4768 u72 72),Z924,Z924⟩,⟨(R u99 Z1848 99),Z5576,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R Z2783 u102 102),Z6728,(R Z2783 u102 102),(R Z2783 u102 102)⟩,Z3495⟩⟩,⟨⟨⟨Z88,Z3811,Z88,Z88⟩,⟨Z1160,(R Z4903 u72 72),Z1160,Z1160⟩,⟨(R u44 Z2254 44),(R Z5713 u96 96),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z2973,(R Z7136 u64 64),Z2973,Z2973⟩⟩,⟨⟨Z340,Z4238,Z340,Z340⟩,⟨(R Z1383 u28 28),(R (R Z5385 u38 38) u102 102),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u49 Z2490 49),(R (R Z5812 u38 38) u102 102),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3079,(R (R Z7710 u28 28) u92 92),Z3079,Z3079⟩⟩,⟨⟨Z555,(R Z4546 u96 96),Z555,Z555⟩,⟨(R u93 Z1593 93),Z5499,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2661,Z6216,Z2661,Z2661⟩,Z3319⟩,⟨⟨Z955,(R Z4811 u72 72),Z955,Z955⟩,⟨(R u103 (R u99 Z2015 99) 103),(R Z5604 u96 96),(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨Z2818,(R Z6817 u64 64),Z2818,Z2818⟩,Z3536⟩⟩,⟨⟨⟨Z141,Z3852,Z141,Z141⟩,⟨Z1186,Z5243,Z1186,Z1186⟩,⟨(R u109 Z2316 109),(R Z5738 u96 96),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2993,(R Z7282 u64 64),Z2993,Z2993⟩⟩,⟨⟨Z406,(R (R Z4334 u38 38) u102 102),Z406,Z406⟩,⟨(R u29 Z1474 29),(R (R Z5422 u38 38) u102 102),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2522,Z5854,Z2522,Z2522⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7745,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z4605 u38 38) u102 102),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R Z1735 u38 38),(R Z5521 u96 96),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2679,(R Z6448 u64 64),Z2679,Z2679⟩,Z3359⟩,⟨⟨Z993,(R (R (R Z4829 u38 38) u72 72) u102 102),Z993,Z993⟩,⟨Z2073,(R (R Z5624 u38 38) u102 102),Z2073,Z2073⟩,⟨Z2846,Z6869,Z2846,Z2846⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3726,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1057 29),(R (R Z4857 u72 72) u96 96),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z2179,Z5666,Z2179,Z2179⟩,⟨(R u88 Z2885 88),Z6995,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u65 Z221 65),Z3886,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1293 93),(R (R Z5284 u38 38) u102 102),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2358 109),Z5774,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3026,(R (R Z7519 u28 28) u92 92),Z3026,Z3026⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4435 u38 38) u102 102),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1501 29),(R Z5457 u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2574,Z5992,Z2574,Z2574⟩,⟨Z3237,(R Z7842 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z894,Z4698,Z894,Z894⟩,⟨Z1818,(R (R Z5554 u38 38) u102 102),Z1818,Z1818⟩,⟨(R Z2758 u38 38),(R Z6566 u64 64),(R Z2758 u38 38),(R Z2758 u38 38)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3767,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1121 u24 24),(R Z4884 u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u99 Z2230 99),Z5693,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z2953,(R (R Z7084 u28 28) u92 92),Z2953,Z2953⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(R Z4030 u72 72),(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨(R Z1354 u92 92),Z5350,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z5800 u38 38) u102 102),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3046,(R Z7611 u64 64),Z3046,Z3046⟩⟩,⟨⟨(R Z537 u12 12),Z4510,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1555 29),(R (R Z5478 u38 38) u102 102),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 (R u99 Z2617 99) 113),Z6096,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,Z3298⟩,⟨⟨Z929,(R Z4786 u72 72),Z929,Z929⟩,⟨Z1856,Z5581,Z1856,Z1856⟩,⟨Z2787,Z6740,Z2787,Z2787⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3817,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1170 u24 24),Z5212,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u44 (R Z2264 u12 12) 44),(R (R (R Z5719 u38 38) u96 96) u102 102),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z2979,Z7158,Z2979,Z2979⟩⟩,⟨⟨(R u103 Z344 103),Z4250,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1402,(R (R Z5389 u38 38) u102 102),Z1402,Z1402⟩,⟨(R u49 Z2505 49),(R (R Z5816 u38 38) u102 102),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3099 u108 108),(R (R Z7720 u28 28) u92 92),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4565,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z5503,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨Z2667,(R (R Z6358 u28 28) u92 92),Z2667,Z2667⟩,Z3325⟩,⟨⟨Z967,(R (R Z4815 u72 72) u96 96),Z967,Z967⟩,⟨(R u103 (R u99 Z2022 99) 103),Z5611,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨(R u103 Z2823 103),(R (R Z6836 u28 28) u92 92),(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3564⟩⟩,⟨⟨⟨Z160,Z3860,Z160,Z160⟩,⟨(R u88 Z1231 88),Z5253,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u109 Z2320 109),(R Z5743 u96 96),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2997,Z7318,Z2997,Z2997⟩⟩,⟨⟨(R u65 Z434 65),Z4354,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1485 93),Z5427,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2526 49),Z5859,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3180 u64 64),(R Z7762 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4611 u38 38) u102 102),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1753,Z5526,Z1753,Z1753⟩,⟨(R u49 Z2688 49),(R (R Z6510 u28 28) u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3384⟩,⟨⟨(R (R Z1011 u24 24) u28 28),(R Z4835 u72 72),(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨(R u45 Z2089 45),Z5636,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6877 u64 64),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3735,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1077 93),(R Z4864 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z2184 u108 108),(R (R Z5673 u38 38) u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u49 Z2895 49),Z7013,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z244,Z3963,Z244,Z244⟩,⟨Z1315,Z5302,Z1315,Z1315⟩,⟨(R u45 Z2383 45),Z5780,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3031,Z7527,Z3031,Z3031⟩⟩,⟨⟨Z512,Z4458,Z512,Z512⟩,⟨(R u29 Z1505 29),(R Z5462 u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2586 49),Z6008,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3246⟩,⟨⟨Z904,Z4703,Z904,Z904⟩,⟨(R u44 Z1833 44),(R (R Z5558 u38 38) u102 102),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2764,(R Z6626 u64 64),Z2764,Z2764⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3774,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1132 88),(R Z4888 u72 72),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R Z2238 u108 108),Z5699,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2961,(R Z7106 u64 64),Z2961,Z2961⟩⟩,⟨⟨Z305,Z4194,Z305,Z305⟩,⟨Z1358,(R Z5368 u96 96),Z1358,Z1358⟩,⟨(R u44 Z2440 44),(R (R Z5804 u38 38) u102 102),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3050,(R (R Z7691 u28 28) u92 92),Z3050,Z3050⟩⟩,⟨⟨(R u76 Z543 76),(R (R (R Z4519 u38 38) u96 96) u102 102),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1565 29),Z5489,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2646,Z6130,Z2646,Z2646⟩,Z3307⟩,⟨⟨Z934,(R Z4794 u72 72),Z934,Z934⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5586,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2794,(R Z6763 u64 64),Z2794,Z2794⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3824,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1175 88),(R (R Z5226 u38 38) u102 102),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u45 Z2297 45),(R (R (R Z5723 u38 38) u96 96) u102 102),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2985,Z7209,Z2985,Z2985⟩⟩,⟨⟨Z354,(R (R Z4278 u38 38) u102 102),Z354,Z354⟩,⟨(R Z1408 u92 92),Z5401,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u113 Z2510 113),Z5844,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R (R Z3103 u92 92) u108 108),(R (R Z7725 u28 28) u92 92),(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4594 u38 38) u102 102),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z5508,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨Z2671,Z6380,Z2671,Z2671⟩,Z3335⟩,⟨⟨Z980,(R Z4821 u72 72),Z980,Z980⟩,⟨Z2048,Z5615,Z2048,Z2048⟩,⟨(R u103 Z2830 103),Z6843,(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3575⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3873,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u88 (R Z1250 u72 72) 88),(R Z5263 u96 96),(R u88 (R Z1250 u72 72) 88),(R u88 (R Z1250 u72 72) 88)⟩,⟨(R u109 Z2324 109),(R Z5747 u96 96),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3004,(R (R (R Z7352 u28 28) u64 64) u92 92),Z3004,Z3004⟩⟩,⟨⟨(R u65 Z452 65),(R Z4378 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1489 93),(R Z5432 u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2532 49),Z5866,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3195,Z7805,Z3195,Z3195⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z4618 u38 38) u102 102),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R (R Z1760 u97 97) u102 102),Z5530,(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨(R u113 Z2713 113),(R (R Z6520 u28 28) u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3392⟩,⟨⟨Z1018,(R Z4839 u72 72),Z1018,Z1018⟩,⟨(R u109 Z2116 109),Z5644,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u88 Z2870 88),Z6899,(R u88 Z2870 88),(R u88 Z2870 88)⟩,Z3637⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32021 ok32021)
